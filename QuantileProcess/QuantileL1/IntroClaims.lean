/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.QuantileL1.QuantileMap
import QuantileProcess.Core.Empirical.Cdf

/-!
# Claims from the introduction

* `lintegral_quantileFn_sub_eq`: `∫_0^1 |G⁻¹ - H⁻¹| = ∫ |G - H|` for cdfs `G` and `H` (the
  `L¹` Wasserstein identity).
* `lintegral_empQuantile_sub_eq`: the identity `∫_0^1 |Q_n(u) - Q(u)| du = ∫ |F_n(x) - F(x)| dx`
  stated on p. 2.
-/

namespace QuantileProcess.QuantileL1

open Set Filter Topology MeasureTheory QuantileProcess.Core
open scoped ENNReal

variable {F G H : ℝ → ℝ}

/-- For `A, B ∈ [0, 1]`, `∫_0^1 |1(u ≤ A) - 1(u ≤ B)| du = |A - B|`. -/
theorem lintegral_Ioo_ite_sub_eq {A B : ℝ} (hA : A ∈ Icc (0 : ℝ) 1) (hB : B ∈ Icc (0 : ℝ) 1) :
    ∫⁻ u in Ioo 0 1, ‖(if u ≤ A then (1 : ℝ) else 0) - (if u ≤ B then 1 else 0)‖ₑ =
      ENNReal.ofReal |A - B| := by
  refine le_antisymm (lintegral_Ioo_ite_sub_le A B) ?_
  set a := min A B
  set b := max A B
  have hpt : ∀ u ∈ Ioo a b, (1 : ℝ≥0∞) ≤
      ‖(if u ≤ A then (1 : ℝ) else 0) - (if u ≤ B then 1 else 0)‖ₑ := by
    intro u hu
    rcases le_total A B with h | h
    · have h1 : ¬ u ≤ A := not_le.mpr (by simpa [a, min_eq_left h] using hu.1)
      have h2 : u ≤ B := by have := hu.2; simp only [b, max_eq_right h] at this; exact this.le
      simp [h1, h2]
    · have h1 : u ≤ A := by have := hu.2; simp only [b, max_eq_left h] at this; exact this.le
      have h2 : ¬ u ≤ B := not_le.mpr (by simpa [a, min_eq_right h] using hu.1)
      simp [h1, h2]
  have hsub : Ioo a b ⊆ Ioo 0 1 := fun u hu =>
    ⟨lt_of_le_of_lt (le_min hA.1 hB.1) hu.1, lt_of_lt_of_le hu.2 (max_le hA.2 hB.2)⟩
  calc ENNReal.ofReal |A - B| = volume (Ioo a b) := by
        rw [Real.volume_Ioo, max_sub_min_eq_abs, abs_sub_comm]
    _ = ∫⁻ u in Ioo 0 1, (Ioo a b).indicator 1 u := by
        rw [lintegral_indicator_one measurableSet_Ioo, Measure.restrict_apply measurableSet_Ioo,
          inter_eq_left.mpr hsub]
    _ ≤ _ := lintegral_mono fun u => by
        by_cases hu : u ∈ Ioo a b
        · rw [indicator_of_mem hu, Pi.one_apply]; exact hpt u hu
        · rw [indicator_of_notMem hu]; exact zero_le

/-- **The `L¹` Wasserstein identity**: `∫_0^1 |G⁻¹ - H⁻¹| = ∫ |G - H|` for cdfs `G`, `H`. -/
theorem lintegral_quantileFn_sub_eq (hG : IsCDF G) (hH : IsCDF H) :
    ∫⁻ u in Ioo 0 1, ‖quantileFn G u - quantileFn H u‖ₑ = ∫⁻ x, ‖G x - H x‖ₑ := by
  have hjoint : Measurable (Function.uncurry fun u x =>
      ‖(if u ≤ G x then (1 : ℝ) else 0) - (if u ≤ H x then 1 else 0)‖ₑ) := by
    refine Measurable.enorm (Measurable.sub ?_ ?_) <;>
      refine Measurable.ite (measurableSet_le measurable_fst ?_) measurable_const measurable_const
    · exact hG.measurable.comp measurable_snd
    · exact hH.measurable.comp measurable_snd
  calc ∫⁻ u in Ioo 0 1, ‖quantileFn G u - quantileFn H u‖ₑ
      = ∫⁻ u in Ioo 0 1, ∫⁻ x,
          ‖(if u ≤ G x then (1 : ℝ) else 0) - (if u ≤ H x then 1 else 0)‖ₑ := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
        rw [Real.enorm_eq_ofReal_abs, ofReal_abs_quantileFn_sub hG hH hu]
    _ = ∫⁻ x, ∫⁻ u in Ioo 0 1,
          ‖(if u ≤ G x then (1 : ℝ) else 0) - (if u ≤ H x then 1 else 0)‖ₑ :=
        lintegral_lintegral_swap hjoint.aemeasurable
    _ = ∫⁻ x, ‖G x - H x‖ₑ := lintegral_congr fun x => by
        rw [Real.enorm_eq_ofReal_abs]
        exact lintegral_Ioo_ite_sub_eq ⟨hG.nonneg x, hG.le_one x⟩ ⟨hH.nonneg x, hH.le_one x⟩

/-- **The identity on p. 2**: `∫_0^1 |Q_n - Q| = ∫ |F_n - F|`. -/
theorem lintegral_empQuantile_sub_eq (hF : IsCDF F) (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    ∫⁻ u in Ioo 0 1, ‖empQuantile x n u - quantileFn F u‖ₑ =
      ∫⁻ t, ‖empCdf x n t - F t‖ₑ :=
  lintegral_quantileFn_sub_eq (isCDF_empCdf x hn) hF

end QuantileProcess.QuantileL1
