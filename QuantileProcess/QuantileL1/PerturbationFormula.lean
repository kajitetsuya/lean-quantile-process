/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.QuantileL1.DerivativeBound
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Perturbing a cdf: the quantile difference as an integral (Lemmas 2.2 and 2.3)

* `quantileFn_sub_eq_setIntegral`, display (8): if `G` is a cdf with `G = 0` below `α_F` and
  `G = 1` from `β_F` on, then for `u ∈ (0, 1)`
  `G⁻¹(u) - Q(u) = ∫_{α_F}^{β_F} [1(F(x) ≥ u) - 1(G(x) ≥ u)] dx`.
* `quantileFn_sub_eq_integral_lsMeasure` (**Lemma 2.2**): if moreover `Q` is continuous, then
  with `h = G - F`,
  `G⁻¹(u) - Q(u) = ∫_0^1 [1(v ≥ u) - 1(v + h(Q(v)) ≥ u)] dQ(v)`.
* `lintegral_perturbation_le` (**Lemma 2.3**): if `Q` is continuous, then for Borel `h₁`, `h₂`,
  `∫_0^1 ∫_0^1 |1(v + h₁(Q(v)) ≥ u) - 1(v + h₂(Q(v)) ≥ u)| dQ(v) du ≤ ‖h₁ - h₂‖₁`
  (in `ℝ≥0∞`, so with no integrability assumption).

In the proof of Lemma 2.3 the paper states that the inner integral in `u` equals
`|h₁(Q(v)) - h₂(Q(v))|`; this holds when `v + h₁(Q(v))` and `v + h₂(Q(v))` lie in `[0, 1]`, and
otherwise the inner integral is smaller, which is all the lemma needs
(`lintegral_Ioo_ite_sub_le`).
-/

namespace QuantileProcess.QuantileL1

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

variable {F G : ℝ → ℝ} {u : ℝ}

/-- `∫_ℝ [1(a ≤ x) - 1(b ≤ x)] dx = b - a`. -/
theorem integral_ite_le_sub_ite_le (a b : ℝ) :
    ∫ x, ((if a ≤ x then (1 : ℝ) else 0) - (if b ≤ x then 1 else 0)) = b - a := by
  rcases le_total a b with hab | hab
  · have : (fun x : ℝ => (if a ≤ x then (1 : ℝ) else 0) - (if b ≤ x then 1 else 0)) =
        (Ico a b).indicator 1 := by
      funext x
      simp only [Set.indicator_apply, mem_Ico, Pi.one_apply]
      by_cases h1 : a ≤ x <;> by_cases h2 : b ≤ x <;> simp [h1, h2] <;> linarith
    rw [this, integral_indicator_one measurableSet_Ico, Real.volume_real_Ico,
      max_eq_left (sub_nonneg.mpr hab)]
  · have : (fun x : ℝ => (if a ≤ x then (1 : ℝ) else 0) - (if b ≤ x then 1 else 0)) =
        fun x => -(Ico b a).indicator 1 x := by
      funext x
      simp only [Set.indicator_apply, mem_Ico, Pi.one_apply]
      by_cases h1 : a ≤ x <;> by_cases h2 : b ≤ x <;> simp [h1, h2] <;> linarith
    rw [this, integral_neg, integral_indicator_one measurableSet_Ico, Real.volume_real_Ico,
      max_eq_left (sub_nonneg.mpr hab)]
    ring

/-- A point with `F(x) = 0` lies at or below `α_F`. -/
theorem le_lowerEnd_of_eq_zero (hF : IsCDF F) {x : ℝ} (hx : F x ≤ 0) :
    (x : EReal) ≤ lowerEnd F := by
  refine le_sInf ?_
  rintro _ ⟨y, hy, rfl⟩
  refine EReal.coe_le_coe_iff.mpr (le_of_not_gt fun hyx => ?_)
  have := hF.mono hyx.le
  have h0 : (0 : ℝ) < F y := hy
  linarith

/-- A point with `F(x) = 1` lies at or above `β_F`. -/
theorem upperEnd_le_of_one_le (hF : IsCDF F) {x : ℝ} (hx : 1 ≤ F x) :
    upperEnd F ≤ (x : EReal) := by
  refine sSup_le ?_
  rintro _ ⟨y, hy, rfl⟩
  refine EReal.coe_le_coe_iff.mpr (le_of_not_gt fun hxy => ?_)
  have := hF.mono hxy.le
  have h1 : F y < 1 := hy
  linarith

/-- Display (8). -/
theorem quantileFn_sub_eq_setIntegral (hF : IsCDF F) (hG : IsCDF G)
    (hα : ∀ x : ℝ, (x : EReal) < lowerEnd F → G x = 0)
    (hβ : ∀ x : ℝ, upperEnd F ≤ (x : EReal) → G x = 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    quantileFn G u - quantileFn F u =
      ∫ x in supportSet F, ((if u ≤ F x then (1 : ℝ) else 0) - (if u ≤ G x then 1 else 0)) := by
  have hD : (fun x => (if u ≤ F x then (1 : ℝ) else 0) - (if u ≤ G x then 1 else 0)) =
      fun x => (if quantileFn F u ≤ x then (1 : ℝ) else 0) -
        (if quantileFn G u ≤ x then 1 else 0) := by
    funext x
    simp only [hF.quantile_le_iff hu, hG.quantile_le_iff hu]
  have hnull : volume {x : ℝ | (x : EReal) = lowerEnd F} = 0 :=
    Set.Subsingleton.measure_zero (fun x hx y hy => EReal.coe_injective (hx.trans hy.symm)) _
  have hne : ∀ᵐ x : ℝ, (x : EReal) ≠ lowerEnd F := by
    rw [ae_iff]
    simpa using hnull
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero ?_, hD, integral_ite_le_sub_ite_le]
  filter_upwards [hne] with x hne hxS
  simp only [supportSet, mem_ofPred_eq, not_and_or, not_lt] at hxS
  rcases hxS with h0 | h1
  · have hlt : (x : EReal) < lowerEnd F := lt_of_le_of_ne (le_lowerEnd_of_eq_zero hF h0) hne
    rw [hα x hlt, ite_eq_right (not_le.mpr hu.1), ite_eq_right (not_le.mpr (lt_of_le_of_lt h0 hu.1))]
    simp
  · have hFx : F x = 1 := le_antisymm (hF.le_one x) h1
    rw [hβ x (upperEnd_le_of_one_le hF h1), hFx, ite_eq_left hu.2.le]
    simp

/-- **Lemma 2.2.** -/
theorem quantileFn_sub_eq_integral_lsMeasure (hF : IsCDF F)
    (hQ : ContinuousOn (quantileFn F) (Ioo 0 1)) (hG : IsCDF G)
    (hα : ∀ x : ℝ, (x : EReal) < lowerEnd F → G x = 0)
    (hβ : ∀ x : ℝ, upperEnd F ≤ (x : EReal) → G x = 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    quantileFn G u - quantileFn F u =
      ∫ v, ((if u ≤ v then (1 : ℝ) else 0) -
        (if u ≤ v + (G (quantileFn F v) - F (quantileFn F v)) then 1 else 0)) ∂(lsMeasure F) := by
  have hQm := hF.measurable_quantileFn
  have hm : Measurable fun v => (if u ≤ v then (1 : ℝ) else 0) -
      (if u ≤ v + (G (quantileFn F v) - F (quantileFn F v)) then 1 else 0) :=
    (Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
      measurable_const).sub
      (Measurable.ite (measurableSet_le measurable_const (measurable_id.add
        ((hG.measurable.comp hQm).sub (hF.measurable.comp hQm)))) measurable_const
        measurable_const)
  rw [quantileFn_sub_eq_setIntegral hF hG hα hβ hu, hF.integral_lsMeasure hm.aestronglyMeasurable]
  refine setIntegral_congr_fun hF.measurableSet_supportSet fun x hx => ?_
  simp only [hF.quantileFn_apply_of_continuousOn hQ ⟨hx.1, hx.2⟩, add_sub_cancel]

/-- `∫_0^1 |1(u ≤ A) - 1(u ≤ B)| du ≤ |A - B|`. -/
theorem lintegral_Ioo_ite_sub_le (A B : ℝ) :
    ∫⁻ u in Ioo 0 1, ‖(if u ≤ A then (1 : ℝ) else 0) - (if u ≤ B then 1 else 0)‖ₑ ≤
      ENNReal.ofReal |A - B| := by
  have hpt : ∀ u : ℝ, ‖(if u ≤ A then (1 : ℝ) else 0) - (if u ≤ B then 1 else 0)‖ₑ ≤
      (Ioc (min A B) (max A B)).indicator 1 u := by
    intro u
    by_cases h1 : u ≤ A <;> by_cases h2 : u ≤ B
    · simp [h1, h2]
    · have hm : u ∈ Ioc (min A B) (max A B) :=
        ⟨min_lt_of_right_lt (not_le.mp h2), h1.trans (le_max_left A B)⟩
      rw [indicator_of_mem hm]
      simp [h1, h2]
    · have hm : u ∈ Ioc (min A B) (max A B) :=
        ⟨min_lt_of_left_lt (not_le.mp h1), h2.trans (le_max_right A B)⟩
      rw [indicator_of_mem hm]
      simp [h1, h2]
    · simp [h1, h2]
  calc ∫⁻ u in Ioo 0 1, ‖(if u ≤ A then (1 : ℝ) else 0) - (if u ≤ B then 1 else 0)‖ₑ
      ≤ ∫⁻ u, (Ioc (min A B) (max A B)).indicator 1 u :=
        (setLIntegral_le_lintegral _ _).trans (lintegral_mono hpt)
    _ = ENNReal.ofReal |A - B| := by
        rw [lintegral_indicator_one measurableSet_Ioc, Real.volume_Ioc, max_sub_min_eq_abs,
          abs_sub_comm]

/-- **Lemma 2.3.** -/
theorem lintegral_perturbation_le (hF : IsCDF F) (hQ : ContinuousOn (quantileFn F) (Ioo 0 1))
    {h₁ h₂ : ℝ → ℝ} (hm₁ : Measurable h₁) (hm₂ : Measurable h₂) :
    ∫⁻ u in Ioo 0 1, ∫⁻ v, ‖(if u ≤ v + h₁ (quantileFn F v) then (1 : ℝ) else 0) -
        (if u ≤ v + h₂ (quantileFn F v) then 1 else 0)‖ₑ ∂(lsMeasure F) ≤
      ∫⁻ x, ‖h₁ x - h₂ x‖ₑ := by
  have hQm := hF.measurable_quantileFn
  have hjoint : Measurable (Function.uncurry fun u v =>
      ‖(if u ≤ v + h₁ (quantileFn F v) then (1 : ℝ) else 0) -
        (if u ≤ v + h₂ (quantileFn F v) then 1 else 0)‖ₑ) := by
    refine Measurable.enorm (Measurable.sub ?_ ?_) <;>
      refine Measurable.ite (measurableSet_le measurable_fst (measurable_snd.add ?_))
        measurable_const measurable_const
    · exact hm₁.comp (hQm.comp measurable_snd)
    · exact hm₂.comp (hQm.comp measurable_snd)
  rw [lintegral_lintegral_swap hjoint.aemeasurable]
  have hg : Measurable fun v => ENNReal.ofReal |h₁ (quantileFn F v) - h₂ (quantileFn F v)| :=
    (continuous_abs.measurable.comp ((hm₁.comp hQm).sub (hm₂.comp hQm))).ennreal_ofReal
  calc ∫⁻ v, (∫⁻ u in Ioo 0 1, ‖(if u ≤ v + h₁ (quantileFn F v) then (1 : ℝ) else 0) -
        (if u ≤ v + h₂ (quantileFn F v) then 1 else 0)‖ₑ) ∂(lsMeasure F)
      ≤ ∫⁻ v, ENNReal.ofReal |h₁ (quantileFn F v) - h₂ (quantileFn F v)| ∂(lsMeasure F) := by
        refine lintegral_mono fun v => ?_
        refine (lintegral_Ioo_ite_sub_le _ _).trans_eq ?_
        rw [add_sub_add_left_eq_sub]
    _ = ∫⁻ x in supportSet F, ENNReal.ofReal
          |h₁ (quantileFn F (F x)) - h₂ (quantileFn F (F x))| := hF.lintegral_lsMeasure hg
    _ = ∫⁻ x in supportSet F, ‖h₁ x - h₂ x‖ₑ := by
        refine setLIntegral_congr_fun hF.measurableSet_supportSet fun x hx => ?_
        simp only [hF.quantileFn_apply_of_continuousOn hQ ⟨hx.1, hx.2⟩,
          Real.enorm_eq_ofReal_abs]
    _ ≤ ∫⁻ x, ‖h₁ x - h₂ x‖ₑ := setLIntegral_le_lintegral _ _

end QuantileProcess.QuantileL1
