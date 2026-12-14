/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.QuantileL1.KernelEstimates
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# The core convergence in the proof of Theorem 2.1

Fix `g : ℝ → ℝ` continuous and vanishing off `(0, 1)` (the paper's `g ∈ C[0, 1]` with
`g(0) = g(1) = 0`, extended by zero), and a density `q ≥ 0` on `(0, 1)`, locally integrable,
with `gq ∈ L¹(0, 1)`. For `t > 0` put (display (11), with `dQ = q dv`)

  `ζ_t(u) = t⁻¹ ∫_0^1 [1(v ≥ u) - 1(v + t g(v) ≥ u)] q(v) dv`.

This file proves `‖ζ_t + g q‖_{L¹(0,1)} → 0` as `t ↓ 0` (`tendsto_lintegral_zeta`), following
Steps 1-4 of the paper. This part:

* `indDiff g t u v = 1(v + t g(v) ≥ u) - 1(v ≥ u)`, with `|indDiff| = χ_t` (`abs_indDiff`);
* `exists_chi_support`: for `u ∈ (0, 1)`, `χ_t(u, ·)` is supported in a compact subinterval of
  `(0, 1)`, so `ζ_t(u)` is a genuine integral (`integrableOn_indDiff_mul`);
* `lintegral_compl_A_le`, display (31): the bound on `A_ε^c`.
-/

namespace QuantileProcess.QuantileL1

open Set Filter Topology MeasureTheory
open scoped ENNReal

variable {g q : ℝ → ℝ} {t ε u v M : ℝ}

/-! ### Definitions -/

/-- `1(v + t g(v) ≥ u) - 1(v ≥ u)`. -/
noncomputable def indDiff (g : ℝ → ℝ) (t u v : ℝ) : ℝ :=
  (if u ≤ v + t * g v then 1 else 0) - (if u ≤ v then 1 else 0)

/-- `ζ_t(u) = t⁻¹ ∫_0^1 [1(v ≥ u) - 1(v + t g(v) ≥ u)] q(v) dv`, display (11). -/
noncomputable def zeta (g q : ℝ → ℝ) (t u : ℝ) : ℝ :=
  -(t⁻¹ * ∫ v in Ioo 0 1, indDiff g t u v * q v)

/-- `A_ε = {u ∈ (ε, 1 - ε) : |g(u)| > 2ε + √ε}`, display (23). -/
def setA (g : ℝ → ℝ) (ε : ℝ) : Set ℝ := {u | u ∈ Ioo ε (1 - ε) ∧ 2 * ε + √ε < |g u|}

/-- The weight `1(|g(v)| ≤ 3ε + √ε) + 1(v < 2ε) + 1(v > 1 - 2ε)` of display (31). -/
noncomputable def weightAc (g : ℝ → ℝ) (ε v : ℝ) : ℝ≥0∞ :=
  {w | |g w| ≤ 3 * ε + √ε}.indicator 1 v + (Iio (2 * ε)).indicator 1 v +
    (Ioi (1 - 2 * ε)).indicator 1 v

theorem indDiff_eq_sign_mul_chi (ht : 0 < t) : indDiff g t u v = Real.sign (g v) * chi g t u v :=
  (sign_mul_chi ht).symm

theorem abs_indDiff (ht : 0 < t) : |indDiff g t u v| = chi g t u v := by
  rw [indDiff_eq_sign_mul_chi ht, abs_mul]
  rcases lt_trichotomy (g v) 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_neg, abs_one, one_mul, abs_of_nonneg chi_nonneg]
  · simp [chi, h]
  · rw [Real.sign_of_pos h, abs_one, one_mul, abs_of_nonneg chi_nonneg]

/-! ### Measurability -/

theorem measurable_chi_uncurry (hg : Continuous g) (t : ℝ) :
    Measurable fun p : ℝ × ℝ => chi g t p.1 p.2 := by
  have hgm := hg.measurable
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_lt (measurable_snd.add (measurable_const.mul
      ((hgm.comp measurable_snd).min measurable_const))) measurable_fst).inter
    (measurableSet_le measurable_fst (measurable_snd.add (measurable_const.mul
      ((hgm.comp measurable_snd).max measurable_const))))

theorem measurable_chi_right (hg : Continuous g) (t u : ℝ) : Measurable fun v => chi g t u v :=
  (measurable_chi_uncurry hg t).comp (measurable_const.prodMk measurable_id)

theorem measurable_indDiff_uncurry (hg : Continuous g) (t : ℝ) :
    Measurable fun p : ℝ × ℝ => indDiff g t p.1 p.2 := by
  have hgm := hg.measurable
  refine Measurable.sub ?_ ?_ <;> refine Measurable.ite ?_ measurable_const measurable_const
  · exact measurableSet_le measurable_fst (measurable_snd.add (measurable_const.mul
      (hgm.comp measurable_snd)))
  · exact measurableSet_le measurable_fst measurable_snd

theorem measurable_indDiff_right (hg : Continuous g) (t u : ℝ) :
    Measurable fun v => indDiff g t u v :=
  (measurable_indDiff_uncurry hg t).comp (measurable_const.prodMk measurable_id)

/-! ### Localization and integrability -/

theorem chi_eq_zero_of_g_eq_zero (h : g v = 0) : chi g t u v = 0 := by
  simp [chi, h]

/-- For `u ∈ (0, 1)`, `χ_t(u, ·)` vanishes off a compact subinterval of `(0, 1)`. -/
theorem exists_chi_support (hg : Continuous g) (hg0 : ∀ v ∉ Ioo (0 : ℝ) 1, g v = 0)
    (ht : 0 < t) (hu : u ∈ Ioo (0 : ℝ) 1) :
    ∃ a b, 0 < a ∧ b < 1 ∧ ∀ v, chi g t u v ≠ 0 → v ∈ Icc a b := by
  have h0 : g 0 = 0 := hg0 0 (fun h => lt_irrefl _ h.1)
  have h1 : g 1 = 0 := hg0 1 (fun h => lt_irrefl _ h.2)
  have hu0 := hu.1
  have hu1 : 0 < 1 - u := by linarith [hu.2]
  obtain ⟨δ0, hδ0, hδ0g⟩ := Metric.continuous_iff.mp hg 0 (u / (2 * t)) (by positivity)
  obtain ⟨δ1, hδ1, hδ1g⟩ := Metric.continuous_iff.mp hg 1 ((1 - u) / (2 * t)) (by positivity)
  refine ⟨min (δ0 / 2) (u / 2), max (1 - δ1 / 2) ((1 + u) / 2), by positivity,
    max_lt (by linarith) (by linarith [hu.2]), fun v hv => ?_⟩
  have h14 := abs_sub_le_of_chi_ne_zero ht.le hv
  have hvI : v ∈ Ioo (0 : ℝ) 1 := by
    by_contra hvI
    exact hv (chi_eq_zero_of_g_eq_zero (hg0 v hvI))
  constructor
  · by_contra hlt
    push Not at hlt
    have hvd : dist v 0 < δ0 := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hvI.1]
      linarith [min_le_left (δ0 / 2) (u / 2)]
    have hgv := hδ0g v hvd
    rw [Real.dist_eq, h0, sub_zero] at hgv
    have : t * |g v| < u / 2 := by
      calc t * |g v| < t * (u / (2 * t)) := mul_lt_mul_of_pos_left hgv ht
        _ = u / 2 := by field_simp
    have hvu : u / 2 < |v - u| := by
      rw [abs_sub_comm, abs_of_pos (by linarith [min_le_right (δ0 / 2) (u / 2)])]
      linarith [min_le_right (δ0 / 2) (u / 2)]
    linarith
  · by_contra hlt
    push Not at hlt
    have hvd : dist v 1 < δ1 := by
      rw [Real.dist_eq, abs_of_neg (by linarith [hvI.2])]
      linarith [le_max_left (1 - δ1 / 2) ((1 + u) / 2)]
    have hgv := hδ1g v hvd
    rw [Real.dist_eq, h1, sub_zero] at hgv
    have : t * |g v| < (1 - u) / 2 := by
      calc t * |g v| < t * ((1 - u) / (2 * t)) := mul_lt_mul_of_pos_left hgv ht
        _ = (1 - u) / 2 := by field_simp
    have hvu : (1 - u) / 2 < |v - u| := by
      rw [abs_of_pos (by linarith [le_max_right (1 - δ1 / 2) ((1 + u) / 2)])]
      linarith [le_max_right (1 - δ1 / 2) ((1 + u) / 2)]
    linarith

/-- `v ↦ c(v) q(v)` is integrable on `(0, 1)` when `|c| ≤ K χ_t(u, ·)` and `u ∈ (0, 1)`. -/
theorem integrableOn_of_le_chi (hg : Continuous g) (hg0 : ∀ v ∉ Ioo (0 : ℝ) 1, g v = 0)
    (hq : LocallyIntegrableOn q (Ioo 0 1)) (ht : 0 < t) (hu : u ∈ Ioo (0 : ℝ) 1)
    {c : ℝ → ℝ} (hcm : AEStronglyMeasurable c (volume.restrict (Ioo 0 1))) {K : ℝ}
    (hc : ∀ v, |c v| ≤ K * chi g t u v) :
    IntegrableOn (fun v => c v * q v) (Ioo 0 1) := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_chi_support hg hg0 ht hu
  have hsub : Icc a b ⊆ Ioo 0 1 := fun v hv => ⟨ha.trans_le hv.1, hv.2.trans_lt hb⟩
  have hqI : IntegrableOn q (Icc a b) := hq.integrableOn_compact_subset hsub isCompact_Icc
  have hcK : ∀ v, |c v| ≤ |K| := fun v =>
    (hc v).trans ((mul_le_mul_of_nonneg_right (le_abs_self K) chi_nonneg).trans
      (mul_le_of_le_one_right (abs_nonneg K) chi_le_one))
  have hI : IntegrableOn (fun v => c v * q v) (Icc a b) := by
    refine (hqI.norm.const_mul |K|).mono' ((hcm.mono_measure
      (Measure.restrict_mono hsub le_rfl)).mul hqI.aestronglyMeasurable) (ae_of_all _ fun v => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hcK v) (abs_nonneg _)
  refine hI.of_forall_sdiff_eq_zero measurableSet_Ioo fun v hv => ?_
  have : c v = 0 := by
    by_contra hc0
    have hne : chi g t u v ≠ 0 := fun h => hc0 (abs_nonpos_iff.mp (by simpa [h] using hc v))
    exact hv.2 (hab v hne)
  rw [this, zero_mul]

theorem integrableOn_indDiff_mul (hg : Continuous g) (hg0 : ∀ v ∉ Ioo (0 : ℝ) 1, g v = 0)
    (hq : LocallyIntegrableOn q (Ioo 0 1)) (ht : 0 < t) (hu : u ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun v => indDiff g t u v * q v) (Ioo 0 1) :=
  integrableOn_of_le_chi hg hg0 hq ht hu (measurable_indDiff_right hg t u).aestronglyMeasurable
    (K := 1) fun _ => by rw [one_mul]; exact (abs_indDiff ht).le

/-! ### The bound on `A_ε^c` -/

theorem enorm_zeta_le (ht : 0 < t) :
    ‖zeta g q t u‖ₑ ≤ ENNReal.ofReal t⁻¹ *
      ∫⁻ v in Ioo 0 1, ENNReal.ofReal (chi g t u v) * ‖q v‖ₑ := by
  rw [zeta, enorm_neg, enorm_mul, Real.enorm_of_nonneg (inv_nonneg.mpr ht.le)]
  refine mul_le_mul_right ((enorm_integral_le_lintegral_enorm _).trans
    (lintegral_mono fun v => ?_)) _
  rw [enorm_mul, Real.enorm_eq_ofReal_abs, abs_indDiff ht]

theorem measurable_weightAc (hg : Continuous g) (ε : ℝ) : Measurable (weightAc g ε) := by
  unfold weightAc
  refine ((Measurable.indicator measurable_const ?_).add
    (Measurable.indicator measurable_const measurableSet_Iio)).add
    (Measurable.indicator measurable_const measurableSet_Ioi)
  exact measurableSet_le (continuous_abs.measurable.comp hg.measurable) measurable_const

theorem measurableSet_setA (hg : Continuous g) (ε : ℝ) : MeasurableSet (setA g ε) :=
  measurableSet_Ioo.inter (measurableSet_lt measurable_const
    (continuous_abs.measurable.comp hg.measurable))

theorem setA_subset (hε : 0 < ε) : setA g ε ⊆ Ioo 0 1 := fun u hu =>
  ⟨hε.trans hu.1.1, hu.1.2.trans (by linarith)⟩

/-- Off `A_ε`, a point lies below `ε`, above `1 - ε`, or has `|g| ≤ 2ε + √ε`. -/
theorem notMem_setA_cases (hu : u ∉ setA g ε) :
    u ≤ ε ∨ 1 - ε ≤ u ∨ |g u| ≤ 2 * ε + √ε := by
  by_contra h
  simp only [not_or, not_le] at h
  exact hu ⟨⟨h.1, h.2.1⟩, h.2.2⟩

theorem one_le_weightAc_of_lt (h : v < 2 * ε) : 1 ≤ weightAc g ε v := by
  unfold weightAc
  rw [indicator_of_mem (show v ∈ Iio (2 * ε) from h)]
  exact le_add_self.trans le_self_add

theorem one_le_weightAc_of_gt (h : 1 - 2 * ε < v) : 1 ≤ weightAc g ε v := by
  unfold weightAc
  rw [indicator_of_mem (show v ∈ Ioi (1 - 2 * ε) from h)]
  exact le_add_self

theorem one_le_weightAc_of_abs (h : |g v| ≤ 3 * ε + √ε) : 1 ≤ weightAc g ε v := by
  unfold weightAc
  rw [indicator_of_mem (show v ∈ {w | |g w| ≤ 3 * ε + √ε} from h)]
  exact le_self_add.trans le_self_add

theorem weightAc_ne_top (g : ℝ → ℝ) (ε v : ℝ) : weightAc g ε v ≠ ∞ := by
  unfold weightAc
  simp only [indicator_apply, Pi.one_apply]
  split_ifs <;> simp

/-- Display (31): the integral of `|ζ_t + g q|` over `A_ε^c` is at most `2 ∫ |g q| w_ε`. -/
theorem lintegral_compl_A_le (hg : Continuous g) (hε : 0 < ε) (ht : 0 < t)
    (hclose : ∀ u v, chi g t u v ≠ 0 → |g v - g u| ≤ ε) (hsmall : ∀ v, t * |g v| < ε)
    (hqm : AEStronglyMeasurable q (volume.restrict (Ioo 0 1))) :
    ∫⁻ u in Ioo 0 1 \ setA g ε, ‖zeta g q t u + g u * q u‖ₑ ≤
      2 * ∫⁻ v in Ioo 0 1, ‖g v * q v‖ₑ * weightAc g ε v := by
  have hS : MeasurableSet (Ioo 0 1 \ setA g ε) := measurableSet_Ioo.diff (measurableSet_setA hg ε)
  have hw1 : ∀ u ∈ Ioo 0 1 \ setA g ε, 1 ≤ weightAc g ε u := by
    intro u hu
    rcases notMem_setA_cases hu.2 with h | h | h
    · exact one_le_weightAc_of_lt (by linarith)
    · exact one_le_weightAc_of_gt (by linarith)
    · exact one_le_weightAc_of_abs (by linarith [Real.sqrt_nonneg ε])
  have hw2 : ∀ u ∈ Ioo 0 1 \ setA g ε, ∀ v, chi g t u v ≠ 0 → 1 ≤ weightAc g ε v := by
    intro u hu v hv
    have hgv := hclose u v hv
    have h14 := abs_lt.mp ((abs_sub_le_of_chi_ne_zero ht.le hv).trans_lt (hsmall v))
    rcases notMem_setA_cases hu.2 with h | h | h
    · exact one_le_weightAc_of_lt (by linarith)
    · exact one_le_weightAc_of_gt (by linarith)
    · refine one_le_weightAc_of_abs ?_
      have := abs_sub_abs_le_abs_sub (g v) (g u)
      linarith
  have hwm := measurable_weightAc hg ε
  have hqe : AEMeasurable (fun v => ‖q v‖ₑ) (volume.restrict (Ioo 0 1)) :=
    hqm.aemeasurable.enorm
  -- the `ζ` part
  have hzeta : ∫⁻ u in Ioo 0 1 \ setA g ε, ‖zeta g q t u‖ₑ ≤
      ∫⁻ v in Ioo 0 1, ‖g v * q v‖ₑ * weightAc g ε v := by
    have hjoint : AEMeasurable (Function.uncurry fun u v =>
        ENNReal.ofReal (chi g t u v) * ‖q v‖ₑ)
        ((volume.restrict (Ioo 0 1 \ setA g ε)).prod (volume.restrict (Ioo 0 1))) :=
      (measurable_chi_uncurry hg t).ennreal_ofReal.aemeasurable.mul hqe.comp_snd
    calc ∫⁻ u in Ioo 0 1 \ setA g ε, ‖zeta g q t u‖ₑ
        ≤ ∫⁻ u in Ioo 0 1 \ setA g ε, ENNReal.ofReal t⁻¹ *
            ∫⁻ v in Ioo 0 1, ENNReal.ofReal (chi g t u v) * ‖q v‖ₑ :=
          lintegral_mono fun u => enorm_zeta_le ht
      _ = ENNReal.ofReal t⁻¹ * ∫⁻ v in Ioo 0 1, ‖q v‖ₑ *
            ∫⁻ u in Ioo 0 1 \ setA g ε, ENNReal.ofReal (chi g t u v) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap hjoint]
          congr 1
          refine lintegral_congr fun v => ?_
          rw [lintegral_mul_const' _ _ (by
            exact (enorm_ne_top : ‖q v‖ₑ ≠ ∞)), mul_comm]
      _ ≤ ENNReal.ofReal t⁻¹ * ∫⁻ v in Ioo 0 1, ‖q v‖ₑ *
            (weightAc g ε v * ENNReal.ofReal (t * |g v|)) := by
          refine mul_le_mul_right (lintegral_mono fun v => mul_le_mul_right ?_ _) _
          rw [← lintegral_chi_du g t v, ← lintegral_const_mul' _ _ (weightAc_ne_top g ε v)]
          calc ∫⁻ u in Ioo 0 1 \ setA g ε, ENNReal.ofReal (chi g t u v)
              ≤ ∫⁻ u in Ioo 0 1 \ setA g ε, weightAc g ε v * ENNReal.ofReal (chi g t u v) :=
                setLIntegral_mono' hS fun u hu => by
                  by_cases hc : chi g t u v = 0
                  · simp [hc]
                  · calc ENNReal.ofReal (chi g t u v) = 1 * ENNReal.ofReal (chi g t u v) :=
                          (one_mul _).symm
                      _ ≤ weightAc g ε v * ENNReal.ofReal (chi g t u v) :=
                          mul_le_mul_left (hw2 u hu v hc) _
            _ ≤ ∫⁻ u, weightAc g ε v * ENNReal.ofReal (chi g t u v) :=
                setLIntegral_le_lintegral _ _
      _ = ∫⁻ v in Ioo 0 1, ‖g v * q v‖ₑ * weightAc g ε v := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun v => ?_
          rw [enorm_mul, Real.enorm_eq_ofReal_abs (g v)]
          calc ENNReal.ofReal t⁻¹ * (‖q v‖ₑ * (weightAc g ε v * ENNReal.ofReal (t * |g v|)))
              = (ENNReal.ofReal t⁻¹ * ENNReal.ofReal (t * |g v|)) * ‖q v‖ₑ *
                  weightAc g ε v := by ring
            _ = ENNReal.ofReal |g v| * ‖q v‖ₑ * weightAc g ε v := by
                rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ht.le), ← mul_assoc,
                  inv_mul_cancel₀ ht.ne', one_mul]
  have hgq : AEMeasurable (fun u => ‖g u * q u‖ₑ) (volume.restrict (Ioo 0 1 \ setA g ε)) :=
    ((hg.aestronglyMeasurable.mul hqm).aemeasurable.enorm).mono_measure
      (Measure.restrict_mono sdiff_subset le_rfl)
  have hpart : ∫⁻ u in Ioo 0 1 \ setA g ε, ‖g u * q u‖ₑ ≤
      ∫⁻ v in Ioo 0 1, ‖g v * q v‖ₑ * weightAc g ε v := by
    calc ∫⁻ u in Ioo 0 1 \ setA g ε, ‖g u * q u‖ₑ
        ≤ ∫⁻ u in Ioo 0 1 \ setA g ε, ‖g u * q u‖ₑ * weightAc g ε u :=
          setLIntegral_mono' hS fun u hu => by
            calc ‖g u * q u‖ₑ = ‖g u * q u‖ₑ * 1 := (mul_one _).symm
              _ ≤ ‖g u * q u‖ₑ * weightAc g ε u := mul_le_mul_right (hw1 u hu) _
      _ ≤ ∫⁻ v in Ioo 0 1, ‖g v * q v‖ₑ * weightAc g ε v := lintegral_mono_set sdiff_subset
  calc ∫⁻ u in Ioo 0 1 \ setA g ε, ‖zeta g q t u + g u * q u‖ₑ
      ≤ ∫⁻ u in Ioo 0 1 \ setA g ε, (‖zeta g q t u‖ₑ + ‖g u * q u‖ₑ) :=
        lintegral_mono fun u => enorm_add_le _ _
    _ = (∫⁻ u in Ioo 0 1 \ setA g ε, ‖zeta g q t u‖ₑ) +
          ∫⁻ u in Ioo 0 1 \ setA g ε, ‖g u * q u‖ₑ := lintegral_add_right' _ hgq
    _ ≤ (∫⁻ v in Ioo 0 1, ‖g v * q v‖ₑ * weightAc g ε v) +
          ∫⁻ v in Ioo 0 1, ‖g v * q v‖ₑ * weightAc g ε v := add_le_add hzeta hpart
    _ = 2 * ∫⁻ v in Ioo 0 1, ‖g v * q v‖ₑ * weightAc g ε v := (two_mul _).symm

/-! ### The normalized kernel `χ_{t,ε}` -/

/-- `D_t(u) = ∫_0^1 χ_t(u, w) dw`. -/
noncomputable def chiMass (g : ℝ → ℝ) (t u : ℝ) : ℝ≥0∞ :=
  ∫⁻ w in Ioo 0 1, ENNReal.ofReal (chi g t u w)

open Classical in
/-- `χ_{t,ε}(u, v) = χ_t(u, v) / D_t(u)` if `D_t(u) ≥ t √ε`, and `0` otherwise. -/
noncomputable def chiNorm (g : ℝ → ℝ) (t ε u v : ℝ) : ℝ :=
  if ENNReal.ofReal (t * √ε) ≤ chiMass g t u then chi g t u v / (chiMass g t u).toReal else 0

/-- `ζ_{t,ε}(u) = -∫_0^1 χ_{t,ε}(u, v) g(v) q(v) dv`. -/
noncomputable def zetaEps (g q : ℝ → ℝ) (t ε u : ℝ) : ℝ :=
  -∫ v in Ioo 0 1, chiNorm g t ε u v * (g v * q v)

theorem chiMass_le_one : chiMass g t u ≤ 1 := by
  calc chiMass g t u ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, 1 :=
        lintegral_mono fun w => ENNReal.ofReal_le_one.mpr chi_le_one
    _ = 1 := by rw [setLIntegral_const, one_mul, Real.volume_Ioo]; norm_num

theorem chiMass_ne_top : chiMass g t u ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top chiMass_le_one

theorem measurable_chiMass (hg : Continuous g) (t : ℝ) : Measurable (chiMass g t) :=
  (measurable_chi_uncurry hg t).ennreal_ofReal.lintegral_prod_right'

theorem measurable_chiNorm_uncurry (hg : Continuous g) (t ε : ℝ) :
    Measurable fun p : ℝ × ℝ => chiNorm g t ε p.1 p.2 := by
  unfold chiNorm
  refine Measurable.ite (measurableSet_le measurable_const
    ((measurable_chiMass hg t).comp measurable_fst)) ?_ measurable_const
  exact (measurable_chi_uncurry hg t).div ((measurable_chiMass hg t).ennreal_toReal.comp
    measurable_fst)

theorem chiNorm_nonneg : 0 ≤ chiNorm g t ε u v := by
  unfold chiNorm
  split_ifs
  · exact div_nonneg chi_nonneg ENNReal.toReal_nonneg
  · exact le_rfl

theorem chiNorm_le (ht : 0 < t) (hε : 0 < ε) : chiNorm g t ε u v ≤ chi g t u v / (t * √ε) := by
  have hpos : 0 < t * √ε := by positivity
  unfold chiNorm
  split_ifs with h
  · have : t * √ε ≤ (chiMass g t u).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal chiMass_ne_top).mp h
    exact div_le_div_of_nonneg_left chi_nonneg hpos this
  · exact div_nonneg chi_nonneg hpos.le

theorem chiNorm_eq_zero (h : chi g t u v = 0) : chiNorm g t ε u v = 0 := by
  unfold chiNorm
  split_ifs <;> simp [h]

/-- Display (22): `∫ χ_{t,ε}(u, v) du ≤ ε^{-1/2} |g(v)|`. -/
theorem lintegral_chiNorm_du (ht : 0 < t) (hε : 0 < ε) (v : ℝ) :
    ∫⁻ u, ENNReal.ofReal (chiNorm g t ε u v) ≤ ENNReal.ofReal (|g v| / √ε) := by
  have hs : 0 < √ε := Real.sqrt_pos.mpr hε
  calc ∫⁻ u, ENNReal.ofReal (chiNorm g t ε u v)
      ≤ ∫⁻ u, ENNReal.ofReal (t * √ε)⁻¹ * ENNReal.ofReal (chi g t u v) :=
        lintegral_mono fun u => by
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal ((chiNorm_le ht hε).trans_eq (div_eq_inv_mul _ _))
    _ = ENNReal.ofReal (t * √ε)⁻¹ * ENNReal.ofReal (t * |g v|) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_chi_du]
    _ = ENNReal.ofReal (|g v| / √ε) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp

/-! ### Smallness of `t` -/

/-- The conditions on `t` used on `A_ε`: `|g| ≤ M`, `t |g| < ε`, and `g` varies by at most `ε`
over distances `t M`. -/
structure SmallT (g : ℝ → ℝ) (t ε M : ℝ) : Prop where
  pos : 0 < t
  bound : ∀ v, |g v| ≤ M
  small : ∀ v, t * |g v| < ε
  close : ∀ u v, |v - u| ≤ t * M → |g v - g u| ≤ ε

theorem SmallT.chi_close (h : SmallT g t ε M) (u v : ℝ) (hv : chi g t u v ≠ 0) :
    |g v - g u| ≤ ε :=
  h.close u v ((abs_sub_le_of_chi_ne_zero h.pos.le hv).trans
    (mul_le_mul_of_nonneg_left (h.bound v) h.pos.le))

theorem SmallT.chiMass_bounds (h : SmallT g t ε M) (hε : 0 < ε) (hu : u ∈ setA g ε) :
    ENNReal.ofReal (t * (|g u| - 2 * ε)) ≤ chiMass g t u ∧
      chiMass g t u ≤ ENNReal.ofReal (t * (|g u| + 2 * ε)) := by
  have ht := h.pos
  have e1 : t * max (g u) 0 ≤ t * |g u| :=
    mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) ht.le
  have e2 : -(t * |g u|) ≤ t * min (g u) 0 := by
    have := mul_le_mul_of_nonneg_left
      (le_min (neg_abs_le (g u)) (show -|g u| ≤ (0 : ℝ) by linarith [abs_nonneg (g u)])) ht.le
    linarith [show t * -|g u| = -(t * |g u|) by ring]
  have hs := h.small u
  have htε : 0 < t * ε := mul_pos ht hε
  have hMu := mul_le_mul_of_nonneg_left (h.bound u) ht.le
  constructor
  · refine lintegral_chi_dv_ge ht hε (fun v hv => ?_) (fun v hv => h.close u v ?_)
    · obtain ⟨⟨hu1, hu2⟩, -⟩ := hu
      exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
    · rw [abs_le]
      constructor
      · linarith [hv.1]
      · linarith [hv.2]
  · exact (setLIntegral_le_lintegral _ _).trans
      (lintegral_chi_dv_le ht hε.le fun v hv => h.chi_close u v hv)

theorem SmallT.toReal_chiMass_bounds (h : SmallT g t ε M) (hε : 0 < ε) (hu : u ∈ setA g ε) :
    t * (|g u| - 2 * ε) ≤ (chiMass g t u).toReal ∧
      (chiMass g t u).toReal ≤ t * (|g u| + 2 * ε) := by
  obtain ⟨h1, h2⟩ := h.chiMass_bounds hε hu
  exact ⟨(ENNReal.ofReal_le_iff_le_toReal chiMass_ne_top).mp h1,
    ENNReal.toReal_le_of_le_ofReal (by nlinarith [h.pos, abs_nonneg (g u)]) h2⟩

/-- Display (24). -/
theorem SmallT.le_chiMass (h : SmallT g t ε M) (hε : 0 < ε) (hu : u ∈ setA g ε) :
    ENNReal.ofReal (t * √ε) ≤ chiMass g t u := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (h.chiMass_bounds hε hu).1
  have := hu.2
  nlinarith [h.pos]

theorem SmallT.chiMass_toReal_pos (h : SmallT g t ε M) (hε : 0 < ε) (hu : u ∈ setA g ε) :
    0 < (chiMass g t u).toReal := by
  have h1 := (ENNReal.ofReal_le_iff_le_toReal chiMass_ne_top).mp (h.le_chiMass hε hu)
  have h2 : 0 < t * √ε := mul_pos h.pos (Real.sqrt_pos.mpr hε)
  linarith

theorem SmallT.chiNorm_eq (h : SmallT g t ε M) (hε : 0 < ε) (hu : u ∈ setA g ε) (v : ℝ) :
    chiNorm g t ε u v = chi g t u v / (chiMass g t u).toReal := by
  unfold chiNorm
  rw [ite_eq_left (h.le_chiMass hε hu)]

/-- Display (25): `∫_0^1 χ_{t,ε}(u, v) dv = 1` on `A_ε`. -/
theorem SmallT.integral_chiNorm (h : SmallT g t ε M) (hg : Continuous g) (hε : 0 < ε)
    (hu : u ∈ setA g ε) : ∫ v in Ioo 0 1, chiNorm g t ε u v = 1 := by
  simp_rw [h.chiNorm_eq hε hu]
  rw [integral_div, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => chi_nonneg)
    (measurable_chi_right hg t u).aestronglyMeasurable]
  exact div_self (h.chiMass_toReal_pos hε hu).ne'

/-- The pointwise bound behind display (36). -/
theorem SmallT.abs_chiNorm_mul_sub_le (h : SmallT g t ε M) (hε : 0 < ε) (hu : u ∈ setA g ε)
    (v : ℝ) :
    |chiNorm g t ε u v * g v - t⁻¹ * indDiff g t u v| ≤ 3 * ε * chiNorm g t ε u v := by
  by_cases hc : chi g t u v = 0
  · have h1 : |indDiff g t u v| = 0 := by rw [abs_indDiff h.pos, hc]
    rw [chiNorm_eq_zero hc, abs_eq_zero.mp h1]
    simp
  have hc1 : chi g t u v = 1 := chi_eq_one (chi_eq_one_of_ne_zero hc)
  set D := (chiMass g t u).toReal with hDdef
  have hD := h.chiMass_toReal_pos hε hu
  obtain ⟨hD1, hD2⟩ := h.toReal_chiMass_bounds hε hu
  have ht := h.pos
  have hgv := h.chi_close u v hc
  have habs := abs_sub_abs_le_abs_sub (g v) (g u)
  have habs' := abs_sub_abs_le_abs_sub (g u) (g v)
  rw [h.chiNorm_eq hε hu, indDiff_eq_sign_mul_chi ht, hc1]
  have hsabs : |Real.sign (g v)| ≤ 1 := by
    rcases lt_trichotomy (g v) 0 with hh | hh | hh
    · simp [Real.sign_of_neg hh]
    · simp [hh]
    · simp [Real.sign_of_pos hh]
  have hsg : g v = Real.sign (g v) * |g v| := by
    rcases lt_trichotomy (g v) 0 with hh | hh | hh
    · rw [Real.sign_of_neg hh, abs_of_neg hh]; ring
    · simp [hh]
    · rw [Real.sign_of_pos hh, abs_of_pos hh]; ring
  have h3 : abs (|g v| - |g u|) ≤ ε := (abs_abs_sub_abs_le_abs_sub _ _).trans hgv
  set sg := Real.sign (g v) with hsgdef
  set a := |g v| with hadef
  have hD0 : D ≠ 0 := hD.ne'
  have ht0 : t ≠ 0 := ht.ne'
  have key : 1 / D * g v - t⁻¹ * (sg * 1) = sg * ((a - D / t) / D) := by
    rw [hsg]
    field_simp
  rw [key, abs_mul, abs_div, abs_of_pos hD]
  have hnum : |(a - D / t)| ≤ 3 * ε := by
    have hDt1 : |g u| - 2 * ε ≤ D / t := by rw [le_div_iff₀ ht]; linarith
    have hDt2 : D / t ≤ |g u| + 2 * ε := by rw [div_le_iff₀ ht]; linarith
    rw [abs_le]
    have h3' := abs_le.mp h3
    constructor <;> linarith
  calc |sg| * (|(a - D / t)| / D) ≤ 1 * (3 * ε / D) :=
        mul_le_mul hsabs (div_le_div_of_nonneg_right hnum hD.le)
          (div_nonneg (abs_nonneg _) hD.le) zero_le_one
    _ = 3 * ε * (1 / D) := by ring

/-! ### Display (37): `ζ_t` against `ζ_{t,ε}` on `A_ε` -/

theorem measurable_chiNorm_left (hg : Continuous g) (t ε v : ℝ) :
    Measurable fun u => chiNorm g t ε u v :=
  (measurable_chiNorm_uncurry hg t ε).comp (measurable_id.prodMk measurable_const)

theorem measurable_chiNorm_right (hg : Continuous g) (t ε u : ℝ) :
    Measurable fun v => chiNorm g t ε u v :=
  (measurable_chiNorm_uncurry hg t ε).comp (measurable_const.prodMk measurable_id)

/-- Tonelli combined with display (22). -/
theorem lintegral_lintegral_chiNorm_le (hg : Continuous g) (ht : 0 < t) (hε : 0 < ε)
    (S : Set ℝ) {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ u in S, ∫⁻ v in Ioo 0 1, ENNReal.ofReal (chiNorm g t ε u v) * h v ≤
      ∫⁻ v in Ioo 0 1, ENNReal.ofReal (|g v| / √ε) * h v := by
  have hjoint : AEMeasurable (Function.uncurry fun u v =>
      ENNReal.ofReal (chiNorm g t ε u v) * h v)
      ((volume.restrict S).prod (volume.restrict (Ioo 0 1))) :=
    ((measurable_chiNorm_uncurry hg t ε).ennreal_ofReal.mul (hh.comp measurable_snd)).aemeasurable
  rw [lintegral_lintegral_swap hjoint]
  refine lintegral_mono fun v => ?_
  rw [lintegral_mul_const _ (measurable_chiNorm_left hg t ε v).ennreal_ofReal]
  exact mul_le_mul_left ((setLIntegral_le_lintegral _ _).trans (lintegral_chiNorm_du ht hε v)) _

theorem measurable_lintegral_chiNorm_mul (hg : Continuous g) (t ε : ℝ) {h : ℝ → ℝ≥0∞}
    (hh : Measurable h) :
    Measurable fun u => ∫⁻ v in Ioo 0 1, ENNReal.ofReal (chiNorm g t ε u v) * h v :=
  Measurable.lintegral_prod_right'
    (f := fun p : ℝ × ℝ => ENNReal.ofReal (chiNorm g t ε p.1 p.2) * h p.2)
    ((measurable_chiNorm_uncurry hg t ε).ennreal_ofReal.mul (hh.comp measurable_snd))

theorem SmallT.integrableOn_chiNorm_mul (h : SmallT g t ε M) (hg : Continuous g)
    (hg0 : ∀ v ∉ Ioo (0 : ℝ) 1, g v = 0) (hq : LocallyIntegrableOn q (Ioo 0 1)) (hε : 0 < ε)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun v => chiNorm g t ε u v * (g v * q v)) (Ioo 0 1) := by
  have hpos : 0 < t * √ε := mul_pos h.pos (Real.sqrt_pos.mpr hε)
  have := integrableOn_of_le_chi hg hg0 hq h.pos hu (c := fun v => chiNorm g t ε u v * g v)
    ((measurable_chiNorm_right hg t ε u).mul hg.measurable).aestronglyMeasurable
    (K := M / (t * √ε)) fun v => by
      rw [abs_mul, abs_of_nonneg chiNorm_nonneg]
      calc chiNorm g t ε u v * |g v| ≤ chi g t u v / (t * √ε) * M :=
            mul_le_mul (chiNorm_le h.pos hε) (h.bound v) (abs_nonneg _)
              (div_nonneg chi_nonneg hpos.le)
        _ = M / (t * √ε) * chi g t u v := by ring
  simpa only [mul_assoc] using this

/-- The pointwise form of display (37). -/
theorem SmallT.enorm_zeta_sub_zetaEps_le (h : SmallT g t ε M) (hg : Continuous g)
    (hg0 : ∀ v ∉ Ioo (0 : ℝ) 1, g v = 0) (hq : LocallyIntegrableOn q (Ioo 0 1)) (hε : 0 < ε)
    (hu : u ∈ setA g ε) :
    ‖zeta g q t u - zetaEps g q t ε u‖ₑ ≤
      ENNReal.ofReal (3 * ε) * ∫⁻ v in Ioo 0 1, ENNReal.ofReal (chiNorm g t ε u v) * ‖q v‖ₑ := by
  have hu' := setA_subset hε hu
  have hI1 := h.integrableOn_chiNorm_mul hg hg0 hq hε hu'
  have hI2 := (integrableOn_indDiff_mul hg hg0 hq h.pos hu').const_mul t⁻¹
  have heq : zeta g q t u - zetaEps g q t ε u =
      ∫ v in Ioo 0 1, (chiNorm g t ε u v * g v - t⁻¹ * indDiff g t u v) * q v := by
    rw [zeta, zetaEps, ← integral_const_mul, neg_sub_neg, ← integral_sub hI1 hI2]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only
    ring
  rw [heq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun v => ?_)
  rw [enorm_mul, Real.enorm_eq_ofReal_abs, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 3 * ε)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (h.abs_chiNorm_mul_sub_le hε hu v)) _

theorem lintegral_P_le (hg : Continuous g) (ht : 0 < t) (hε : 0 < ε) (hqm : Measurable q)
    (S : Set ℝ) :
    ∫⁻ u in S, ENNReal.ofReal (3 * ε) *
        ∫⁻ v in Ioo 0 1, ENNReal.ofReal (chiNorm g t ε u v) * ‖q v‖ₑ ≤
      ENNReal.ofReal (3 * √ε) * ∫⁻ v in Ioo 0 1, ‖g v * q v‖ₑ := by
  calc ∫⁻ u in S, ENNReal.ofReal (3 * ε) *
        ∫⁻ v in Ioo 0 1, ENNReal.ofReal (chiNorm g t ε u v) * ‖q v‖ₑ
      ≤ ENNReal.ofReal (3 * ε) * ∫⁻ v in Ioo 0 1, ENNReal.ofReal (|g v| / √ε) * ‖q v‖ₑ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right (lintegral_lintegral_chiNorm_le hg ht hε _ hqm.enorm) _
    _ = ENNReal.ofReal (3 * √ε) * ∫⁻ v in Ioo 0 1, ‖g v * q v‖ₑ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun v => ?_
        rw [enorm_mul, Real.enorm_eq_ofReal_abs (g v), ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [show 3 * ε * (|g v| / √ε) = 3 * (ε / √ε) * |g v| by ring, Real.div_sqrt]

/-! ### Display (39): `ζ_{t,ε}` against `-g q` on `A_ε` -/

theorem SmallT.lintegral_chiNorm (h : SmallT g t ε M) (hg : Continuous g) (hε : 0 < ε)
    (hu : u ∈ setA g ε) : ∫⁻ v in Ioo 0 1, ENNReal.ofReal (chiNorm g t ε u v) = 1 := by
  have h1 := h.integral_chiNorm hg hε hu
  have hI : IntegrableOn (fun v => chiNorm g t ε u v) (Ioo 0 1) :=
    Integrable.of_integral_ne_zero (by rw [h1]; exact one_ne_zero)
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ => chiNorm_nonneg), h1,
    ENNReal.ofReal_one]

/-- The pointwise form of display (39), with an approximant `f` of `g q` whose oscillation over
distances `t M` is at most `η`. -/
theorem SmallT.enorm_zetaEps_add_le (h : SmallT g t ε M) (hg : Continuous g)
    (hg0 : ∀ v ∉ Ioo (0 : ℝ) 1, g v = 0) (hq : LocallyIntegrableOn q (Ioo 0 1)) (hε : 0 < ε)
    (hu : u ∈ setA g ε) {f : ℝ → ℝ} {η : ℝ}
    (hfη : ∀ u v, |v - u| ≤ t * M → |f v - f u| ≤ η) :
    ‖zetaEps g q t ε u + g u * q u‖ₑ ≤ ‖g u * q u - f u‖ₑ + (ENNReal.ofReal η +
      ∫⁻ v in Ioo 0 1, ENNReal.ofReal (chiNorm g t ε u v) * ‖f v - g v * q v‖ₑ) := by
  have hu' := setA_subset hε hu
  have h1 := h.integral_chiNorm hg hε hu
  have hI : IntegrableOn (fun v => chiNorm g t ε u v) (Ioo 0 1) :=
    Integrable.of_integral_ne_zero (by rw [h1]; exact one_ne_zero)
  have hI1 := h.integrableOn_chiNorm_mul hg hg0 hq hε hu'
  have heq : zetaEps g q t ε u + g u * q u =
      ∫ v in Ioo 0 1, (chiNorm g t ε u v * (g u * q u) - chiNorm g t ε u v * (g v * q v)) := by
    rw [integral_sub (hI.mul_const _) hI1, integral_mul_const, h1, one_mul, zetaEps]
    ring
  have hcm := (measurable_chiNorm_right hg t ε u).ennreal_ofReal
  have hpt : ∀ v, ‖chiNorm g t ε u v * (g u * q u) - chiNorm g t ε u v * (g v * q v)‖ₑ ≤
      ENNReal.ofReal (chiNorm g t ε u v) * ‖g u * q u - f u‖ₑ +
        (ENNReal.ofReal (chiNorm g t ε u v) * ENNReal.ofReal η +
          ENNReal.ofReal (chiNorm g t ε u v) * ‖f v - g v * q v‖ₑ) := by
    intro v
    by_cases hc : chiNorm g t ε u v = 0
    · simp [hc]
    have hchi : chi g t u v ≠ 0 := fun h0 => hc (chiNorm_eq_zero h0)
    have hd : |v - u| ≤ t * M := (abs_sub_le_of_chi_ne_zero h.pos.le hchi).trans
      (mul_le_mul_of_nonneg_left (h.bound v) h.pos.le)
    have hfe : ‖f u - f v‖ₑ ≤ ENNReal.ofReal η := by
      rw [Real.enorm_eq_ofReal_abs, abs_sub_comm]
      exact ENNReal.ofReal_le_ofReal (hfη u v hd)
    rw [← mul_sub, enorm_mul, Real.enorm_of_nonneg chiNorm_nonneg, ← mul_add, ← mul_add]
    refine mul_le_mul_right ?_ _
    calc ‖g u * q u - g v * q v‖ₑ
        = ‖(g u * q u - f u) + ((f u - f v) + (f v - g v * q v))‖ₑ := by congr 1; ring
      _ ≤ ‖g u * q u - f u‖ₑ + (‖f u - f v‖ₑ + ‖f v - g v * q v‖ₑ) :=
          (enorm_add_le _ _).trans (add_le_add le_rfl (enorm_add_le _ _))
      _ ≤ ‖g u * q u - f u‖ₑ + (ENNReal.ofReal η + ‖f v - g v * q v‖ₑ) :=
          add_le_add le_rfl (add_le_add hfe le_rfl)
  rw [heq]
  refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono hpt).trans_eq ?_)
  rw [lintegral_add_left (hcm.mul_const _), lintegral_add_left (hcm.mul_const _),
    lintegral_mul_const _ hcm, lintegral_mul_const _ hcm, h.lintegral_chiNorm hg hε hu,
    one_mul, one_mul]

/-! ### Steps 3-4: the combined bound and the limit -/

/-- For `t` small (`SmallT`) and an approximant `f` of `g q` with oscillation at most `η` over
distances `t M` and `L¹(0, 1)` error at most `η`, the `L¹(0, 1)` distance between `ζ_t` and
`-g q` is bounded by `2 B(ε) + 3 √ε ‖g q‖ + η (2 + M / √ε)`. -/
theorem SmallT.lintegral_zeta_add_le (h : SmallT g t ε M) (hg : Continuous g)
    (hg0 : ∀ v ∉ Ioo (0 : ℝ) 1, g v = 0) (hq : LocallyIntegrableOn q (Ioo 0 1))
    (hqm : Measurable q) (hε : 0 < ε) {f : ℝ → ℝ} (hf : Measurable f) {η : ℝ}
    (hfη : ∀ u v, |v - u| ≤ t * M → |f v - f u| ≤ η)
    (hfa : ∫⁻ v in Ioo 0 1, ‖g v * q v - f v‖ₑ ≤ ENNReal.ofReal η) :
    ∫⁻ u in Ioo 0 1, ‖zeta g q t u + g u * q u‖ₑ ≤
      (2 * (∫⁻ v in Ioo 0 1, ‖g v * q v‖ₑ * weightAc g ε v) +
        ENNReal.ofReal (3 * √ε) * ∫⁻ v in Ioo 0 1, ‖g v * q v‖ₑ) +
        (ENNReal.ofReal η + (ENNReal.ofReal η + ENNReal.ofReal (M / √ε) * ENNReal.ofReal η)) := by
  have hA := measurableSet_setA hg ε
  have hAI := setA_subset (g := g) hε
  have hgqm : Measurable fun v => g v * q v := hg.measurable.mul hqm
  have hdm : Measurable fun v => ‖f v - g v * q v‖ₑ := (hf.sub hgqm).enorm
  have hPm := (measurable_lintegral_chiNorm_mul hg t ε hqm.enorm).const_mul
    (ENNReal.ofReal (3 * ε))
  have hRm := measurable_lintegral_chiNorm_mul hg t ε hdm
  have hSm : Measurable fun u => ‖g u * q u - f u‖ₑ := (hgqm.sub hf).enorm
  -- the part on `A_ε`
  have hApart : ∫⁻ u in setA g ε, ‖zeta g q t u + g u * q u‖ₑ ≤
      ENNReal.ofReal (3 * √ε) * (∫⁻ v in Ioo 0 1, ‖g v * q v‖ₑ) +
        (ENNReal.ofReal η + (ENNReal.ofReal η + ENNReal.ofReal (M / √ε) * ENNReal.ofReal η)) := by
    calc ∫⁻ u in setA g ε, ‖zeta g q t u + g u * q u‖ₑ
        ≤ ∫⁻ u in setA g ε, (ENNReal.ofReal (3 * ε) *
            ∫⁻ v in Ioo 0 1, ENNReal.ofReal (chiNorm g t ε u v) * ‖q v‖ₑ) +
            (‖g u * q u - f u‖ₑ + (ENNReal.ofReal η +
              ∫⁻ v in Ioo 0 1, ENNReal.ofReal (chiNorm g t ε u v) * ‖f v - g v * q v‖ₑ)) :=
          setLIntegral_mono' hA fun u hu => by
            calc ‖zeta g q t u + g u * q u‖ₑ
                = ‖(zeta g q t u - zetaEps g q t ε u) + (zetaEps g q t ε u + g u * q u)‖ₑ := by
                  congr 1; ring
              _ ≤ _ := enorm_add_le _ _
              _ ≤ _ := add_le_add (h.enorm_zeta_sub_zetaEps_le hg hg0 hq hε hu)
                  (h.enorm_zetaEps_add_le hg hg0 hq hε hu hfη)
      _ = (∫⁻ u in setA g ε, ENNReal.ofReal (3 * ε) *
            ∫⁻ v in Ioo 0 1, ENNReal.ofReal (chiNorm g t ε u v) * ‖q v‖ₑ) +
            ((∫⁻ u in setA g ε, ‖g u * q u - f u‖ₑ) + ((∫⁻ _ in setA g ε, ENNReal.ofReal η) +
              ∫⁻ u in setA g ε,
                ∫⁻ v in Ioo 0 1, ENNReal.ofReal (chiNorm g t ε u v) * ‖f v - g v * q v‖ₑ)) := by
          rw [lintegral_add_left hPm, lintegral_add_left hSm, lintegral_add_left measurable_const]
      _ ≤ _ := by
          refine add_le_add (lintegral_P_le hg h.pos hε hqm _) (add_le_add ?_ (add_le_add ?_ ?_))
          · exact (lintegral_mono_set hAI).trans hfa
          · rw [setLIntegral_const]
            refine mul_le_of_le_one_right' ((measure_mono hAI).trans ?_)
            rw [Real.volume_Ioo]
            norm_num
          · refine (lintegral_lintegral_chiNorm_le hg h.pos hε _ hdm).trans ?_
            calc ∫⁻ v in Ioo 0 1, ENNReal.ofReal (|g v| / √ε) * ‖f v - g v * q v‖ₑ
                ≤ ∫⁻ v in Ioo 0 1, ENNReal.ofReal (M / √ε) * ‖f v - g v * q v‖ₑ :=
                  lintegral_mono fun v => mul_le_mul_left (ENNReal.ofReal_le_ofReal
                    (div_le_div_of_nonneg_right (h.bound v) (Real.sqrt_nonneg ε))) _
              _ = ENNReal.ofReal (M / √ε) * ∫⁻ v in Ioo 0 1, ‖g v * q v - f v‖ₑ := by
                  rw [lintegral_const_mul _ hdm]
                  simp_rw [enorm_sub_rev (f _)]
              _ ≤ _ := mul_le_mul_right hfa _
  have hBpart := lintegral_compl_A_le (q := q) hg hε h.pos (fun u v hv => h.chi_close u v hv)
    h.small hqm.aestronglyMeasurable
  rw [← lintegral_inter_add_sdiff _ (Ioo 0 1) hA, inter_eq_right.mpr hAI]
  calc _ ≤ _ := add_le_add hApart hBpart
    _ = _ := by ring

theorem weightAc_le_three (g : ℝ → ℝ) (ε v : ℝ) : weightAc g ε v ≤ 3 := by
  have hi : ∀ s : Set ℝ, s.indicator (1 : ℝ → ℝ≥0∞) v ≤ 1 := fun s => by
    by_cases hv : v ∈ s <;> simp [hv]
  calc weightAc g ε v ≤ 1 + 1 + 1 := add_le_add (add_le_add (hi _) (hi _)) (hi _)
    _ = 3 := by norm_num

/-- `B(ε) = ∫_0^1 |g q| w_ε → 0` as `ε ↓ 0`, by dominated convergence. -/
theorem tendsto_lintegral_weightAc (hg : Continuous g)
    (hgqm : Measurable fun v => g v * q v) (hC : ∫⁻ v in Ioo 0 1, ‖g v * q v‖ₑ ≠ ∞) :
    Tendsto (fun ε => ∫⁻ v in Ioo 0 1, ‖g v * q v‖ₑ * weightAc g ε v) (𝓝[>] 0) (𝓝 0) := by
  have hlim : ∀ᵐ v ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      Tendsto (fun ε => ‖g v * q v‖ₑ * weightAc g ε v) (𝓝[>] 0) (𝓝 0) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun v hv => ?_
    by_cases hgv : g v = 0
    · simp only [hgv, zero_mul, enorm_zero]
      exact tendsto_const_nhds
    have h1 : Tendsto (fun ε : ℝ => 3 * ε + √ε) (𝓝 0) (𝓝 0) := by
      exact (by fun_prop : Continuous fun ε : ℝ => 3 * ε + √ε).tendsto' 0 0 (by simp)
    have h2 : Tendsto (fun ε : ℝ => 2 * ε) (𝓝 0) (𝓝 0) := by
      exact (by fun_prop : Continuous fun ε : ℝ => 2 * ε).tendsto' 0 0 (by simp)
    have h3 : Tendsto (fun ε : ℝ => 1 - 2 * ε) (𝓝 0) (𝓝 1) := by
      exact (by fun_prop : Continuous fun ε : ℝ => 1 - 2 * ε).tendsto' 0 1 (by simp)
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), weightAc g ε v = 0 := by
      filter_upwards [nhdsWithin_le_nhds ((h1.eventually (gt_mem_nhds (abs_pos.mpr hgv))).and
        ((h2.eventually (gt_mem_nhds hv.1)).and (h3.eventually (lt_mem_nhds hv.2))))]
        with ε ⟨e1, e2, e3⟩
      unfold weightAc
      rw [indicator_of_notMem (show v ∉ {w | |g w| ≤ 3 * ε + √ε} from not_le.mpr e1),
        indicator_of_notMem (show v ∉ Iio (2 * ε) from not_lt.mpr e2.le),
        indicator_of_notMem (show v ∉ Ioi (1 - 2 * ε) from not_lt.mpr e3.le)]
      simp
    exact tendsto_const_nhds.congr' (hev.mono fun ε hε => by simp only [hε, mul_zero])
  have := tendsto_lintegral_filter_of_dominated_convergence (μ := volume.restrict (Ioo 0 1))
    (l := 𝓝[>] (0 : ℝ)) (f := fun _ => 0) (fun v => ‖g v * q v‖ₑ * 3)
    (Eventually.of_forall fun ε => hgqm.enorm.mul (measurable_weightAc hg ε))
    (Eventually.of_forall fun ε => ae_of_all _ fun v =>
      mul_le_mul_right (weightAc_le_three g ε v) _)
    (by rw [lintegral_mul_const _ hgqm.enorm]; exact ENNReal.mul_ne_top hC (by norm_num)) hlim
  simpa using this

/-- Theorem 2.1 core, for a measurable density. -/
theorem tendsto_lintegral_zeta_of_measurable (hg : Continuous g)
    (hg0 : ∀ v ∉ Ioo (0 : ℝ) 1, g v = 0) (hq : LocallyIntegrableOn q (Ioo 0 1))
    (hqm : Measurable q) (hgq : IntegrableOn (fun v => g v * q v) (Ioo 0 1)) :
    Tendsto (fun t => ∫⁻ u in Ioo 0 1, ‖zeta g q t u + g u * q u‖ₑ) (𝓝[>] 0) (𝓝 0) := by
  set C := ∫⁻ v in Ioo 0 1, ‖g v * q v‖ₑ with hCdef
  have hClt : C < ∞ := hgq.2
  have hC := hClt.ne
  have hgqm : Measurable fun v => g v * q v := hg.measurable.mul hqm
  have hgc : HasCompactSupport g := HasCompactSupport.intro isCompact_Icc fun x hx =>
    hg0 x fun h => hx (Ioo_subset_Icc_self h)
  obtain ⟨Mg, hMg⟩ := hg.bounded_above_of_compact_support hgc
  set M := |Mg| + 1 with hMdef
  have hMpos : 0 < M := by positivity
  have hM : ∀ v, |g v| ≤ M := fun v => by
    have := hMg v
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self Mg]
  have hgu := Metric.uniformContinuous_iff.mp (hgc.uniformContinuous_of_continuous hg)
  -- the `ε`-dependent part of the bound
  have hE : Tendsto (fun ε => 2 * (∫⁻ v in Ioo 0 1, ‖g v * q v‖ₑ * weightAc g ε v) +
      ENNReal.ofReal (3 * √ε) * C) (𝓝[>] 0) (𝓝 0) := by
    have hs : Tendsto (fun ε : ℝ => ENNReal.ofReal (3 * √ε)) (𝓝[>] 0) (𝓝 0) := by
      have := ((by fun_prop : Continuous fun ε : ℝ => 3 * √ε).tendsto' 0 0 (by simp)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using ENNReal.tendsto_ofReal this
    have := (ENNReal.Tendsto.const_mul (tendsto_lintegral_weightAc hg hgqm hC)
      (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ∞))).add (ENNReal.Tendsto.mul_const hs (Or.inr hC))
    simpa using this
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨ε, hεE, hε⟩ := ((hE.eventually (gt_mem_nhds hδ2)).and self_mem_nhdsWithin).exists
  have hε : 0 < ε := hε
  -- the `η`-dependent part
  have hη0 : Tendsto (fun η : ℝ => ENNReal.ofReal η) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi 0)) :
      Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0))
  have hF : Tendsto (fun η : ℝ => ENNReal.ofReal η +
      (ENNReal.ofReal η + ENNReal.ofReal (M / √ε) * ENNReal.ofReal η)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hη0.add (hη0.add (ENNReal.Tendsto.const_mul hη0 (Or.inr ENNReal.ofReal_ne_top)))
  obtain ⟨η, hηF, hη⟩ := ((hF.eventually (gt_mem_nhds hδ2)).and self_mem_nhdsWithin).exists
  have hη : 0 < η := hη
  -- the approximant
  have hfi : Integrable ((Ioo (0 : ℝ) 1).indicator fun v => g v * q v) :=
    hgq.integrable_indicator measurableSet_Ioo
  obtain ⟨fe, hfc, hfa, hfcont, -⟩ :=
    hfi.exists_hasCompactSupport_lintegral_sub_le (ENNReal.ofReal_pos.mpr hη).ne'
  have hfa' : ∫⁻ v in Ioo 0 1, ‖g v * q v - fe v‖ₑ ≤ ENNReal.ofReal η := by
    calc ∫⁻ v in Ioo 0 1, ‖g v * q v - fe v‖ₑ
        = ∫⁻ v in Ioo 0 1, ‖(Ioo (0 : ℝ) 1).indicator (fun v => g v * q v) v - fe v‖ₑ :=
          setLIntegral_congr_fun measurableSet_Ioo fun v hv => by rw [indicator_of_mem hv]
      _ ≤ ∫⁻ v, ‖(Ioo (0 : ℝ) 1).indicator (fun v => g v * q v) v - fe v‖ₑ :=
          setLIntegral_le_lintegral _ _
      _ ≤ _ := hfa
  obtain ⟨δf, hδf, hfu⟩ :=
    Metric.uniformContinuous_iff.mp (hfc.uniformContinuous_of_continuous hfcont) η hη
  obtain ⟨δg, hδg, hgu'⟩ := hgu ε hε
  set c := min δf (min δg ε) / M with hcdef
  have hc : 0 < c := div_pos (lt_min hδf (lt_min hδg hε)) hMpos
  filter_upwards [Ioo_mem_nhdsGT hc] with t ht
  have htM : t * M < min δf (min δg ε) := by
    have := ht.2
    rw [hcdef, lt_div_iff₀ hMpos] at this
    exact this
  have h1 : t * M < δf := htM.trans_le (min_le_left _ _)
  have h2 : t * M < δg := htM.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : t * M < ε := htM.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hsmall : SmallT g t ε M :=
    { pos := ht.1
      bound := hM
      small := fun v => (mul_le_mul_of_nonneg_left (hM v) ht.1.le).trans_lt h3
      close := fun u v huv => by
        have := hgu' (a := v) (b := u) (by rw [Real.dist_eq]; exact huv.trans_lt h2)
        rw [Real.dist_eq] at this
        exact this.le }
  have hfη : ∀ u v, |v - u| ≤ t * M → |fe v - fe u| ≤ η := fun u v huv => by
    have := hfu (a := v) (b := u) (by rw [Real.dist_eq]; exact huv.trans_lt h1)
    rw [Real.dist_eq] at this
    exact this.le
  calc ∫⁻ u in Ioo 0 1, ‖zeta g q t u + g u * q u‖ₑ
      ≤ _ := hsmall.lintegral_zeta_add_le hg hg0 hq hqm hε hfcont.measurable hfη hfa'
    _ ≤ δ / 2 + δ / 2 := add_le_add hεE.le hηF.le
    _ = δ := ENNReal.add_halves δ

/-- **Core of Theorem 2.1.** For `g` continuous and vanishing off `(0, 1)`, and `q` locally
integrable on `(0, 1)` with `g q ∈ L¹(0, 1)`, `‖ζ_t + g q‖_{L¹(0,1)} → 0` as `t ↓ 0`. -/
theorem tendsto_lintegral_zeta (hg : Continuous g) (hg0 : ∀ v ∉ Ioo (0 : ℝ) 1, g v = 0)
    (hq : LocallyIntegrableOn q (Ioo 0 1)) (hgq : IntegrableOn (fun v => g v * q v) (Ioo 0 1)) :
    Tendsto (fun t => ∫⁻ u in Ioo 0 1, ‖zeta g q t u + g u * q u‖ₑ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨q', hq'm, hqe⟩ : ∃ q' : ℝ → ℝ, Measurable q' ∧ q =ᵐ[volume.restrict (Ioo 0 1)] q' :=
    ⟨hq.aestronglyMeasurable.mk q, hq.aestronglyMeasurable.stronglyMeasurable_mk.measurable,
      hq.aestronglyMeasurable.ae_eq_mk⟩
  have hq' : LocallyIntegrableOn q' (Ioo 0 1) := hq.congr hqe
  have hgq' : IntegrableOn (fun v => g v * q' v) (Ioo 0 1) :=
    hgq.congr (hqe.mono fun v hv => by simp only [hv])
  have hz : ∀ t u, zeta g q t u = zeta g q' t u := fun t u => by
    unfold zeta
    congr 2
    exact integral_congr_ae (hqe.mono fun v hv => by simp only [hv])
  refine (tendsto_lintegral_zeta_of_measurable hg hg0 hq' hq'm hgq').congr fun t => ?_
  refine lintegral_congr_ae (hqe.mono fun u hu => ?_)
  simp only [hz, hu]

end QuantileProcess.QuantileL1
