/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.QuantileL1.Necessity

/-!
# Further claims from the introduction

* `toReal_sqrt_lintegral_quantile_sub_eq_norm`, `tendstoInDistribution_sqrt_lintegral_quantile_sub`:
  under (1) alone, `√n ∫_0^1 |Q_n - Q| = ‖√n (F_n - F)‖₁` converges in distribution, to
  `‖B ∘ F‖₁` (p. 2, "the latter convergence follows from the identity").
* `not_tendstoInDistribution_of_not_continuousOn`: if `Q ∈ L¹(0, 1)` is not continuous on
  `(0, 1)`, then `√n (Q_n - Q)` does not converge in distribution in `L¹(0, 1)` (from Theorem 3.2).
* The Bernoulli example (p. 2), for `bernoulliLaw p`, `0 < p < 1`:
  - `bernoulli_lintegral_lt_top`: it satisfies (1);
  - `bernoulli_not_locallyAbsCont`: `Q` is not locally absolutely continuous;
  - `bernoulli_not_tendstoInDistribution`: `√n (Q_n - Q)` does not converge in distribution in
    `L¹(0, 1)`.
-/

namespace QuantileProcess.QuantileL1

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

/-! ### `√n ∫ |Q_n - Q|` under (1) -/

/-- `√n ∫_0^1 |Q_n - Q| = ‖√n (F_n - F)‖_{L¹(ℝ)}` (for every `n`, as real numbers). -/
theorem toReal_sqrt_lintegral_quantile_sub_eq_norm {F : ℝ → ℝ} (hF : IsCDF F)
    (hPQ : ∫⁻ x, ENNReal.ofReal √(F x * (1 - F x)) < ∞) (x : ℕ → ℝ) (n : ℕ) :
    (ENNReal.ofReal √(n : ℝ) * ∫⁻ u in Ioo 0 1, ‖empQuantile x n u - quantileFn F u‖ₑ).toReal =
      ‖empProcL1 hF hPQ x n‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [empProcL1]
  rw [lintegral_empQuantile_sub_eq hF x hn, Lp.norm_def,
    eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable _),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [coeFn_empProcL1 hF hPQ x hn] with t ht
  rw [ht, enorm_mul, Real.enorm_of_nonneg (Real.sqrt_nonneg _)]

/-- Under (1), `√n ∫_0^1 |Q_n - Q| → ‖B ∘ F‖₁` in distribution. -/
theorem tendstoInDistribution_sqrt_lintegral_quantile_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hPQ : ∫⁻ x, ENNReal.ofReal √(cdf μ x * (1 - cdf μ x)) < ∞)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : IIDSample μ P X) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {B : ℝ → Ω' → ℝ} (hB : IsBrownianBridge B P') :
    TendstoInDistribution (fun (n : ℕ) ω => (ENNReal.ofReal √(n : ℝ) *
      ∫⁻ u in Ioo 0 1, ‖empQuantile (fun i => X i ω) n u - quantile μ u‖ₑ).toReal) atTop
      (fun ω' => ‖bridgeL1 B (cdf μ) ω'‖) (fun _ => P) P' := by
  have h := (tendstoInDistribution_empProcL1_bridge_of_lintegral hX hB hPQ).continuous_comp continuous_norm
  have e : (fun (n : ℕ) (ω : Ω) => (ENNReal.ofReal √(n : ℝ) *
      ∫⁻ u in Ioo 0 1, ‖empQuantile (fun i => X i ω) n u - quantile μ u‖ₑ).toReal) =
      fun n => norm ∘ fun ω => empProcL1 (isCDF_cdf μ) hPQ (fun i => X i ω) n := by
    funext n ω
    exact toReal_sqrt_lintegral_quantile_sub_eq_norm (isCDF_cdf μ) hPQ _ n
  rw [e]
  exact h

/-! ### Failure of convergence when `Q` jumps -/

/-- If `Q ∈ L¹(0, 1)` is not continuous on `(0, 1)`, the quantile process does not converge in
distribution in `L¹(0, 1)` (Theorem 3.2). -/
theorem not_tendstoInDistribution_of_not_continuousOn
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hQ : IntegrableOn (quantile μ) (Ioo 0 1))
    (hdisc : ¬ ContinuousOn (quantile μ) (Ioo 0 1))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : IIDSample μ P X) {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''}
    [IsProbabilityMeasure P''] (Z : Ω'' → L1Unit) :
    ¬ TendstoInDistribution (fun n ω => quantProcN (quantile μ) (fun i => X i ω) n) atTop Z
      (fun _ => P) P'' := fun h =>
  hdisc (propertyQ_of_tendstoInDistribution_of_brownianExists hQ hX h).1.continuousOn

/-! ### The Bernoulli example -/

/-- The Bernoulli law with success probability `p`. -/
noncomputable def bernoulliLaw (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • Measure.dirac 1

theorem isProbabilityMeasure_bernoulliLaw {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (bernoulliLaw p) := by
  constructor
  simp only [bernoulliLaw, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_add (by linarith [hp.2]) hp.1]
  simp

theorem cdf_bernoulliLaw {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    cdf (bernoulliLaw p) x = (if 0 ≤ x then 1 - p else 0) + (if 1 ≤ x then p else 0) := by
  have := isProbabilityMeasure_bernoulliLaw hp
  rw [cdf_eq_real, measureReal_def]
  simp only [bernoulliLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ measurableSet_Iic, indicator, mem_Iic, Pi.one_apply]
  split_ifs with h0 h1 h1 <;>
    simp [ENNReal.toReal_add, ENNReal.toReal_ofReal, hp.1, sub_nonneg.mpr hp.2]

section Bernoulli

variable {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)

include hp in
theorem cdf_bernoulliLaw_of_lt_zero {x : ℝ} (hx : x < 0) : cdf (bernoulliLaw p) x = 0 := by
  rw [cdf_bernoulliLaw (Ioo_subset_Icc_self hp), ite_eq_right (not_le.mpr hx),
    ite_eq_right (not_le.mpr (by linarith))]
  simp

include hp in
theorem cdf_bernoulliLaw_of_lt_one {x : ℝ} (hx : x < 1) : cdf (bernoulliLaw p) x ≤ 1 - p := by
  rw [cdf_bernoulliLaw (Ioo_subset_Icc_self hp), ite_eq_right (not_le.mpr hx), add_zero]
  split_ifs <;> linarith [hp.2]

include hp in
theorem cdf_bernoulliLaw_zero : cdf (bernoulliLaw p) 0 = 1 - p := by
  rw [cdf_bernoulliLaw (Ioo_subset_Icc_self hp), ite_eq_left le_rfl, ite_eq_right (by norm_num), add_zero]

include hp in
theorem cdf_bernoulliLaw_one : cdf (bernoulliLaw p) 1 = 1 := by
  rw [cdf_bernoulliLaw (Ioo_subset_Icc_self hp), ite_eq_left zero_le_one, ite_eq_left le_rfl]
  ring

include hp in
/-- The Bernoulli law satisfies (1). -/
theorem bernoulli_lintegral_lt_top :
    ∫⁻ x, ENNReal.ofReal √(cdf (bernoulliLaw p) x * (1 - cdf (bernoulliLaw p) x)) < ∞ := by
  have := isProbabilityMeasure_bernoulliLaw (Ioo_subset_Icc_self hp)
  have hF := isCDF_cdf (bernoulliLaw p)
  calc ∫⁻ x, ENNReal.ofReal √(cdf (bernoulliLaw p) x * (1 - cdf (bernoulliLaw p) x))
      ≤ ∫⁻ x, (Ico (0 : ℝ) 1).indicator 1 x := lintegral_mono fun x => by
        by_cases hx : x ∈ Ico (0 : ℝ) 1
        · rw [indicator_of_mem hx, Pi.one_apply, ← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_one.mpr ?_)
          nlinarith [hF.nonneg x, hF.le_one x]
        · rw [indicator_of_notMem hx]
          rcases lt_or_ge x 0 with h | h
          · simp [cdf_bernoulliLaw_of_lt_zero hp h]
          · have h1 : 1 ≤ x := by
              by_contra h'; exact hx ⟨h, not_le.mp h'⟩
            have : cdf (bernoulliLaw p) x = 1 :=
              le_antisymm (hF.le_one x) (cdf_bernoulliLaw_one hp ▸ hF.mono h1)
            simp [this]
    _ = 1 := by
        rw [lintegral_indicator_one measurableSet_Ico, Real.volume_Ico]; simp
    _ < ∞ := ENNReal.one_lt_top

include hp in
/-- The Bernoulli quantile function jumps at `1 - p`: it is `≤ 0` there and `≥ 1` to the right. -/
theorem bernoulli_quantile_jump :
    quantile (bernoulliLaw p) (1 - p) ≤ 0 ∧
      ∀ u ∈ Ioo (1 - p) 1, 1 ≤ quantile (bernoulliLaw p) u := by
  have := isProbabilityMeasure_bernoulliLaw (Ioo_subset_Icc_self hp)
  have hF := isCDF_cdf (bernoulliLaw p)
  refine ⟨(hF.le_apply_iff_quantileFn_le ⟨by linarith [hp.2], by linarith [hp.1]⟩).mp
    (cdf_bernoulliLaw_zero hp).ge, fun u hu => ?_⟩
  have hu01 : u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1, hp.2], hu.2⟩
  by_contra hlt
  have h1 : u ≤ cdf (bernoulliLaw p) (quantile (bernoulliLaw p) u) :=
    (hF.le_apply_iff_quantileFn_le hu01).mpr le_rfl
  have h2 := cdf_bernoulliLaw_of_lt_one hp (not_le.mp hlt)
  linarith [hu.1]

include hp in
/-- The Bernoulli quantile function takes values in `[0, 1]` on `(0, 1)`. -/
theorem bernoulli_quantile_mem {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    quantile (bernoulliLaw p) u ∈ Icc (0 : ℝ) 1 := by
  have := isProbabilityMeasure_bernoulliLaw (Ioo_subset_Icc_self hp)
  have hF := isCDF_cdf (bernoulliLaw p)
  refine ⟨?_, (hF.le_apply_iff_quantileFn_le hu).mp ((cdf_bernoulliLaw_one hp).symm ▸ hu.2.le)⟩
  by_contra hlt
  have h1 : u ≤ cdf (bernoulliLaw p) (quantile (bernoulliLaw p) u) :=
    (hF.le_apply_iff_quantileFn_le hu).mpr le_rfl
  rw [cdf_bernoulliLaw_of_lt_zero hp (not_le.mp hlt)] at h1
  linarith [hu.1]

include hp in
theorem bernoulli_not_continuousOn : ¬ ContinuousOn (quantile (bernoulliLaw p)) (Ioo 0 1) := by
  intro hc
  obtain ⟨h0, h1⟩ := bernoulli_quantile_jump hp
  have hmem : 1 - p ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have hca := (hc.continuousAt (isOpen_Ioo.mem_nhds hmem)).tendsto
  have hev : ∀ᶠ u in 𝓝[>] (1 - p), quantile (bernoulliLaw p) u < 1 / 2 :=
    (hca.eventually (gt_mem_nhds (by linarith))).filter_mono nhdsWithin_le_nhds
  obtain ⟨u, hu1, hu2⟩ := (hev.and (Ioo_mem_nhdsGT (by linarith [hp.1] : 1 - p < 1))).exists
  linarith [h1 u hu2]

include hp in
/-- The Bernoulli quantile function is not locally absolutely continuous. -/
theorem bernoulli_not_locallyAbsCont : ¬ LocallyAbsCont (quantile (bernoulliLaw p)) :=
  fun h => bernoulli_not_continuousOn hp h.continuousOn

include hp in
theorem bernoulli_integrableOn_quantile : IntegrableOn (quantile (bernoulliLaw p)) (Ioo 0 1) := by
  have := isProbabilityMeasure_bernoulliLaw (Ioo_subset_Icc_self hp)
  have hF := isCDF_cdf (bernoulliLaw p)
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  refine Integrable.of_bound hF.measurable_quantileFn.aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have := bernoulli_quantile_mem hp hu
  rw [Real.norm_eq_abs, abs_of_nonneg this.1]
  exact this.2

include hp in
/-- **The Bernoulli example** (p. 2): the Bernoulli law satisfies (1), but its quantile process
does not converge in distribution in `L¹(0, 1)` (Theorem 3.2). -/
theorem bernoulli_not_tendstoInDistribution
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : IIDSample (bernoulliLaw p) P X) {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''}
    [IsProbabilityMeasure P''] (Z : Ω'' → L1Unit) :
    ¬ TendstoInDistribution (fun n ω => quantProcN (quantile (bernoulliLaw p)) (fun i => X i ω) n)
      atTop Z (fun _ => P) P'' := by
  have := isProbabilityMeasure_bernoulliLaw (Ioo_subset_Icc_self hp)
  exact not_tendstoInDistribution_of_not_continuousOn
    (bernoulli_integrableOn_quantile hp) (bernoulli_not_continuousOn hp) hX Z

end Bernoulli

end QuantileProcess.QuantileL1
