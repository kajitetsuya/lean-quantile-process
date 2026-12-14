/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.EfficiencyWAL
import QuantileProcess.IntegratedQuantile.EfficiencyGini

/-!
# Regularity and efficiency: uniform norm, level, Gini, shortfall

Efficiency of `GL_n` in the uniform norm, of its continuous linear functionals, at a level, of
the Gini coefficient and of the upper expected shortfall, through
`asympLin_regular_efficient` and `level_isEfficient_div_reg`. Efficiency is
`IsEfficient` (regular, with the Gaussian limit of the bound); the Gini and shortfall statements
also give the regular limit law explicitly.

* `efficiency_uniform_reg`: efficiency of `GL_n` in `C([0, 1])`, through the central limit
  theorem for the integrated quantile process.
* `efficiency_functional_uniform_reg`: continuous linear functionals in `C([0, 1])`.
* `efficiency_level_reg`, `gini_regular_efficient`, `esUpper_regular_efficient`.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core QuantileProcess.External

/-- **Efficiency of `GL_n` in the uniform norm.** -/
theorem efficiency_uniform_reg
    (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP2 : MemLp id 2 P) (hQ : ContinuousOn (quantileFn (cdf P)) (Ioo 0 1)) :
    IsEfficient P genLorenzC (fun n x => empIntQuantileC (finSeq x) n) ∧
    ∃ ψ : ℝ → C(unitInterval, ℝ), Measurable ψ ∧ MemLp ψ 2 P ∧ ∫ x, ψ x ∂P = 0 ∧
      (∀ x (u : unitInterval), InSupport (cdf P) x → (u : ℝ) ∈ Ioo 0 1 →
        ψ x u = min x (quantileFn (cdf P) u) - ∫ y, min y (quantileFn (cdf P) u) ∂P) ∧
      (∃ V : Measure C(unitInterval, ℝ), ∃ _ : IsProbabilityMeasure V,
        IsRegular P genLorenzC (fun n x => empIntQuantileC (finSeq x) n) V ∧
        ∀ b : StrongDual ℝ C(unitInterval, ℝ),
          V.map b = gaussianReal 0 (∫ x, b (ψ x) ^ 2 ∂P).toNNReal) ∧
      ∀ ε > 0, Tendsto (fun n : ℕ => sampleLaw P n {x | ε ≤
        ‖√(n : ℝ) • (empIntQuantileC (finSeq x) n - genLorenzC P) - (√(n : ℝ))⁻¹ • ∑ i, ψ (x i)‖})
        atTop (𝓝 0) := by
  have hP1 : Integrable id P := hP2.integrable one_le_two
  have hF : IsIntegrableCDF (cdf P) := isIntegrableCDF_cdf hP1
  obtain ⟨hψc, hψ2, hψ0, hψform, hψtilt⟩ := efficiency_uniform_psi hP1 hP2 hF hQ
  set ψ : ℝ → C(unitInterval, ℝ) := fun y =>
    invDeriv (cdf P) (-(hC y - meanC P)) with hψdef
  obtain ⟨hX₀, hX2, hm⟩ := canon_moments hP2
  obtain ⟨hi, V, hV, hii⟩ := linear_repr (iidSample_canonP P) hX₀ hX2 hQ (meanC P)
    fun x => (meanC_apply hP1 x).trans (hm x)
  have hi' : ∀ ε > 0, Tendsto (fun n : ℕ => sampleLaw P n {x | ε ≤
      ‖√(n : ℝ) • (empIntQuantileC (finSeq x) n - genLorenzC P) - (√(n : ℝ))⁻¹ • ∑ i, ψ (x i)‖})
      atTop (𝓝 0) := fun ε hε => by
    rw [genLorenzC_eq hF]
    exact (hi ε hε).congr fun n => (sampleLaw_remainder_eq hψc _ ε n).symm
  have hiii : ∀ h, BddScore P h → Tendsto (fun t : ℝ => t⁻¹ •
      (genLorenzC (tilt P h t) - genLorenzC P)) (𝓝[≠] 0) (𝓝 (∫ x, h x • ψ x ∂P)) := fun h hh => by
    rw [← hψtilt h hh]
    exact tendsto_genLorenzC_tilt hP1 hF hQ hh
  have hAL := asympLin_regular_efficient P genLorenzC ψ hψc.measurable hψ2 hψ0
    (fun n x => empIntQuantileC (finSeq x) n)
    (fun n => ((continuous_empIntQuantileC n).comp (Core.continuous_finSeq n)).measurable) hi' V
    (tendstoInDistribution_scaledSum hψc V hii) hiii
  exact ⟨hAL.2.2.2.2.1, ψ, hψc.measurable, hψ2, hψ0, hψform,
    ⟨V, hV, hAL.2.2.2.1, hAL.2.1⟩, hi'⟩

/-- **Efficiency of continuous linear functionals of `GL_n`** in the uniform norm. -/
theorem efficiency_functional_uniform_reg
 (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP2 : MemLp id 2 P) (hQ : ContinuousOn (quantileFn (cdf P)) (Ioo 0 1))
    (b : StrongDual ℝ C(unitInterval, ℝ)) :
    IsEfficient P (fun R => b (genLorenzC R)) (fun n x => b (empIntQuantileC (finSeq x) n)) :=
  (efficiency_uniform_reg P hP2 hQ).1.comp_dual b

/-- **Efficiency of `GL_n(α)` and `GL_n(α)/α`.** -/
theorem efficiency_level_reg
    (P : Measure ℝ) [IsProbabilityMeasure P] (h2 : LeftSecondMoment P) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hQα : ContinuousAt (quantileFn (cdf P)) α) :
    IsEfficient P (fun R => intQuantileFn (cdf R) α)
      (fun n x => intQuantileFn (empCdf (finSeq x) n) α) ∧
    IsEfficient P (fun R => intQuantileFn (cdf R) α / α)
      (fun n x => intQuantileFn (empCdf (finSeq x) n) α / α) ∧
    ∀ ε > 0, Tendsto (fun n : ℕ => sampleLaw P n {x | ε ≤
      |√(n : ℝ) * (intQuantileFn (empCdf (finSeq x) n) α - intQuantileFn (cdf P) α) -
        (√(n : ℝ))⁻¹ * ∑ i, (min (x i) (quantileFn (cdf P) α) -
          ∫ y, min y (quantileFn (cdf P) α) ∂P)|}) atTop (𝓝 0) := by
  have hneg : Integrable (fun y : ℝ => max (-y) 0) P := h2.integrable one_le_two
  have hY : Integrable (fun y : ℝ => min y (quantileFn (cdf P) α)) P :=
    (integral_min_eq (μ := P) hneg _).1
  have hψm : Measurable fun y : ℝ => min y (quantileFn (cdf P) α) -
      ∫ y, min y (quantileFn (cdf P) α) ∂P :=
    (measurable_id.min measurable_const).sub measurable_const
  have hψ2 : MemLp (fun y : ℝ => min y (quantileFn (cdf P) α) -
      ∫ y, min y (quantileFn (cdf P) α) ∂P) 2 P := by
    have hm : MemLp (fun y : ℝ => min y (quantileFn (cdf P) α)) 2 P :=
      (h2.add (memLp_const |quantileFn (cdf P) α|)).of_le
        (measurable_id.min measurable_const).aestronglyMeasurable
        (ae_of_all _ fun y => by
          simp only [Real.norm_eq_abs, Pi.add_apply]
          exact (abs_min_le_neg_add_abs y _).trans (le_abs_self _))
    exact hm.sub (memLp_const _)
  have hψ0 : ∫ y, (min y (quantileFn (cdf P) α) -
      ∫ y, min y (quantileFn (cdf P) α) ∂P) ∂P = 0 := by
    rw [integral_sub hY (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have hTm : ∀ n, Measurable fun x : Fin n → ℝ => intQuantileFn (empCdf (finSeq x) n) α :=
    fun n => level_measurable_estimator n (Ioo_subset_Icc_self hα)
  have hi := level_remainder_tendsto P h2 hα hQα
  have hiii := fun h (hh : BddScore P h) => level_tilt_tendsto hneg hα hQα hh
  have key := fun (c : ℝ) (hc : c ≠ 0) => (level_isEfficient_div_reg P
    (fun R => intQuantileFn (cdf R) α)
    (fun n x => intQuantileFn (empCdf (finSeq x) n) α) hTm
    (fun y => min y (quantileFn (cdf P) α) - ∫ y, min y (quantileFn (cdf P) α) ∂P) hψm hψ2
    hψ0 hi hiii hc).2
  refine ⟨?_, key α hα.1.ne', hi⟩
  have k1 := key 1 one_ne_zero
  simp only [div_one] at k1
  exact k1

variable {P : Measure ℝ} [IsProbabilityMeasure P]

/-- **The Gini coefficient**: regularity and efficiency under a finite variance:
`1 - 2 S_n / X̄_n` is regular with limit `N(0, P φ_G²)` and efficient. -/
theorem gini_regular_efficient (hμ : 0 < ∫ x, x ∂P) (hP2 : MemLp id 2 P) :
    IsRegular P giniCoef giniEst (gaussianReal 0 (∫ x, giniGrad P x ^ 2 ∂P).toNNReal) ∧
    IsEfficient P giniCoef giniEst := by
  have hP1 : Integrable id P := hP2.integrable one_le_two
  obtain ⟨-, hψ0, hderiv⟩ := gini_deriv hP1 hμ
  have hKm := gini_measurable_intSurvivalFn (P := P)
  have hK2 : MemLp (fun x => intSurvivalFn (cdf P) x) 2 P :=
    hP2.of_le hKm.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (isCDF_cdf P).abs_intSurvivalFn_le_abs x)
  obtain ⟨μ, hμe⟩ : ∃ μ, μ = ∫ x, x ∂P := ⟨_, rfl⟩
  obtain ⟨EK, hEK⟩ : ∃ EK, EK = ∫ y, intSurvivalFn (cdf P) y ∂P := ⟨_, rfl⟩
  rw [← hμe] at hμ
  have hgg : giniGrad P = fun x => -(2 / μ) * (intSurvivalFn (cdf P) x - EK) +
      2 * areaS P / μ ^ 2 * (x - μ) := by
    funext x
    simp only [giniGrad, ← hμe, ← hEK]
  have hψm : Measurable (giniGrad P) := by
    rw [hgg]
    exact (measurable_const.mul (hKm.sub measurable_const)).add
      (measurable_const.mul (measurable_id.sub measurable_const))
  have hψ2 : MemLp (giniGrad P) 2 P := by
    rw [hgg]
    exact ((hK2.sub (memLp_const EK)).const_mul _).add ((hP2.sub (memLp_const μ)).const_mul _)
  have hTm : ∀ n, Measurable (giniEst n) := by
    intro n
    have hA := gini_measurable_areaEst hP1 n
    have hmean : Measurable fun x : Fin n → ℝ => (n : ℝ)⁻¹ * ∑ i, x i :=
      measurable_const.mul (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
    exact Measurable.ite (measurableSet_lt measurable_const hmean)
      (measurable_const.sub ((measurable_const.mul hA).div hmean)) measurable_const
  have hiii : ∀ h, BddScore P h → Tendsto (fun t : ℝ => t⁻¹ •
      (giniCoef (tilt P h t) - giniCoef P)) (𝓝[≠] 0) (𝓝 (∫ x, h x * giniGrad P x ∂P)) := by
    intro h hh
    exact tendsto_tilt_of_kappa P giniCoef (giniGrad P) hderiv hh
  have hi := gini_hi hP2 hμe hEK hμ
  have k := level_isEfficient_div_reg P giniCoef giniEst hTm (giniGrad P) hψm hψ2 hψ0
    hi hiii one_ne_zero
  simp only [div_one, inv_one, one_mul] at k
  exact k

/-- **The upper expected shortfall**: regularity and efficiency under a finite right variance:
`(X̄_n - GL_n(α))/(1 - α)` is regular with limit `N(0, P φ⁺²)` and
efficient. -/
theorem esUpper_regular_efficient
    (hP1 : Integrable id P) (h2 : LeftSecondMoment P) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hQα : ContinuousAt (quantileFn (cdf P)) α) (hP2 : MemLp (fun x => max x 0) 2 P) :
    IsRegular P (esUpper α) (esUpperEst α) (gaussianReal 0 (∫ x, ((1 - α)⁻¹ *
      (max (x - quantileFn (cdf P) α) 0 -
        ∫ y, max (y - quantileFn (cdf P) α) 0 ∂P)) ^ 2 ∂P).toNNReal) ∧
    IsEfficient P (esUpper α) (esUpperEst α) := by
  have hneg : Integrable (fun y : ℝ => max (-y) 0) P := h2.integrable one_le_two
  have hc : 1 - α ≠ 0 := by linarith [hα.2]
  set q := quantileFn (cdf P) α with hq
  have hM := esUpper_integrable_max hP1 q
  have hY : Integrable (fun y : ℝ => min y q) P :=
    (integral_min_eq (μ := P) hneg q).1
  have hψm : Measurable fun y : ℝ => max (y - q) 0 - ∫ y, max (y - q) 0 ∂P :=
    ((measurable_id.sub measurable_const).max measurable_const).sub measurable_const
  have hψ2 : MemLp (fun y : ℝ => max (y - q) 0 - ∫ y, max (y - q) 0 ∂P) 2 P := by
    have hsum : MemLp (fun x : ℝ => max x 0 + |q|) 2 P := hP2.add (memLp_const |q|)
    have hm : MemLp (fun y : ℝ => max (y - q) 0) 2 P :=
      hsum.of_le ((measurable_id.sub measurable_const).max measurable_const).aestronglyMeasurable
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _),
            abs_of_nonneg (by positivity : 0 ≤ max x 0 + |q|)]
          rcases le_total (x - q) 0 with hx | hx
          · rw [max_eq_right hx]
            positivity
          · rw [max_eq_left hx]
            linarith [le_max_left x 0, neg_abs_le q])
    exact hm.sub (memLp_const _)
  have hψ0 : ∫ y, (max (y - q) 0 - ∫ y, max (y - q) 0 ∂P) ∂P = 0 := by
    rw [integral_sub hM (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have hEmax : ∫ y, max (y - q) 0 ∂P = ∫ y, y ∂P - ∫ y, min y q ∂P := by
    rw [← integral_sub (f := fun y : ℝ => y) hP1 hY]
    exact integral_congr_ae (ae_of_all _ fun y => max_sub_zero_eq_sub_min y q)
  have hTm : ∀ n, Measurable fun x : Fin n → ℝ =>
      (n : ℝ)⁻¹ * ∑ i, x i - intQuantileFn (empCdf (finSeq x) n) α := fun n =>
    (measurable_const.mul (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)).sub
      (level_measurable_estimator n (Ioo_subset_Icc_self hα))
  have hi : ∀ ε > 0, Tendsto (fun n : ℕ => sampleLaw P n {x | ε ≤
      |√(n : ℝ) * (((n : ℝ)⁻¹ * ∑ i, x i - intQuantileFn (empCdf (finSeq x) n) α) -
        (∫ x, x ∂P - intQuantileFn (cdf P) α)) -
        (√(n : ℝ))⁻¹ * ∑ i, (max (x i - q) 0 - ∫ y, max (y - q) 0 ∂P)|}) atTop (𝓝 0) := by
    intro ε hε
    refine (level_remainder_tendsto P h2 hα hQα ε hε).congr fun n => ?_
    congr 1
    ext x
    simp only [mem_ofPred_eq]
    have e : √(n : ℝ) * (((n : ℝ)⁻¹ * ∑ i, x i - intQuantileFn (empCdf (finSeq x) n) α) -
        (∫ x, x ∂P - intQuantileFn (cdf P) α)) -
        (√(n : ℝ))⁻¹ * ∑ i, (max (x i - q) 0 - ∫ y, max (y - q) 0 ∂P) =
        -(√(n : ℝ) * (intQuantileFn (empCdf (finSeq x) n) α - intQuantileFn (cdf P) α) -
          (√(n : ℝ))⁻¹ * ∑ i, (min (x i) q - ∫ y, min y q ∂P)) := by
      have hψi : ∀ i, max (x i - q) 0 - ∫ y, max (y - q) 0 ∂P =
          (x i - ∫ y, y ∂P) - (min (x i) q - ∫ y, min y q ∂P) := fun i => by
        rw [hEmax, max_sub_zero_eq_sub_min]
        ring
      simp only [hψi]
      rw [Finset.sum_sub_distrib, mul_sub]
      linear_combination esUpper_sqrt_mean_sub x (∫ y, y ∂P)
    rw [e, abs_neg]
  have hiii : ∀ h, BddScore P h → Tendsto (fun t : ℝ => t⁻¹ •
      ((fun R : Measure ℝ => ∫ x, x ∂R - intQuantileFn (cdf R) α) (tilt P h t) -
        (fun R : Measure ℝ => ∫ x, x ∂R - intQuantileFn (cdf R) α) P)) (𝓝[≠] 0)
      (𝓝 (∫ x, h x * (max (x - q) 0 - ∫ y, max (y - q) 0 ∂P) ∂P)) := by
    intro h hh
    exact tendsto_tilt_of_kappa P
      (fun R : Measure ℝ => ∫ x, x ∂R - intQuantileFn (cdf R) α)
      (fun x => max (x - q) 0 - ∫ y, max (y - q) 0 ∂P)
      (fun g hg => esUpper_kappa_deriv hP1 h2 hα hQα hg) hh
  exact level_isEfficient_div_reg P
    (fun R : Measure ℝ => ∫ x, x ∂R - intQuantileFn (cdf R) α)
    (fun n x => (n : ℝ)⁻¹ * ∑ i, x i - intQuantileFn (empCdf (finSeq x) n) α) hTm
    (fun y => max (y - q) 0 - ∫ y, max (y - q) 0 ∂P) hψm hψ2 hψ0 hi hiii hc

end QuantileProcess.IntegratedQuantile
