/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.LorenzEfficiency

/-!
# Efficiency of the empirical Gini coefficient, stated with `empGini` and `gini`

`gini_regular_efficient` is stated for the estimator `giniEst` (`1 - 2 S_n/X̄_n` when `X̄_n > 0`,
and `0` otherwise) and the parameter `giniCoef R = 1 - 2 S(R)/μ(R)`, with the gradient
`giniGrad`. This file identifies them with the Gini coefficient `g = 1 - 2 ∫_0^1 L` (`gini`), the
empirical Gini coefficient `ĝ_n = 1 - 2 ∫_0^1 L̂_n` (`empGini`), and the Gini influence function
`γ` (`giniInfl`):

* `empGini_finSeq_eq`: `ĝ_n = empGini (finSeq x) n` is `1 - 2 S_n/X̄_n` when `X̄_n ≠ 0` and `0`
  otherwise, for every sample;
* `giniEst_eq_empGini`: `giniEst n x = empGini (finSeq x) n` when every `x i ≥ 0`;
* `giniCoef_eq_gini`: `giniCoef R = gini R` for every probability measure `R` with a finite mean;
* `giniGrad_eq_giniInfl`: `giniGrad P = γ` (`giniInfl P`);
* `isRegular_congr`, `isEfficient_congr`: regularity and efficiency only depend on the parameter
  at `P` and at the tilts `P_{n,h}`, and on the estimator almost everywhere under `P_{n,h}ⁿ`;
* `empGini_regular_efficient`: on the model `X ≥ 0`, with `0 < μ` and `E X² < ∞`, the empirical
  Gini coefficient `ĝ_n` is regular for `g` with limit `N(0, E γ(X)²)` and efficient. The bounded
  tilts of a law with `X ≥ 0` almost surely are absolutely continuous with respect to it, so
  their samples are almost surely nonnegative, and there `ĝ_n = giniEst`.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core

/-! ### The estimator and the parameter -/

/-- `ĝ_n = 1 - 2 S_n/X̄_n` when `X̄_n ≠ 0`, and `ĝ_n = 0` when `X̄_n = 0`, for every sample. -/
theorem empGini_finSeq_eq (n : ℕ) (x : Fin n → ℝ) :
    empGini (finSeq x) n = if (n : ℝ)⁻¹ * ∑ i, x i = 0 then 0 else
      1 - 2 * areaEst n x / ((n : ℝ)⁻¹ * ∑ i, x i) := by
  rw [← sampleMean_finSeq, empGini]
  split_ifs with h
  · have e : ∫ u in (0 : ℝ)..1, empLorenz (finSeq x) n u = ∫ u in (0 : ℝ)..1, u :=
      intervalIntegral.integral_congr fun u _ => by simp [empLorenz, h]
    rw [e, integral_id]
    norm_num
  · have e : ∫ u in (0 : ℝ)..1, empLorenz (finSeq x) n u =
        ∫ u in (0 : ℝ)..1, intQuantileFn (empCdf (finSeq x) n) u / sampleMean (finSeq x) n :=
      intervalIntegral.integral_congr fun u _ => by simp [empLorenz, h]
    rw [e, intervalIntegral.integral_div, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, areaEst, mul_div_assoc]

/-- `giniEst n x = empGini (finSeq x) n` for a nonnegative sample. -/
theorem giniEst_eq_empGini {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    giniEst n x = empGini (finSeq x) n := by
  rw [empGini_finSeq_eq, giniEst]
  have h0 : 0 ≤ (n : ℝ)⁻¹ * ∑ i, x i :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun i _ => hx i)
  rcases h0.eq_or_lt with h | h
  · rw [← h]
    simp
  · simp only [h, h.ne', ↓reduceIte]

/-- `empGini (finSeq x) n` is measurable in the sample. -/
theorem measurable_empGini_finSeq (n : ℕ) : Measurable fun x : Fin n → ℝ => empGini (finSeq x) n := by
  have hA := gini_measurable_areaEst (P := Measure.dirac (1 : ℝ)) (integrable_dirac (by simp)) n
  have hmean : Measurable fun x : Fin n → ℝ => (n : ℝ)⁻¹ * ∑ i, x i :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
  simp_rw [empGini_finSeq_eq]
  exact Measurable.ite (measurableSet_eq_fun hmean measurable_const) measurable_const
    (measurable_const.sub ((measurable_const.mul hA).div hmean))

/-- `giniCoef R = gini R` for a probability measure `R` with a finite mean. -/
theorem giniCoef_eq_gini {R : Measure ℝ} [IsProbabilityMeasure R] (hR : Integrable id R) :
    giniCoef R = gini R := by
  rw [giniCoef, gini, giniFn, areaS]
  have e : ∫ u in (0 : ℝ)..1, lorenzFn (cdf R) u =
      ∫ u in (0 : ℝ)..1, intQuantileFn (cdf R) u / intQuantileFn (cdf R) 1 := rfl
  rw [e, intervalIntegral.integral_div, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, intQuantileFn_cdf_one hR, mul_div_assoc]

/-- `giniGrad P = γ`, the Gini influence function, for a law with a finite mean. -/
theorem giniGrad_eq_giniInfl {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP1 : Integrable id P) : giniGrad P = giniInfl P := by
  funext x
  rw [giniGrad, giniInfl, ← giniCoef_eq_gini hP1, giniCoef]
  by_cases hμ : ∫ y, y ∂P = 0
  · simp [hμ]
  · field_simp
    ring

/-! ### Regularity and efficiency only depend on the tilts -/

section Congr

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  {P : Measure ℝ} [IsProbabilityMeasure P] {θ θ' : Measure ℝ → B} {T T' : ∀ n, (Fin n → ℝ) → B}

/-- Regularity only depends on the parameter at the tilts and on the estimator almost everywhere
under the tilted sample laws. -/
theorem isRegular_congr {L : Measure B} [IsProbabilityMeasure L]
    (hθ : ∀ h, BddScore P h → ∀ n, θ' (pathLaw P h n) = θ (pathLaw P h n))
    (hT : ∀ h, BddScore P h → ∀ n, T n =ᵐ[sampleLaw (pathLaw P h n) n] T' n)
    (hTm : ∀ n, Measurable (T' n)) (hreg : IsRegular P θ T L) : IsRegular P θ' T' L := by
  refine ⟨hTm, fun h hh => ?_⟩
  refine (hreg.2 h hh).congr (fun n => ?_) (ae_of_all _ fun _ => rfl)
  filter_upwards [hT h hh n] with x hx
  rw [hx, hθ h hh n]

omit [MeasurableSpace B] [BorelSpace B] [IsProbabilityMeasure P] in
/-- Differentiability along bounded tilts only depends on the parameter at `P` and at the
tilts. -/
theorem diffAlongTilts_congr {θdot : (ℝ → ℝ) → B} (hθP : θ' P = θ P)
    (hθ : ∀ h, BddScore P h → ∀ᶠ t in 𝓝[≠] (0 : ℝ), θ' (tilt P h t) = θ (tilt P h t))
    (hd : DiffAlongTilts P θ θdot) : DiffAlongTilts P θ' θdot := by
  obtain ⟨h1, h2, h3, h4⟩ := hd
  refine ⟨h1, h2, h3, fun h hh => (h4 h hh).congr' ?_⟩
  filter_upwards [hθ h hh] with t ht
  rw [ht, hθP]

/-- Efficiency only depends on the parameter at `P` and at the tilts and on the estimator almost
everywhere under the tilted sample laws. -/
theorem isEfficient_congr (hθP : θ' P = θ P)
    (hθ : ∀ h, BddScore P h → ∀ n, θ' (pathLaw P h n) = θ (pathLaw P h n))
    (hT : ∀ h, BddScore P h → ∀ n, T n =ᵐ[sampleLaw (pathLaw P h n) n] T' n)
    (hθt : ∀ h, BddScore P h → ∀ᶠ t in 𝓝[≠] (0 : ℝ), θ' (tilt P h t) = θ (tilt P h t))
    (hTm : ∀ n, Measurable (T' n)) (heff : IsEfficient P θ T) : IsEfficient P θ' T' := by
  obtain ⟨θdot, hd, L, hL, hreg, hlaw⟩ := heff
  exact ⟨θdot, diffAlongTilts_congr hθP hθt hd, L, hL, isRegular_congr hθ hT hTm hreg, hlaw⟩

end Congr

/-! ### The Gini coefficient -/

section Gini

variable {P : Measure ℝ} [IsProbabilityMeasure P]

/-- The tilts of a law with `X ≥ 0` almost surely have nonnegative samples almost surely. -/
theorem ae_nonneg_sample_pathLaw (hpos : ∀ᵐ x ∂P, 0 ≤ x) (h : ℝ → ℝ) (n : ℕ) :
    ∀ᵐ x ∂(sampleLaw (pathLaw P h n) n), ∀ i, 0 ≤ x i := by
  have hac : pathLaw P h n ≪ P := by
    unfold pathLaw
    split_ifs
    · exact withDensity_absolutelyContinuous _ _
    · exact Measure.AbsolutelyContinuous.rfl
  have h1 : ∀ᵐ y ∂(pathLaw P h n), 0 ≤ y := hac.ae_le hpos
  rw [ae_all_iff]
  intro i
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => pathLaw P h n) (i := i)).eventually h1

/-- **Efficiency of the empirical Gini coefficient**. On the model `X ≥ 0`, with `0 < μ = E X` and
`E X² < ∞`, the empirical Gini coefficient `ĝ_n = 1 - 2 ∫_0^1 L̂_n` of the sample
(`empGini (finSeq x) n`) is regular for the Gini coefficient `g(R) = 1 - 2 ∫_0^1 L_R` (`gini R`)
along the bounded tilts, with limit `N(0, E γ(X)²)` (`γ = giniInfl P`), and efficient. The Gaussian
limit may be degenerate. No continuity of `Q` is assumed. -/
theorem empGini_regular_efficient (hpos : ∀ᵐ x ∂P, 0 ≤ x) (hμ : 0 < ∫ x, x ∂P)
    (hP2 : MemLp id 2 P) :
    IsRegular P gini (fun n x => empGini (finSeq x) n)
      (gaussianReal 0 (∫ x, giniInfl P x ^ 2 ∂P).toNNReal) ∧
    IsEfficient P gini (fun n x => empGini (finSeq x) n) := by
  have hP1 : Integrable id P := hP2.integrable one_le_two
  obtain ⟨hreg, heff⟩ := gini_regular_efficient hμ hP2
  rw [giniGrad_eq_giniInfl hP1] at hreg
  have hθ : ∀ h, BddScore P h → ∀ n, gini (pathLaw P h n) = giniCoef (pathLaw P h n) :=
    fun h hh n => (giniCoef_eq_gini (integrable_id_pathLaw hP1 hh n)).symm
  have hT : ∀ h, BddScore P h → ∀ n, giniEst n =ᵐ[sampleLaw (pathLaw P h n) n]
      fun x => empGini (finSeq x) n := fun h _ n =>
    (ae_nonneg_sample_pathLaw hpos h n).mono fun x hx => giniEst_eq_empGini hx
  have hθt : ∀ h, BddScore P h → ∀ᶠ t in 𝓝[≠] (0 : ℝ), gini (tilt P h t) =
      giniCoef (tilt P h t) := fun h hh => by
    filter_upwards [eventually_tilt_ne hh] with t ⟨_, ht⟩
    have := isProbabilityMeasure_tilt hh ht
    exact (giniCoef_eq_gini (Core.integrable_tilt hh ht hP1)).symm
  exact ⟨isRegular_congr hθ hT measurable_empGini_finSeq hreg,
    isEfficient_congr (giniCoef_eq_gini hP1).symm hθ hT hθt measurable_empGini_finSeq heff⟩

/-- **No regular estimator of the Gini coefficient under an infinite variance**, for the parameter
`g(R) = 1 - 2 ∫_0^1 L_R` (`gini R`): on the model `X ≥ 0` with `0 < E X < ∞` and `E X² = ∞`, no
estimator sequence is regular. -/
theorem gini_not_regular_gini (hpos : ∀ᵐ x ∂P, 0 ≤ x) (hP1 : Integrable id P)
    (hμ : 0 < ∫ x, x ∂P) (hP2 : ¬ MemLp id 2 P)
    (T : ∀ n, (Fin n → ℝ) → ℝ) (L : Measure ℝ) [IsProbabilityMeasure L] :
    ¬ IsRegular P gini T L := fun hreg =>
  gini_not_regular hpos hP1 hμ hP2 T L (isRegular_congr
    (fun _h hh n => giniCoef_eq_gini (integrable_id_pathLaw hP1 hh n))
    (fun _ _ _ => ae_of_all _ fun _ => rfl) hreg.1 hreg)

end Gini

end QuantileProcess.IntegratedQuantile
