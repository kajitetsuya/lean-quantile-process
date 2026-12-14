/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.EfficiencyTiltPreserve

/-!
# Convolution representation without a finite mean

For an estimator sequence that is regular and asymptotically linear with an influence function
`ψ` which is also the tilt derivative, every regular limit law of any other estimator is the limit
law convolved with a probability measure. Applied to
the generalized Lorenz curve `GL_n` of the sample, these conclusions hold in `L¹(0, 1)` and in the
Alexiewicz space `A(0, 1)` (represented by primitives `ι = primL1` in `C([0, 1])`) without a
finite mean.

Generic (any separable Banach `B`):
* `asympLin_clt_of_regular`: a regular, asymptotically linear estimator gives the central limit
  theorem `n^{-1/2} ∑ ψ(X_i) ⇝ L` for its limit `L` (Slutsky at `h = 0`).
* `convolution_of_al`: every regular limit law is `L ∗ W` (via `convolution_banach`).

For `GL_n`:
* (a) `efficiency_integral_W_convolution`: under `E X₋² < ∞` and (R2), in `L¹(0, 1)` and in
  `A(0, 1)`.
* (b) `efficiency_alex_W_convolution`: under `E K(X)² < ∞`, in `A(0, 1)`. The finite-mean case is a
  special case of (a) (`condC2_of_integrable`). -/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core QuantileProcess.External
open scoped ENNReal

section Generic

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
  {P : Measure ℝ} [IsProbabilityMeasure P]

omit [CompleteSpace B] in
/-- A regular estimator that is asymptotically linear with influence function `ψ` gives
`n^{-1/2} ∑ ψ(X_i) ⇝ L` under `Pⁿ`, `L` its limit law. -/
theorem asympLin_clt_of_regular (θ : Measure ℝ → B) (ψ : ℝ → B) (hψm : Measurable ψ)
    (T : ∀ n, (Fin n → ℝ) → B) (L : Measure B) [IsProbabilityMeasure L]
    (hreg : IsRegular P θ T L)
    (hi : ∀ ε > 0, Tendsto (fun n : ℕ => sampleLaw P n {x | ε ≤
      ‖√(n : ℝ) • (T n x - θ P) - (√(n : ℝ))⁻¹ • ∑ i, ψ (x i)‖}) atTop (𝓝 0)) :
    TendstoInDistribution (fun (n : ℕ) (x : Fin n → ℝ) => (√(n : ℝ))⁻¹ • ∑ i, ψ (x i))
      atTop id (fun n => sampleLaw P n) L := by
  have hZ : TendstoInDistribution (fun (n : ℕ) (x : Fin n → ℝ) => √(n : ℝ) • (T n x - θ P))
      atTop id (fun n => sampleLaw P n) L := by
    simpa only [conv_pathLaw_zero] using hreg.2 0 (conv_bddScore_zero P)
  refine asympLin_tendstoInDistribution_of_sub _ _ hZ (fun ε hε => ?_) fun n =>
    ((Finset.measurable_sum _ fun i _ => hψm.comp (measurable_pi_apply i)).const_smul
      _).aemeasurable
  refine (hi ε hε).congr fun n => ?_
  congr 1
  ext x
  simp only [mem_ofPred_eq]
  rw [norm_sub_rev]

/-- **Convolution representation** for a regular asymptotically linear
estimator with limit `L`: every regular limit law `L'` (of any estimator sequence `U`) is
`L ∗ W` for a Borel probability measure `W`. -/
theorem convolution_of_al (θ : Measure ℝ → B) (ψ : ℝ → B) (hψm : Measurable ψ)
    (hψ2 : MemLp ψ 2 P) (hψ0 : ∫ x, ψ x ∂P = 0) (T : ∀ n, (Fin n → ℝ) → B)
    (L : Measure B) [IsProbabilityMeasure L] (hreg : IsRegular P θ T L)
    (hi : ∀ ε > 0, Tendsto (fun n : ℕ => sampleLaw P n {x | ε ≤
      ‖√(n : ℝ) • (T n x - θ P) - (√(n : ℝ))⁻¹ • ∑ i, ψ (x i)‖}) atTop (𝓝 0))
    (hiii : ∀ h, BddScore P h → Tendsto (fun t : ℝ => t⁻¹ • (θ (tilt P h t) - θ P))
      (𝓝[≠] 0) (𝓝 (∫ x, h x • ψ x ∂P)))
    (U : ∀ n, (Fin n → ℝ) → B) (L' : Measure B) [IsProbabilityMeasure L']
    (hreg' : IsRegular P θ U L') :
    ∃ W : Measure B, IsProbabilityMeasure W ∧ L' = L ∗ W :=
  convolution_banach P θ ψ hψm hψ2 hψ0 L (asympLin_clt_of_regular θ ψ hψm T L hreg hi)
    (fun h hh => tendsto_pathLaw_of_tilt_ne hh (hiii h hh)) U L'
    hreg'

end Generic

/-! ### `GL_n` in `L¹(0, 1)` and `A(0, 1)` -/

section GenLorenz

variable {P : Measure ℝ} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- Asymptotic linearity in `L¹(0, 1)` transfers to `A(0, 1)` (`‖ι f‖ ≤ ‖f‖_{L¹}`). -/
theorem asympLin_primL1
    (hi : ∀ ε > 0, Tendsto (fun n : ℕ => sampleLaw P n {x | ε ≤
      ‖√(n : ℝ) • (genLorenzL1 (empCdf (finSeq x) n) - genLorenzL1 (cdf P)) -
        (√(n : ℝ))⁻¹ • ∑ i, psiL1 P (x i)‖}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n : ℕ => sampleLaw P n {x | ε ≤
      ‖√(n : ℝ) • (primL1 (genLorenzL1 (empCdf (finSeq x) n)) - primL1 (genLorenzL1 (cdf P))) -
        (√(n : ℝ))⁻¹ • ∑ i, primL1 (psiL1 P (x i))‖}) atTop (𝓝 0) := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hi ε hε)
    (fun _ => bot_le) fun n => measure_mono fun x hx => ?_
  simp only [mem_ofPred_eq] at hx ⊢
  have he : √(n : ℝ) • (primL1 (genLorenzL1 (empCdf (finSeq x) n)) - primL1 (genLorenzL1 (cdf P))) -
      (√(n : ℝ))⁻¹ • ∑ i, primL1 (psiL1 P (x i)) =
      primL1 (√(n : ℝ) • (genLorenzL1 (empCdf (finSeq x) n) - genLorenzL1 (cdf P)) -
        (√(n : ℝ))⁻¹ • ∑ i, psiL1 P (x i)) := by
    simp only [map_sub, map_smul, map_sum]
  rw [he] at hx
  exact hx.trans (norm_primL1_apply_le _)

/-- **The tilt derivative in `A(0, 1)`** under (W): `(ι GL_{P_{t,h}} - ι GL_P)/t → P[h ι ψ]`. -/
theorem tendsto_primL1_genLorenzL1_tilt (hW : CondW P) {h : ℝ → ℝ} (hh : BddScore P h) :
    Tendsto (fun t : ℝ => t⁻¹ • (primL1 (genLorenzL1 (cdf (tilt P h t))) -
      primL1 (genLorenzL1 (cdf P)))) (𝓝[≠] 0)
      (𝓝 (∫ x, h x • primL1 (psiL1 P x) ∂P)) := by
  rw [← primL1_integral_smul_psiL1 hW hh]
  refine ((primL1.continuous.tendsto _).comp (wIntegral_tendsto_genLorenzL1_tilt hW hh)).congr
    fun t => ?_
  simp only [Function.comp_apply, map_smul, map_sub]

/-- The influence function `ι ∘ ψ` in `A(0, 1)`: Borel, square integrable, mean `0`. -/
theorem primL1_psiL1_props (hK : MemLp (fun x => intSurvivalFn (cdf P) x) 2 P) :
    Measurable (fun x => primL1 (psiL1 P x)) ∧
    MemLp (fun x => primL1 (psiL1 P x)) 2 P ∧
    ∫ x, primL1 (psiL1 P x) ∂P = 0 := by
  have hW : CondW P := condW_of_memLp_intSurvivalFn_id hK
  obtain ⟨hψc, hψi, hψ0, -⟩ := psiL1_props hW
  refine ⟨(primL1.continuous.comp hψc).measurable, primL1.comp_memLp' (wIntegral_memLp_psiL1 hK), ?_⟩
  rw [primL1.integral_comp_comm hψi, hψ0, map_zero]

/-- **Convolution representation in the integral norms, no finite mean**: under `E X₋² < ∞` and (R2),
with no finite mean, `GL_n` is regular in `L¹(0, 1)` with the centered Gaussian limit `ν` and in
`A(0, 1)` with `ι ν`, and every regular limit law of an estimator of `GL_P` is `ν ∗ W` in
`L¹(0, 1)`, resp. `ι ν ∗ W` in `A(0, 1)`, for a Borel probability measure `W`. No literature
hypothesis. -/
theorem efficiency_integral_W_convolution (P : Measure ℝ) [IsProbabilityMeasure P]
    (h2 : LeftSecondMoment P) (hC2 : CondC2 P) :
    ∃ ν : Measure (Lp ℝ 1 unifP), ∃ _ : IsGaussian ν,
      IsRegular P (fun R => genLorenzL1 (cdf R)) (fun n x => genLorenzL1 (empCdf (finSeq x) n)) ν ∧
      IsRegular P (fun R => primL1 (genLorenzL1 (cdf R)))
        (fun n x => primL1 (genLorenzL1 (empCdf (finSeq x) n))) (ν.map primL1) ∧
      (∀ (U : ∀ n, (Fin n → ℝ) → Lp ℝ 1 unifP) (L : Measure (Lp ℝ 1 unifP))
          [IsProbabilityMeasure L], IsRegular P (fun R => genLorenzL1 (cdf R)) U L →
        ∃ W : Measure (Lp ℝ 1 unifP), IsProbabilityMeasure W ∧ L = ν ∗ W) ∧
      (∀ (U : ∀ n, (Fin n → ℝ) → C(unitInterval, ℝ)) (L : Measure C(unitInterval, ℝ))
          [IsProbabilityMeasure L], IsRegular P (fun R => primL1 (genLorenzL1 (cdf R))) U L →
        ∃ W : Measure C(unitInterval, ℝ), IsProbabilityMeasure W ∧ L = ν.map primL1 ∗ W) := by
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  have hK : MemLp (fun x => intSurvivalFn (cdf P) x) 2 P :=
    memLp_intSurvivalFn_iff_id.mpr ⟨h2, condC2_imp_condC3 hC2⟩
  obtain ⟨-, -, ⟨ν, hG, hregL, hregA, -⟩, hi⟩ := efficiency_integral_W P h2 hC2
  have hW : CondW P := condW_of_memLp_intSurvivalFn_id hK
  obtain ⟨hψc, -, hψ0, -⟩ := psiL1_props hW
  obtain ⟨hψAm, hψA2, hψA0⟩ := primL1_psiL1_props hK
  refine ⟨ν, hG, hregL, hregA, fun U L _ hU => ?_, fun U L _ hU => ?_⟩
  · exact convolution_of_al _ (psiL1 P) hψc.measurable
      (wIntegral_memLp_psiL1 hK) hψ0 _ ν hregL hi (fun h hh => wIntegral_tendsto_genLorenzL1_tilt hW hh) U L hU
  · exact convolution_of_al _ _ hψAm hψA2 hψA0 _ (ν.map primL1) hregA
      (asympLin_primL1 hi) (fun h hh => tendsto_primL1_genLorenzL1_tilt hW hh) U L hU

/-- **Convolution representation in `A(0, 1)` under `E K(X)² < ∞`**: under `E K(X)² < ∞`, with no
finite mean, `GL_n` is regular in `A(0, 1)` with a centered Gaussian limit `ν`, and every regular
limit law of an estimator of `ι GL_P` in `A(0, 1)` is `ν ∗ W` for a Borel probability measure
`W`. The central limit theorem in `A(0, 1)` is as in `efficiency_alex_W`. -/
theorem efficiency_alex_W_convolution
    (P : Measure ℝ) [IsProbabilityMeasure P] (hK : MemLp (fun x => intSurvivalFn (cdf P) x) 2 P) :
    ∃ ν : Measure C(unitInterval, ℝ), ∃ _ : IsGaussian ν,
      IsRegular P (fun R => primL1 (genLorenzL1 (cdf R)))
        (fun n x => primL1 (genLorenzL1 (empCdf (finSeq x) n))) ν ∧
      ∀ (U : ∀ n, (Fin n → ℝ) → C(unitInterval, ℝ)) (L : Measure C(unitInterval, ℝ))
          [IsProbabilityMeasure L], IsRegular P (fun R => primL1 (genLorenzL1 (cdf R))) U L →
        ∃ W : Measure C(unitInterval, ℝ), IsProbabilityMeasure W ∧ L = ν ∗ W := by
  obtain ⟨-, ⟨ν, hG, -, hreg⟩, hi⟩ := efficiency_alex_W P hK
  have hW : CondW P := condW_of_memLp_intSurvivalFn_id hK
  obtain ⟨hψAm, hψA2, hψA0⟩ := primL1_psiL1_props hK
  exact ⟨ν, hG, hreg, fun U L _ hU => convolution_of_al _ _ hψAm hψA2 hψA0 _ ν hreg
    (asympLin_primL1 hi) (fun h hh => tendsto_primL1_genLorenzL1_tilt hW hh) U L hU⟩

end GenLorenz

end QuantileProcess.IntegratedQuantile
