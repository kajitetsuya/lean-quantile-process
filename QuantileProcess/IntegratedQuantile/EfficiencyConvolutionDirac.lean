/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.EfficiencyConvolution

/-!
# The convolution factor of an efficient estimator is `δ₀`

In the convolution representation `L' = L ∗ W` of a regular limit law, the factor `W` is the
Dirac mass at `0` when the estimator is efficient. If a law `N` has Gaussian dual marginals (so
its characteristic functional `charFunDual N` does not vanish) and `N = N ∗ W`, then `W = δ₀`.

* `eq_dirac_of_conv_self`: `N = N ∗ W` with Gaussian dual marginals of `N` forces
  `W = δ₀` (charFunDual of a convolution is the product; Gaussian charFunDual is nonzero;
  `Measure.ext_of_charFunDual`).
* `isRegular_limit_unique`: the regular limit law is unique.
* `efficient_limit_eq`: two efficient estimator sequences of the same `θ` have the same
  limit law.
* `conv_eq_dirac_of_efficient`: if `T` and `U` are efficient for `θ` with limits `L`, `L'`
  and `L' = L ∗ W`, then `W = δ₀`.
* `efficiency_integral_W_conv_dirac`: for `GL_n` in `L¹(0, 1)` and `A(0, 1)` under `E X₋² < ∞` and
  (R2): every regular limit law is `ν ∗ W`, and `W = δ₀` for an efficient estimator. Under a
  finite mean, (R2) holds (`condC2_of_integrable`).
* `efficiency_alex_W_conv_dirac`: the statement of `efficiency_integral_W_conv_dirac` in `A(0, 1)`
  under `E K(X)² < ∞`.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory Complex QuantileProcess.Core QuantileProcess.External
open scoped ENNReal

section Generic

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]

omit [CompleteSpace B] [SecondCountableTopology B] in
/-- The characteristic functional of a law with Gaussian dual marginals does not vanish. -/
theorem charFunDual_ne_zero_of_gaussian_marginals (N : Measure B)
    (hN : ∀ b : StrongDual ℝ B, ∃ m : ℝ, ∃ v : NNReal, N.map b = gaussianReal m v)
    (b : StrongDual ℝ B) : charFunDual N b ≠ 0 := by
  obtain ⟨m, v, h⟩ := hN b
  rw [charFunDual_eq_charFun_map_one, h, charFun_gaussianReal]
  exact Complex.exp_ne_zero _

/-- **`W = δ₀`**: if `N` has Gaussian dual marginals and `N = N ∗ W` for a probability measure
`W`, then `W = δ₀`. -/
theorem eq_dirac_of_conv_self (N W : Measure B) [IsProbabilityMeasure N]
    [IsProbabilityMeasure W]
    (hN : ∀ b : StrongDual ℝ B, ∃ m : ℝ, ∃ v : NNReal, N.map b = gaussianReal m v)
    (h : N = N ∗ W) : W = Measure.dirac 0 := by
  refine Measure.ext_of_charFunDual (funext fun b => ?_)
  have h1 : charFunDual N b = charFunDual N b * charFunDual W b := by
    conv_lhs => rw [h]
    exact charFunDual_conv b
  have h0 := charFunDual_ne_zero_of_gaussian_marginals N hN b
  rw [charFunDual_dirac, map_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  have h2 : charFunDual N b * (charFunDual W b - 1) = 0 := by
    rw [mul_sub, mul_one, ← h1, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 h0
  · exact sub_eq_zero.mp h3

/-- Two laws with the same dual marginals are equal. -/
theorem eq_of_map_dual_eq (L L' : Measure B) [IsProbabilityMeasure L]
    [IsProbabilityMeasure L'] (h : ∀ b : StrongDual ℝ B, L.map b = L'.map b) : L = L' :=
  Measure.ext_of_charFunDual (funext fun b => by
    rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one, h b])

variable {P : Measure ℝ} [IsProbabilityMeasure P]

omit [CompleteSpace B] [SecondCountableTopology B] in
/-- The regular limit law is unique (convergence along `h = 0`). -/
theorem isRegular_limit_unique [SecondCountableTopology B] {θ : Measure ℝ → B}
    {T : ∀ n, (Fin n → ℝ) → B} {L L' : Measure B} [IsProbabilityMeasure L]
    [IsProbabilityMeasure L'] (h : IsRegular P θ T L) (h' : IsRegular P θ T L') : L = L' := by
  have e := tendstoInDistribution_unique _ (h.2 0 (conv_bddScore_zero P))
    (h'.2 0 (conv_bddScore_zero P))
  simpa only [Measure.map_id] using e

/-- Two efficient estimator sequences of the same `θ` have the same limit law. -/
theorem efficient_limit_eq {θ : Measure ℝ → B} {T U : ∀ n, (Fin n → ℝ) → B}
    (hT : IsEfficient P θ T) (hU : IsEfficient P θ U) {L L' : Measure B}
    [IsProbabilityMeasure L] [IsProbabilityMeasure L']
    (hregT : IsRegular P θ T L) (hregU : IsRegular P θ U L') : L = L' := by
  obtain ⟨θ₁, hd₁, L₁, hL₁, hr₁, hm₁⟩ := hT
  obtain ⟨θ₂, hd₂, L₂, hL₂, hr₂, hm₂⟩ := hU
  have e1 : L = L₁ := isRegular_limit_unique hregT hr₁
  have e2 : L' = L₂ := isRegular_limit_unique hregU hr₂
  subst e1 e2
  have hθeq : ∀ h, BddScore P h → θ₁ h = θ₂ h := fun h hh =>
    tendsto_nhds_unique (hd₁.2.2.2 h hh) (hd₂.2.2.2 h hh)
  have hadj : ∀ b : StrongDual ℝ B, adjNormSq P θ₁ b = adjNormSq P θ₂ b := fun b => by
    unfold adjNormSq
    refine iSup_congr fun h => ?_
    rw [hθeq h.1 h.2.1]
  exact eq_of_map_dual_eq _ _ fun b => by rw [hm₁ b, hm₂ b, hadj b]

/-- **The convolution factor of an efficient estimator is `δ₀`**: if `T` is efficient with limit `L`, `U` is efficient with limit `L'`, and
`L' = L ∗ W` for a probability measure `W`, then `W = δ₀`. -/
theorem conv_eq_dirac_of_efficient {θ : Measure ℝ → B} {T U : ∀ n, (Fin n → ℝ) → B}
    (hT : IsEfficient P θ T) (hU : IsEfficient P θ U) {L L' W : Measure B}
    [IsProbabilityMeasure L] [IsProbabilityMeasure L'] [IsProbabilityMeasure W]
    (hregT : IsRegular P θ T L) (hregU : IsRegular P θ U L') (hconv : L' = L ∗ W) :
    W = Measure.dirac 0 := by
  have e : L = L' := efficient_limit_eq hT hU hregT hregU
  obtain ⟨θ₁, -, L₁, hL₁, hr₁, hm₁⟩ := hT
  have e1 : L = L₁ := isRegular_limit_unique hregT hr₁
  refine eq_dirac_of_conv_self L W (fun b => ⟨0, _, by rw [e1, hm₁ b]⟩) ?_
  rw [e]
  exact hconv.trans (by rw [e])

end Generic

/-! ### `GL_n` in `L¹(0, 1)` and `A(0, 1)` -/

section GenLorenz

/-- **Efficient limits in the integral norms, no finite mean**: under `E X₋² < ∞` and (R2), with no
finite mean, `GL_n` is regular and efficient in `L¹(0, 1)` with the centered Gaussian limit `ν`
and in `A(0, 1)` with `ι ν`; every regular limit law of an estimator is `ν ∗ W` (resp.
`ι ν ∗ W`) for a Borel probability measure `W`, and for an efficient estimator `W = δ₀`. -/
theorem efficiency_integral_W_conv_dirac (P : Measure ℝ) [IsProbabilityMeasure P]
    (h2 : LeftSecondMoment P) (hC2 : CondC2 P) :
    ∃ ν : Measure (Lp ℝ 1 unifP), ∃ _ : IsGaussian ν,
      IsRegular P (fun R => genLorenzL1 (cdf R)) (fun n x => genLorenzL1 (empCdf (finSeq x) n)) ν ∧
      IsRegular P (fun R => primL1 (genLorenzL1 (cdf R)))
        (fun n x => primL1 (genLorenzL1 (empCdf (finSeq x) n))) (ν.map primL1) ∧
      (∀ (U : ∀ n, (Fin n → ℝ) → Lp ℝ 1 unifP) (L : Measure (Lp ℝ 1 unifP))
          [IsProbabilityMeasure L], IsRegular P (fun R => genLorenzL1 (cdf R)) U L →
        (∃ W : Measure (Lp ℝ 1 unifP), IsProbabilityMeasure W ∧ L = ν ∗ W) ∧
        (IsEfficient P (fun R => genLorenzL1 (cdf R)) U →
          ∀ W : Measure (Lp ℝ 1 unifP), IsProbabilityMeasure W → L = ν ∗ W →
            W = Measure.dirac 0)) ∧
      (∀ (U : ∀ n, (Fin n → ℝ) → C(unitInterval, ℝ)) (L : Measure C(unitInterval, ℝ))
          [IsProbabilityMeasure L], IsRegular P (fun R => primL1 (genLorenzL1 (cdf R))) U L →
        (∃ W : Measure C(unitInterval, ℝ), IsProbabilityMeasure W ∧ L = ν.map primL1 ∗ W) ∧
        (IsEfficient P (fun R => primL1 (genLorenzL1 (cdf R))) U →
          ∀ W : Measure C(unitInterval, ℝ), IsProbabilityMeasure W → L = ν.map primL1 ∗ W →
            W = Measure.dirac 0)) := by
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  obtain ⟨hEL, hEA, -, -⟩ := efficiency_integral_W P h2 hC2
  obtain ⟨ν, hG, hregL, hregA, hcL, hcA⟩ := efficiency_integral_W_convolution P h2 hC2
  have : IsProbabilityMeasure (ν.map primL1) :=
    (Measure.isProbabilityMeasure_map_iff primL1.continuous.measurable.aemeasurable).mpr inferInstance
  refine ⟨ν, hG, hregL, hregA, fun U L _ hU => ⟨hcL U L hU, fun hE W _ hW =>
    conv_eq_dirac_of_efficient hEL hE hregL hU hW⟩, fun U L _ hU => ⟨hcA U L hU,
    fun hE W _ hW => conv_eq_dirac_of_efficient hEA hE hregA hU hW⟩⟩

/-- **Efficient limits in `A(0, 1)` under `E K(X)² < ∞`**: every regular limit law
is `ν ∗ W`, and `W = δ₀` for an efficient estimator. -/
theorem efficiency_alex_W_conv_dirac
    (P : Measure ℝ) [IsProbabilityMeasure P] (hK : MemLp (fun x => intSurvivalFn (cdf P) x) 2 P) :
    ∃ ν : Measure C(unitInterval, ℝ), ∃ _ : IsGaussian ν,
      IsRegular P (fun R => primL1 (genLorenzL1 (cdf R)))
        (fun n x => primL1 (genLorenzL1 (empCdf (finSeq x) n))) ν ∧
      ∀ (U : ∀ n, (Fin n → ℝ) → C(unitInterval, ℝ)) (L : Measure C(unitInterval, ℝ))
          [IsProbabilityMeasure L], IsRegular P (fun R => primL1 (genLorenzL1 (cdf R))) U L →
        (∃ W : Measure C(unitInterval, ℝ), IsProbabilityMeasure W ∧ L = ν ∗ W) ∧
        (IsEfficient P (fun R => primL1 (genLorenzL1 (cdf R))) U →
          ∀ W : Measure C(unitInterval, ℝ), IsProbabilityMeasure W → L = ν ∗ W →
            W = Measure.dirac 0) := by
  obtain ⟨hE, -, -⟩ := efficiency_alex_W P hK
  obtain ⟨ν, hG, hreg, hc⟩ := efficiency_alex_W_convolution P hK
  exact ⟨ν, hG, hreg, fun U L _ hU => ⟨hc U L hU, fun hE' W _ hW =>
    conv_eq_dirac_of_efficient hE hE' hreg hU hW⟩⟩

end GenLorenz

end QuantileProcess.IntegratedQuantile
