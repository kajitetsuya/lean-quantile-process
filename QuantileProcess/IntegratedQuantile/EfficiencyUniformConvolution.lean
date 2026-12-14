/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.EfficiencyWReg
import QuantileProcess.IntegratedQuantile.EfficiencyConvolutionDirac

/-!
# Convolution representation in the uniform norm

In `C([0, 1])`, under `E X₁² < ∞` and a quantile function `Q` continuous on `(0, 1)`, the
generalized Lorenz curve `GL_n = J_u F_n⁻¹` of the sample is regular and efficient for `GL_P`;
every regular limit law of an estimator of `GL_P` is the limit of `GL_n` convolved with another
law (a Dirac mass at `0` for an efficient estimator).

* `efficiency_uniform_tilt`: the tilt derivative of `GL_P` in `C([0, 1])` is `h ↦ P[h ψ]` for the
  explicit influence function `ψ` (this identifies the limit `invDeriv (tiltDir P h)` of
  `tendsto_genLorenzC_tilt` with `P[h ψ]`), and `GL_P` is differentiable along bounded tilts.
* `efficiency_uniform_reg_tilt`: `efficiency_uniform_reg` with the same `ψ`, also concluding the tilt
  derivative.
* `efficiency_uniform_convolution`: every regular limit law is `V ∗ W`, with `W = δ₀` for an
  efficient estimator.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core QuantileProcess.External

/-- **Tilt derivative in the uniform norm**: under `E X₁² < ∞` and a continuous `Q`, the
influence function `ψ` (Borel, square integrable, mean `0`, with
`ψ(x)(u) = min(x, Q(u)) - E min(X, Q(u))` on the support and for `u ∈ (0, 1)`) satisfies
`(GL_{P_{t,h}} - GL_P)/t → P[h ψ]` as `t → 0` in `C([0, 1])` for every bounded score `h`, and `GL_P` is
differentiable along bounded tilts with derivative `h ↦ P[h ψ]`. -/
theorem efficiency_uniform_tilt (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP2 : MemLp id 2 P) (hQ : ContinuousOn (quantileFn (cdf P)) (Ioo 0 1)) :
    ∃ ψ : ℝ → C(unitInterval, ℝ), Continuous ψ ∧ MemLp ψ 2 P ∧ ∫ x, ψ x ∂P = 0 ∧
      (∀ x (u : unitInterval), InSupport (cdf P) x → (u : ℝ) ∈ Ioo 0 1 →
        ψ x u = min x (quantileFn (cdf P) u) - ∫ y, min y (quantileFn (cdf P) u) ∂P) ∧
      (∀ h, BddScore P h → Tendsto (fun t : ℝ => t⁻¹ •
        (genLorenzC (tilt P h t) - genLorenzC P)) (𝓝[≠] 0) (𝓝 (∫ x, h x • ψ x ∂P))) ∧
      DiffAlongTilts P genLorenzC (fun h => ∫ x, h x • ψ x ∂P) := by
  have hP1 : Integrable id P := hP2.integrable one_le_two
  have hF : IsIntegrableCDF (cdf P) := isIntegrableCDF_cdf hP1
  obtain ⟨hψc, hψ2, hψ0, hψform, hψtilt⟩ := efficiency_uniform_psi hP1 hP2 hF hQ
  have hiii : ∀ h, BddScore P h → Tendsto (fun t : ℝ => t⁻¹ •
      (genLorenzC (tilt P h t) - genLorenzC P)) (𝓝[≠] 0)
      (𝓝 (∫ x, h x • (fun y => invDeriv (cdf P) (-(hC y - meanC P))) x ∂P)) :=
    fun h hh => by
      rw [← hψtilt h hh]
      exact tendsto_genLorenzC_tilt hP1 hF hQ hh
  exact ⟨_, hψc, hψ2, hψ0, hψform, hiii, asympLin_diffAlongTilts genLorenzC hψ2 hiii⟩

/-- **Efficiency in the uniform norm with the tilt derivative** (`efficiency_uniform_reg`, also
concluding the tilt derivative):
the influence function `ψ` of the asymptotically linear, regular and efficient estimator `GL_n`
is also the gradient, `(GL_{P_{t,h}} - GL_P)/t → P[h ψ]` as `t → 0`. -/
theorem efficiency_uniform_reg_tilt
    (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP2 : MemLp id 2 P) (hQ : ContinuousOn (quantileFn (cdf P)) (Ioo 0 1)) :
    IsEfficient P genLorenzC (fun n x => empIntQuantileC (finSeq x) n) ∧
    ∃ ψ : ℝ → C(unitInterval, ℝ), Measurable ψ ∧ MemLp ψ 2 P ∧ ∫ x, ψ x ∂P = 0 ∧
      (∀ x (u : unitInterval), InSupport (cdf P) x → (u : ℝ) ∈ Ioo 0 1 →
        ψ x u = min x (quantileFn (cdf P) u) - ∫ y, min y (quantileFn (cdf P) u) ∂P) ∧
      (∀ h, BddScore P h → Tendsto (fun t : ℝ => t⁻¹ •
        (genLorenzC (tilt P h t) - genLorenzC P)) (𝓝[≠] 0) (𝓝 (∫ x, h x • ψ x ∂P))) ∧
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
  exact ⟨hAL.2.2.2.2.1, ψ, hψc.measurable, hψ2, hψ0, hψform, hiii,
    ⟨V, hV, hAL.2.2.2.1, hAL.2.1⟩, hi'⟩

/-- **Convolution representation in the uniform norm**: under
`E X₁² < ∞` and a continuous `Q`, `GL_n` is regular in `C([0, 1])` with a limit `V` whose dual
marginals are centered Gaussian, every regular limit law `L` of an estimator of `GL_P` in
`C([0, 1])` is `V ∗ W` for a Borel probability measure `W`, and `W = δ₀` when the estimator is
efficient. -/
theorem efficiency_uniform_convolution
    (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP2 : MemLp id 2 P) (hQ : ContinuousOn (quantileFn (cdf P)) (Ioo 0 1)) :
    ∃ V : Measure C(unitInterval, ℝ), ∃ _ : IsProbabilityMeasure V,
      IsRegular P genLorenzC (fun n x => empIntQuantileC (finSeq x) n) V ∧
      (∀ b : StrongDual ℝ C(unitInterval, ℝ), ∃ v : NNReal, V.map b = gaussianReal 0 v) ∧
      ∀ (U : ∀ n, (Fin n → ℝ) → C(unitInterval, ℝ)) (L : Measure C(unitInterval, ℝ))
          [IsProbabilityMeasure L], IsRegular P genLorenzC U L →
        (∃ W : Measure C(unitInterval, ℝ), IsProbabilityMeasure W ∧ L = V ∗ W) ∧
        (IsEfficient P genLorenzC U →
          ∀ W : Measure C(unitInterval, ℝ), IsProbabilityMeasure W → L = V ∗ W →
            W = Measure.dirac 0) := by
  obtain ⟨hE, ψ, hψm, hψ2, hψ0, -, hiii, ⟨V, hV, hreg, hmarg⟩, hi⟩ :=
    efficiency_uniform_reg_tilt P hP2 hQ
  refine ⟨V, hV, hreg, fun b => ⟨_, hmarg b⟩, fun U L _ hU =>
    ⟨convolution_of_al genLorenzC ψ hψm hψ2 hψ0 _ V hreg hi hiii U L hU,
      fun hE' W _ hW => conv_eq_dirac_of_efficient hE hE' hreg hU hW⟩⟩

end QuantileProcess.IntegratedQuantile
