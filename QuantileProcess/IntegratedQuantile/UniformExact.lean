/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.QuantileCLT
import QuantileProcess.IntegratedQuantile.UniformNecessity
import QuantileProcess.Core.Weak.Tight

/-!
# The exact condition in the primitive-uniform norm

For an i.i.d. sample with law `μ` and `E|X₁| < ∞`, the following are equivalent
(`uniform_exact`): the integrated quantile process `W_n = √n (GL_n - GL)` converges in
distribution in `C([0, 1])`; the laws of `W_n` form a tight family in `C([0, 1])`;
`E X₁² < ∞` and `Q` is continuous on `(0, 1)`. Under these conditions every limit law is that of
`V = -Z ∘ Q` (`uniform_exact_limit`), with `Z` the centered Gaussian limit of `J𝔽_n`.

Sufficiency uses the Donsker theorem for VC classes (`DonskerVCContinuous`, proved as
`External.donskerVCContinuous`) through `quantile_clt`.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} {X : ℕ → Ω → ℝ}

/-- **The exact condition in the primitive-uniform norm.** Stated in `C([0, 1])`; every `W_n`
vanishes at `0` and `C₀([0, 1])` is closed, so tightness in `C([0, 1])` is tightness in
`C₀([0, 1])`, and convergence in distribution in `C([0, 1])` is convergence in distribution in
`C₀([0, 1])`. The limit is identified in `uniform_exact_limit`. -/
theorem uniform_exact
    (hX : IIDSample μ P X) (hX₀ : Integrable (X 0) P) :
    List.TFAE
      [∃ ν : Measure C(unitInterval, ℝ), ∃ _ : IsProbabilityMeasure ν,
          TendstoInDistribution (fun n ω => iqProcC μ (fun i => X i ω) n) atTop id
            (fun _ => P) ν,
        IsTightMeasureSet (range fun n => P.map (fun ω => iqProcC μ (fun i => X i ω) n)),
        MemLp (X 0) 2 P ∧ ContinuousOn (quantileFn (cdf μ)) (Ioo 0 1)] := by
  tfae_have 1 → 2 := by
    rintro ⟨ν, _, hconv⟩
    refine (isTightMeasureSet_range_of_tendsto hconv.tendsto).subset ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨_, ⟨n, rfl⟩, rfl⟩
  tfae_have 2 → 3 := fun h => (quantile_necessity hX hX₀ h).symm
  tfae_have 3 → 1 := by
    rintro ⟨hX2, hQ⟩
    obtain ⟨ν, hG, -, -, -, hconv, -⟩ := quantile_clt hX hX₀ hX2 hQ
    exact ⟨_, inferInstance, tendstoInDistribution_id_of rfl hconv⟩
  tfae_finish

/-- **The limit in the primitive-uniform norm**: under the conditions of `uniform_exact`, every
limit law of `W_n` is the law of `V = -Z ∘ Q`, with `Z ~ ν` the centered Gaussian limit of
`J𝔽_n`. -/
theorem uniform_exact_limit
    (hX : IIDSample μ P X) (hX₀ : Integrable (X 0) P) (hX2 : MemLp (X 0) 2 P)
    (hQ : ContinuousOn (quantileFn (cdf μ)) (Ioo 0 1))
    {ν' : Measure C(unitInterval, ℝ)} [IsProbabilityMeasure ν']
    (h : TendstoInDistribution (fun n ω => iqProcC μ (fun i => X i ω) n) atTop id
      (fun _ => P) ν') :
    ∃ ν : Measure C(EReal, ℝ), ∃ _ : IsGaussian ν,
      (∀ x, ∫ f, f x ∂ν = 0) ∧
      (∀ x y, ∫ f, f x * f y ∂ν = cov[fun ω => hIdx x (X 0 ω), fun ω => hIdx y (X 0 ω); P]) ∧
      TendstoInDistribution (fun n ω => empPrim μ (fun i => X i ω) n) atTop id
        (fun _ => P) ν ∧
      ν' = ν.map (negComp (extQuantileC (cdf μ))) := by
  obtain ⟨ν, hG, hmean, hcov, hemp, hconv, -⟩ := quantile_clt hX hX₀ hX2 hQ
  refine ⟨ν, hG, hmean, hcov, hemp, ?_⟩
  simpa [Measure.map_id] using tendstoInDistribution_unique _ h hconv

end QuantileProcess.IntegratedQuantile
