/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.TailsLimitKernel
import QuantileProcess.IntegratedQuantile.TailsLinearBound
import QuantileProcess.IntegratedQuantile.TailsEndpoint

/-!
# Subsequential limits and the finite-mean corollary through `L¹(0, 1)`

* **Every weak subsequential limit**: under (W) and `E[K(X_1)²] < ∞`, if `J_u𝓠_{φ(k)} ⇝ ν`
  along a strictly increasing `φ`, in `L¹(0, 1)` or in `A(0, 1)`, then `ν` is the centered
  Gaussian law with covariance kernel `κ` (`limit_kernel_l1_subseq`, `limit_kernel_alex_subseq`).
  The proof is that of `limit_kernel_l1`, `limit_kernel_alex`: the scalar central limit theorem
  with Slutsky's lemma for `Λ(J_u𝓠_n)` holds along the whole sequence
  (`tendstoInDistribution_dual_iqProcL1`), hence along `φ`
  (`Core.tendstoInDistribution_comp_atTop`).
* **The finite-mean corollary through `L¹(0, 1)`**: with `E|X_1| < ∞`, the `A(0, 1)` statements
  follow from the `L¹(0, 1)` ones by the continuous mapping theorem for `primL1`
  (`finite_mean_exact_of_l1`, `finite_mean_exact_limits_of_l1`). `finite_mean_exact`,
  `finite_mean_exact_limits`, `finite_mean_exact_limits_kernel` use the Donsker theorem for VC
  classes (`DonskerVCContinuous`) for the `A(0, 1)` part instead. The limit in `A(0, 1)` is the
  image `ν.map primL1` of the limit in `L¹(0, 1)`.
* `∫_0^1 ψ_x = K(x) - E K(X_1)` in the form `(Jψ_x)(1)` (`primL1_psiL1_one`). The endpoint limit
  `U_n(1) ⇝ N(0, Var K(X_1))` under `E[K(X_1)²] < ∞` is `endpoint_limit`.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal NNReal

attribute [local instance] Core.fact_one_ne_top

/-- `(Jψ_x)(1) = ∫_0^1 ψ_x = K(x) - E K(X_1)` under (W). -/
theorem primL1_psiL1_one {μ : Measure ℝ} [IsProbabilityMeasure μ] (hW : CondW μ) (x : ℝ) :
    primL1 (psiL1 μ x) 1 = intSurvivalFn (cdf μ) x - ∫ y, intSurvivalFn (cdf μ) y ∂μ := by
  rw [primL1_apply, ← integral_psiL_eq_intSurvivalFn hW x]
  simp only [Set.Icc.coe_one]
  exact integral_congr_ae (coeFn_psiL1 hW x)

section Process

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} {X : ℕ → Ω → ℝ}

/-! ### Every weak subsequential limit -/

/-- The marginals of a subsequential limit in `L¹(0, 1)`. -/
theorem map_dual_eq_gaussianReal_l1_subseq (hX : IIDSample μ P X) (hW : CondW μ)
    (hK : MemLp (fun ω => intSurvivalFn (cdf μ) (X 0 ω)) 2 P) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {ν : Measure (Lp ℝ 1 unifP)} [IsProbabilityMeasure ν]
    (hconv : TendstoInDistribution (fun k ω => iqProcL1 μ (fun i => X i ω) (φ k)) atTop id
      (fun _ => P) ν)
    (L : StrongDual ℝ (Lp ℝ 1 unifP)) :
    ν.map L = gaussianReal 0 (Var[fun y => L (psiL1 μ y); μ]).toNNReal := by
  have := hX.isProbabilityMeasure
  have hY' := hconv.continuous_comp L.continuous
  have hY := Core.tendstoInDistribution_comp_atTop
    (tendstoInDistribution_dual_iqProcL1 hX hW hK L) hφ.tendsto_atTop
  have e := tendsto_nhds_unique hY'.tendsto hY.tendsto
  have e' := congrArg Subtype.val e
  rw [← variance_comp_eq hX (f := fun y => L (psiL1 μ y))
    (L.continuous.comp (psiL1_props hW).1).measurable]
  simpa [Measure.map_id] using e'

/-- The marginals of a subsequential limit in `A(0, 1)`. -/
theorem map_dual_eq_gaussianReal_alex_subseq (hX : IIDSample μ P X) (hW : CondW μ)
    (hK : MemLp (fun ω => intSurvivalFn (cdf μ) (X 0 ω)) 2 P) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {ν : Measure C(unitInterval, ℝ)} [IsProbabilityMeasure ν]
    (hconv : TendstoInDistribution (fun k ω => primL1 (iqProcL1 μ (fun i => X i ω) (φ k)))
      atTop id (fun _ => P) ν)
    (L : StrongDual ℝ C(unitInterval, ℝ)) :
    ν.map L = gaussianReal 0 (Var[fun y => L (primL1 (psiL1 μ y)); μ]).toNNReal := by
  have := hX.isProbabilityMeasure
  have hY' := hconv.continuous_comp L.continuous
  have hY := Core.tendstoInDistribution_comp_atTop
    (tendstoInDistribution_dual_iqProcL1 hX hW hK (L.comp primL1)) hφ.tendsto_atTop
  simp only [ContinuousLinearMap.comp_apply] at hY
  have e := tendsto_nhds_unique hY'.tendsto hY.tendsto
  have e' := congrArg Subtype.val e
  rw [← variance_comp_eq hX (f := fun y => L (primL1 (psiL1 μ y)))
    ((L.comp primL1).continuous.comp (psiL1_props hW).1).measurable]
  simpa [Measure.map_id] using e'

/-- **Every weak subsequential limit, `B = L¹(0, 1)`.** Under (W) and `E[K(X_1)²] < ∞` (no
finite mean), if `J_u𝓠_{φ(k)} ⇝ ν` in `L¹(0, 1)` along a strictly increasing `φ`, then `ν` is
centered Gaussian with `Cov(L(𝕎), L'(𝕎)) = E[L(ψ_{X_1}) L'(ψ_{X_1})]` and
`Cov(ℓ_φ(𝕎), ℓ_{φ'}(𝕎)) = ∬ φ(u) φ'(v) κ(u, v) du dv`. -/
theorem limit_kernel_l1_subseq (hX : IIDSample μ P X) (hW : CondW μ)
    (hK : MemLp (fun ω => intSurvivalFn (cdf μ) (X 0 ω)) 2 P) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {ν : Measure (Lp ℝ 1 unifP)} [IsProbabilityMeasure ν]
    (hconv : TendstoInDistribution (fun k ω => iqProcL1 μ (fun i => X i ω) (φ k)) atTop id
      (fun _ => P) ν) :
    IsKernelLawL1 μ ν := by
  have := hX.isProbabilityMeasure
  have hKμ := memLp_intSurvivalFn_law (hX.measurable 0) hX.map_eq hK
  obtain ⟨hG, hc, hcov⟩ := isGaussian_cov_of_marginals (Q := μ) (fun y => psiL1 μ y)
    (fun L => memLp_dual_psiL1 hW hKμ L)
    (map_dual_eq_gaussianReal_l1_subseq hX hW hK hφ hconv)
  refine ⟨hG, hc, hcov, fun φ hφm C hφ φ' hφm' C' hφ' => ?_⟩
  rw [hcov]
  exact (integral_intAgainst_psiL1_mul_eq hW hKμ hφm hφm' hφ hφ').1

/-- **Every weak subsequential limit, `B = A(0, 1)`.** Under (W) and `E[K(X_1)²] < ∞` (no
finite mean), if `J_u𝓠_{φ(k)} ⇝ ν` in `A(0, 1)` (primitives in `C([0, 1])`) along a strictly
increasing `φ`, then `ν` is centered Gaussian with
`Cov(L(𝕎), L'(𝕎)) = E[L(Jψ_{X_1}) L'(Jψ_{X_1})]` and
`Cov(ℓ_s(𝕎), ℓ_t(𝕎)) = ∬ 1_{[0,s)}(u) 1_{[0,t)}(v) κ(u, v) du dv`. -/
theorem limit_kernel_alex_subseq (hX : IIDSample μ P X) (hW : CondW μ)
    (hK : MemLp (fun ω => intSurvivalFn (cdf μ) (X 0 ω)) 2 P) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {ν : Measure C(unitInterval, ℝ)} [IsProbabilityMeasure ν]
    (hconv : TendstoInDistribution (fun k ω => primL1 (iqProcL1 μ (fun i => X i ω) (φ k)))
      atTop id (fun _ => P) ν) :
    IsKernelLawA μ ν := by
  have := hX.isProbabilityMeasure
  have hKμ := memLp_intSurvivalFn_law (hX.measurable 0) hX.map_eq hK
  obtain ⟨hG, hc, hcov⟩ := isGaussian_cov_of_marginals (Q := μ)
    (fun y => primL1 (psiL1 μ y))
    (fun L => memLp_dual_psiL1 hW hKμ (L.comp primL1))
    (map_dual_eq_gaussianReal_alex_subseq hX hW hK hφ hconv)
  refine ⟨hG, hc, hcov, fun s t => ?_⟩
  have h := hcov (ContinuousMap.evalCLM ℝ s) (ContinuousMap.evalCLM ℝ t)
  simp only [ContinuousMap.evalCLM_apply] at h
  rw [h]
  simp_rw [primL1_apply_eq_intAgainst]
  exact (integral_intAgainst_psiL1_mul_eq hW hKμ (measurable_indIio s) (measurable_indIio t)
    (abs_indIio_le s) (abs_indIio_le t)).1

/-! ### The finite-mean corollary -/

/-- **Exactness under a finite mean**: the `A(0, 1)` statements are reached through `L¹(0, 1)`
convergence and the continuous map `primL1`. Under `E|X_1| < ∞` (which gives (W)) the following
are equivalent:
(i) `E[X₋²] < ∞`; (ii) `E[K(X_1)²] < ∞`; (iii) `J_u𝓠_n` converges in distribution in
`L¹(0, 1)`; (iv) `J_u𝓠_n` is tight in `L¹(0, 1)`; (v) `J_u𝓠_n` converges in distribution in
`A(0, 1)`; (vi) `J_u𝓠_n` is tight in `A(0, 1)`; (vii) `U_n(1)` is tight.
The same list as `finite_mean_exact`, proved without `DonskerVCContinuous`. -/
theorem finite_mean_exact_of_l1 (hX : IIDSample μ P X) (hX₀ : Integrable (X 0) P) :
    List.TFAE
      [LeftSecondMoment μ,
        MemLp (fun ω => intSurvivalFn (cdf μ) (X 0 ω)) 2 P,
        ∃ ν : Measure (Lp ℝ 1 unifP), ∃ _ : IsProbabilityMeasure ν,
          TendstoInDistribution (fun n ω => iqProcL1 μ (fun i => X i ω) n) atTop id
            (fun _ => P) ν,
        IsTightMeasureSet (range fun n => P.map (fun ω => iqProcL1 μ (fun i => X i ω) n)),
        ∃ ν : Measure C(unitInterval, ℝ), ∃ _ : IsProbabilityMeasure ν,
          TendstoInDistribution (fun n ω => primL1 (iqProcL1 μ (fun i => X i ω) n)) atTop id
            (fun _ => P) ν,
        IsTightMeasureSet
          (range fun n => P.map (fun ω => primL1 (iqProcL1 μ (fun i => X i ω) n))),
        IsTightMeasureSet
          (range fun n => P.map (fun ω => primL1 (iqProcL1 μ (fun i => X i ω) n) 1))] := by
  have hμ : Integrable id μ := by
    rw [← hX.map_eq]
    exact (integrable_map_measure aestronglyMeasurable_id (hX.measurable 0).aemeasurable).mpr hX₀
  have := hX.isProbabilityMeasure
  have hW := condW_of_integrable hμ
  tfae_have 1 ↔ 2 := by
    have hX' := hX
    obtain ⟨hXm, -, -, rfl⟩ := hX'
    exact (memLp_intSurvivalFn_iff_of_integrable (hXm 0) hX₀).symm
  tfae_have 1 → 3 := fun h2 =>
    ((l1_exact hX hW).out 1 2).mp (And.intro h2 (condC2_of_integrable hμ))
  tfae_have 3 → 4 := ((l1_exact hX hW).out 2 3).mp
  tfae_have 3 → 5 := by
    rintro ⟨ν, _, hconv⟩
    have : IsProbabilityMeasure (ν.map primL1) :=
      (Measure.isProbabilityMeasure_map_iff primL1.continuous.measurable.aemeasurable).mpr
        inferInstance
    exact ⟨ν.map primL1, this, Core.tendstoInDistribution_map_id
      (hconv.continuous_comp primL1.continuous)⟩
  tfae_have 4 → 6 := fun h =>
    IsTightMeasureSet.range_map_comp (fun n => measurable_iqProcL1 μ hX.measurable n) h
      primL1.continuous
  tfae_have 5 → 6 := by
    rintro ⟨ν, _, hconv⟩
    exact isTightMeasureSet_range_map_of_tendstoInDistribution
      (fun n => measurable_primL1_iqProcL1 μ hX.measurable n) hconv
  tfae_have 6 → 7 := fun h =>
    IsTightMeasureSet.range_map_comp (f := fun g : C(unitInterval, ℝ) => g 1)
      (fun n => measurable_primL1_iqProcL1 μ hX.measurable n) h
      (continuous_eval_const (1 : unitInterval))
  tfae_have 7 → 2 := memLp_intSurvivalFn_of_isTightMeasureSet hX hX₀
  tfae_finish

/-- **Exactness under a finite mean, the limits.** Under `E|X_1| < ∞` and `E[X₋²] < ∞`, `J_u𝓠_n ⇝ ν`
in `L¹(0, 1)`, with `ν` the centered Gaussian law with covariance kernel `κ`;
`J_u𝓠_n ⇝ ν' = ν.map primL1` in `A(0, 1)` (continuous mapping), with `ν'` the centered Gaussian law
with covariance kernel `κ` concentrated on `C₀([0, 1])`; and `U_n(1) ⇝ N(0, Var K(X_1))`. -/
theorem finite_mean_exact_limits_of_l1 (hX : IIDSample μ P X) (hX₀ : Integrable (X 0) P)
    (h2 : LeftSecondMoment μ) :
    ∃ ν : Measure (Lp ℝ 1 unifP), ∃ _ : IsGaussian ν,
      IsKernelLawL1 μ ν ∧
      TendstoInDistribution (fun n ω => iqProcL1 μ (fun i => X i ω) n) atTop id
        (fun _ => P) ν ∧
      ∃ ν' : Measure C(unitInterval, ℝ), ∃ _ : IsGaussian ν', ν' = ν.map primL1 ∧
        IsKernelLawA μ ν' ∧
        (∀ᵐ g ∂ν', g 0 = 0) ∧
        TendstoInDistribution (fun n ω => primL1 (iqProcL1 μ (fun i => X i ω) n)) atTop id
          (fun _ => P) ν' ∧
        TendstoInDistribution (fun n ω => primL1 (iqProcL1 μ (fun i => X i ω) n) 1) atTop id
          (fun _ => P)
          (gaussianReal 0 (Var[fun ω => intSurvivalFn (cdf μ) (X 0 ω); P]).toNNReal) := by
  have hμ : Integrable id μ := by
    rw [← hX.map_eq]
    exact (integrable_map_measure aestronglyMeasurable_id (hX.measurable 0).aemeasurable).mpr hX₀
  have := hX.isProbabilityMeasure
  have hW := condW_of_integrable hμ
  have hK : MemLp (fun ω => intSurvivalFn (cdf μ) (X 0 ω)) 2 P := by
    have hX' := hX
    obtain ⟨hXm, -, -, rfl⟩ := hX'
    exact (memLp_intSurvivalFn_iff_of_integrable (hXm 0) hX₀).mpr h2
  obtain ⟨-, ν, hG, hker, hconv⟩ := primitive_l1_kernel hX h2 (condC2_of_integrable hμ)
  have hconvA : TendstoInDistribution (fun n ω => primL1 (iqProcL1 μ (fun i => X i ω) n))
      atTop id (fun _ => P) (ν.map primL1) :=
    Core.tendstoInDistribution_map_id (hconv.continuous_comp primL1.continuous)
  have : IsProbabilityMeasure (ν.map primL1) :=
    (Measure.isProbabilityMeasure_map_iff primL1.continuous.measurable.aemeasurable).mpr
      inferInstance
  have hkerA := limit_kernel_alex hX hW hK hconvA
  have hzero : ∀ᵐ g ∂(ν.map primL1), g 0 = 0 := by
    rw [ae_map_iff primL1.continuous.measurable.aemeasurable
      (isClosed_eq (continuous_eval_const 0) continuous_const).measurableSet]
    exact ae_of_all _ fun f => primL1_apply_zero f
  exact ⟨ν, hG, hker, hconv, ν.map primL1, hkerA.isGaussian, rfl, hkerA, hzero, hconvA,
    (endpoint_limit hX hK).2⟩

end Process

end QuantileProcess.IntegratedQuantile
