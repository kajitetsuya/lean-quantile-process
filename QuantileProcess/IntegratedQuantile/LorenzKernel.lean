/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.LorenzL1

/-!
# The covariance kernel of the Lorenz limit

Let `μ` be a law on `ℝ` with `m = E X ≠ 0` and `E X² < ∞`, `L` its Lorenz curve, and
`ℓ_x = (ψ_x - L (x - m))/m` the influence function (`ellL μ`, `ellL1 μ`). The limit `𝕃` of the
Lorenz process `𝕃_n = √n (L̂_n - L)` has covariance kernel `E[ℓ_X(u) ℓ_X(v)]` (`lorenzKernel`),
in the following sense.

* In `L¹(0, 1)`, for `ℓ_φ(f) = ∫_0^1 φ f` with bounded measurable `φ`,
  `Cov(ℓ_{φ₁}(𝕃), ℓ_{φ₂}(𝕃)) = ∬ φ₁(u) φ₂(v) E[ℓ_X(u) ℓ_X(v)] du dv`
  (`IsLorenzLawL1.cov_kernel`).
* In `A(0, 1)` (primitives in `C([0, 1])`), for the evaluations of the primitive
  `𝕃̄(s) = ∫_0^s 𝕃`,
  `Cov(𝕃̄(s), 𝕃̄(t)) = ∬ 1_{[0,s)}(u) 1_{[0,t)}(v) E[ℓ_X(u) ℓ_X(v)] du dv`
  (`IsLorenzLawA μ ν`, `IsLorenzLawA.cov_eval`).
* These covariances, with centering, determine the law (`IsLorenzLawL1.eq_of_cov`,
  `IsLorenzLawA.eq_of_cov`, `IsLorenzLawA.unique`).

`lorenz_limit_l1_kernel`, `lorenz_limit_alex_kernel`: for an i.i.d. sample with law `μ`, the
limit of `𝕃_n` in `L¹(0, 1)` and in `A(0, 1)`, with its covariance kernel and uniqueness.
Nonnegativity of `X` is not used.

The integrand `φ₁(u) φ₂(v) E[ℓ_X(u) ℓ_X(v)]` is integrable on `(0, 1)²`
(`integral_intAgainst_ellL1_mul_eq`), by `E‖ℓ_X‖²_{L¹} < ∞`
(`memLp_two_ellL1`) and Fubini.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal NNReal

attribute [local instance] Core.fact_one_ne_top

/-! ### The kernel -/

section Kernel

/-- The covariance kernel of the Lorenz limit, `E[ℓ_X(u) ℓ_X(v)]` for `X ~ μ`, `ℓ` the influence
function. -/
noncomputable def lorenzKernel (μ : Measure ℝ) (u v : ℝ) : ℝ :=
  ∫ y, ellL μ y u * ellL μ y v ∂μ

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem intAgainst_ellL1 (hint : Integrable id μ) {φ : ℝ → ℝ} (hφm : Measurable φ) {C : ℝ}
    (hφ : ∀ u, |φ u| ≤ C) (x : ℝ) :
    intAgainst φ (ellL1 μ x) = ∫ u, φ u * ellL μ x u ∂unifP := by
  rw [intAgainst_apply hφm hφ]
  exact integral_congr_ae ((coeFn_ellL1 hint x).mono fun u hu => by simp only [hu])

theorem integral_norm_mul_ellL_le (hint : Integrable id μ) {φ : ℝ → ℝ} (hφm : Measurable φ)
    {C : ℝ} (hφ : ∀ u, |φ u| ≤ C) (x : ℝ) :
    ∫ u, ‖φ u * ellL μ x u‖ ∂unifP ≤ C * ‖ellL1 μ x‖ := by
  have hi : Integrable (ellL μ x) unifP := memLp_one_iff_integrable.mp (memLp_ellL hint x)
  have h : (ellL1 μ x : ℝ → ℝ) =ᵐ[unifP] ellL μ x := coeFn_ellL1 hint x
  rw [L1.norm_eq_integral_norm, ← integral_const_mul]
  calc ∫ u, ‖φ u * ellL μ x u‖ ∂unifP ≤ ∫ u, C * ‖ellL μ x u‖ ∂unifP :=
        integral_mono (hi.bdd_mul hφm.aestronglyMeasurable
          (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hφ u)).norm
          (hi.norm.const_mul C) fun u => by
            rw [norm_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hφ u) (norm_nonneg _)
    _ = ∫ u, C * ‖ellL1 μ x u‖ ∂unifP :=
        integral_congr_ae (h.mono fun u hu => by simp only [hu])

/-- **Fubini**: `E[ℓ_φ(ℓ_X) ℓ_{φ'}(ℓ_X)] = ∬ φ(u) φ'(v) E[ℓ_X(u) ℓ_X(v)] du dv` under
`E X² < ∞`, the integrand being integrable on `(0, 1)²`. -/
theorem integral_intAgainst_ellL1_mul_eq (hint : Integrable id μ) (h2 : MemLp id 2 μ)
    {φ φ' : ℝ → ℝ} (hφm : Measurable φ) (hφm' : Measurable φ') {C C' : ℝ}
    (hφ : ∀ u, |φ u| ≤ C) (hφ' : ∀ u, |φ' u| ≤ C') :
    ∫ y, intAgainst φ (ellL1 μ y) * intAgainst φ' (ellL1 μ y) ∂μ =
        ∫ z, φ z.1 * φ' z.2 * lorenzKernel μ z.1 z.2 ∂(unifP.prod unifP) ∧
      Integrable (fun z => φ z.1 * φ' z.2 * lorenzKernel μ z.1 z.2) (unifP.prod unifP) := by
  set g : ℝ → ℝ × ℝ → ℝ := fun y z =>
    φ z.1 * ellL μ y z.1 * (φ' z.2 * ellL μ y z.2) with hg
  have hψ := measurable_uncurry_ellL hint
  have hgm : Measurable (Function.uncurry g) := by
    have h1 : Measurable fun p : ℝ × (ℝ × ℝ) => ellL μ p.1 p.2.1 :=
      hψ.comp (measurable_fst.prodMk measurable_snd.fst)
    have h2 : Measurable fun p : ℝ × (ℝ × ℝ) => ellL μ p.1 p.2.2 :=
      hψ.comp (measurable_fst.prodMk measurable_snd.snd)
    exact ((hφm.comp measurable_snd.fst).mul h1).mul ((hφm'.comp measurable_snd.snd).mul h2)
  have hC : 0 ≤ C := (abs_nonneg _).trans (hφ 0)
  have hi : ∀ x, Integrable (ellL μ x) unifP := fun x =>
    memLp_one_iff_integrable.mp (memLp_ellL hint x)
  have hsq : Integrable (fun y => C * C' * ‖ellL1 μ y‖ ^ 2) μ :=
    ((memLp_two_ellL1 hint h2).norm.integrable_sq).const_mul _
  have hint2 : Integrable (Function.uncurry g) (μ.prod (unifP.prod unifP)) := by
    rw [integrable_prod_iff hgm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun y => ?_, ?_⟩
    · exact (hi y).bdd_mul hφm.aestronglyMeasurable
        (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hφ u) |>.mul_prod
        ((hi y).bdd_mul hφm'.aestronglyMeasurable
          (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hφ' u))
    · refine hsq.mono' (hgm.norm.stronglyMeasurable.integral_prod_right'
        (ν := unifP.prod unifP)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
      have he : ∫ z, ‖Function.uncurry g (y, z)‖ ∂(unifP.prod unifP) =
          (∫ u, ‖φ u * ellL μ y u‖ ∂unifP) * ∫ v, ‖φ' v * ellL μ y v‖ ∂unifP := by
        rw [← integral_prod_mul]
        exact integral_congr_ae (ae_of_all _ fun z => norm_mul _ _)
      rw [he, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (integral_nonneg fun _ => norm_nonneg _)
        (integral_nonneg fun _ => norm_nonneg _))]
      calc (∫ u, ‖φ u * ellL μ y u‖ ∂unifP) * ∫ v, ‖φ' v * ellL μ y v‖ ∂unifP
          ≤ (C * ‖ellL1 μ y‖) * (C' * ‖ellL1 μ y‖) :=
            mul_le_mul (integral_norm_mul_ellL_le hint hφm hφ _)
              (integral_norm_mul_ellL_le hint hφm' hφ' _)
              (integral_nonneg fun _ => norm_nonneg _) (mul_nonneg hC (norm_nonneg _))
        _ = C * C' * ‖ellL1 μ y‖ ^ 2 := by ring
  have hpt : ∀ z : ℝ × ℝ, ∫ y, g y z ∂μ = φ z.1 * φ' z.2 * lorenzKernel μ z.1 z.2 :=
    fun z => by
      rw [lorenzKernel, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun y => by simp only [hg]; ring)
  refine ⟨?_, (hint2.integral_prod_right).congr (ae_of_all _ hpt)⟩
  calc ∫ y, intAgainst φ (ellL1 μ y) * intAgainst φ' (ellL1 μ y) ∂μ
      = ∫ y, ∫ z, g y z ∂(unifP.prod unifP) ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        beta_reduce
        rw [intAgainst_ellL1 hint hφm hφ, intAgainst_ellL1 hint hφm' hφ', ← integral_prod_mul]
    _ = ∫ z, ∫ y, g y z ∂μ ∂(unifP.prod unifP) := integral_integral_swap hint2
    _ = _ := integral_congr_ae (ae_of_all _ hpt)

end Kernel

/-! ### The limit laws -/

section Laws

/-- The law of the Lorenz limit in `A(0, 1)` for the law `μ`, through primitives in `C([0, 1])`:
centered Gaussian with `Cov(L(𝕃̄), L'(𝕃̄)) = E[L(Jℓ_X) L'(Jℓ_X)]`, `Jℓ_X` the primitive of
`ℓ_X`, `X ~ μ`. -/
structure IsLorenzLawA (μ : Measure ℝ) (ν : Measure C(unitInterval, ℝ)) : Prop where
  isGaussian : IsGaussian ν
  centered : ∀ L : StrongDual ℝ C(unitInterval, ℝ), ∫ g, L g ∂ν = 0
  cov_dual : ∀ L L' : StrongDual ℝ C(unitInterval, ℝ), cov[fun g => L g, fun g => L' g; ν] =
    ∫ y, L (primL1 (ellL1 μ y)) * L' (primL1 (ellL1 μ y)) ∂μ

variable {μ : Measure ℝ}

/-- **The kernel in `L¹(0, 1)`**: under `E X² < ∞`,
`Cov(ℓ_φ(𝕃), ℓ_{φ'}(𝕃)) = ∬ φ(u) φ'(v) E[ℓ_X(u) ℓ_X(v)] du dv` for bounded measurable
`φ, φ'`. -/
theorem IsLorenzLawL1.cov_kernel [IsProbabilityMeasure μ] {ν : Measure (Lp ℝ 1 unifP)}
    (h : IsLorenzLawL1 μ ν) (h2 : MemLp id 2 μ)
    (φ : ℝ → ℝ) (hφm : Measurable φ) (C : ℝ) (hφ : ∀ u, |φ u| ≤ C)
    (φ' : ℝ → ℝ) (hφm' : Measurable φ') (C' : ℝ) (hφ' : ∀ u, |φ' u| ≤ C') :
    cov[fun f => intAgainst φ f, fun f => intAgainst φ' f; ν] =
      ∫ z, φ z.1 * φ' z.2 * lorenzKernel μ z.1 z.2 ∂(unifP.prod unifP) := by
  rw [h.cov_dual]
  exact (integral_intAgainst_ellL1_mul_eq (h2.integrable one_le_two) h2 hφm hφm' hφ hφ').1

/-- The kernel determines the law in `L¹(0, 1)`: under `E X² < ∞`, a Gaussian measure whose
functionals `ℓ_φ` are centered with covariance `∬ φ φ' E[ℓ_X ℓ_X]` is the Lorenz limit law. -/
theorem IsLorenzLawL1.eq_of_cov [IsProbabilityMeasure μ] {ν : Measure (Lp ℝ 1 unifP)}
    (h : IsLorenzLawL1 μ ν) (h2 : MemLp id 2 μ)
    {ρ : Measure (Lp ℝ 1 unifP)} [IsGaussian ρ]
    (hρ0 : ∀ (φ : ℝ → ℝ), Measurable φ → ∀ C : ℝ, (∀ u, |φ u| ≤ C) →
      ∫ f, intAgainst φ f ∂ρ = 0)
    (hρc : ∀ (φ : ℝ → ℝ), Measurable φ → ∀ C : ℝ, (∀ u, |φ u| ≤ C) →
      ∀ (φ' : ℝ → ℝ), Measurable φ' → ∀ C' : ℝ, (∀ u, |φ' u| ≤ C') →
      cov[fun f => intAgainst φ f, fun f => intAgainst φ' f; ρ] =
        ∫ z, φ z.1 * φ' z.2 * lorenzKernel μ z.1 z.2 ∂(unifP.prod unifP)) :
    ρ = ν := by
  have := h.isGaussian
  refine l1_gaussian_ext (fun φ hφm C hφ => ?_) (fun φ hφm C hφ φ' hφm' C' hφ' => ?_)
  · rw [hρ0 φ hφm C hφ, h.centered]
  · rw [hρc φ hφm C hφ φ' hφm' C' hφ', h.cov_kernel h2 φ hφm C hφ φ' hφm' C' hφ']

/-- The image under `primL1` of the Lorenz limit law in `L¹(0, 1)` is the Lorenz limit law in
`A(0, 1)`. -/
theorem IsLorenzLawL1.map_primL1 {ν : Measure (Lp ℝ 1 unifP)} (h : IsLorenzLawL1 μ ν) :
    IsLorenzLawA μ (ν.map primL1) := by
  have := h.isGaussian
  have hpm : AEMeasurable primL1 ν := primL1.continuous.measurable.aemeasurable
  refine ⟨inferInstance, fun L => ?_, fun L L' => ?_⟩
  · rw [integral_map hpm L.continuous.aestronglyMeasurable]
    exact h.centered (L.comp primL1)
  · rw [covariance_map L.continuous.aestronglyMeasurable L'.continuous.aestronglyMeasurable hpm]
    exact h.cov_dual (L.comp primL1) (L'.comp primL1)

/-- **The kernel in `A(0, 1)`**: under `E X² < ∞`, the primitive `𝕃̄` of the limit has
`Cov(𝕃̄(s), 𝕃̄(t)) = ∬ 1_{[0,s)}(u) 1_{[0,t)}(v) E[ℓ_X(u) ℓ_X(v)] du dv`. -/
theorem IsLorenzLawA.cov_eval [IsProbabilityMeasure μ] {ν : Measure C(unitInterval, ℝ)}
    (h : IsLorenzLawA μ ν) (h2 : MemLp id 2 μ) (s t : unitInterval) :
    cov[fun g => g s, fun g => g t; ν] =
      ∫ z, indIio s z.1 * indIio t z.2 * lorenzKernel μ z.1 z.2 ∂(unifP.prod unifP) := by
  have e := h.cov_dual (ContinuousMap.evalCLM ℝ s) (ContinuousMap.evalCLM ℝ t)
  simp only [ContinuousMap.evalCLM_apply] at e
  rw [e]
  simp_rw [primL1_apply_eq_intAgainst]
  exact (integral_intAgainst_ellL1_mul_eq (h2.integrable one_le_two) h2 (measurable_indIio s)
    (measurable_indIio t) (abs_indIio_le s) (abs_indIio_le t)).1

/-- The kernel determines the law in `A(0, 1)`: under `E X² < ∞`, a Gaussian measure on
`C([0, 1])` whose evaluations are centered with covariance `∬ 1_{[0,s)} 1_{[0,t)} E[ℓ_X ℓ_X]`
is the Lorenz limit law. -/
theorem IsLorenzLawA.eq_of_cov [IsProbabilityMeasure μ] {ν : Measure C(unitInterval, ℝ)}
    (h : IsLorenzLawA μ ν) (h2 : MemLp id 2 μ)
    {ρ : Measure C(unitInterval, ℝ)} [IsGaussian ρ]
    (hρ0 : ∀ s : unitInterval, ∫ g, g s ∂ρ = 0)
    (hρc : ∀ s t : unitInterval, cov[fun g => g s, fun g => g t; ρ] =
      ∫ z, indIio s z.1 * indIio t z.2 * lorenzKernel μ z.1 z.2 ∂(unifP.prod unifP)) :
    ρ = ν := by
  have := h.isGaussian
  refine alex_gaussian_ext (fun s => ?_) (fun s t => ?_)
  · have := h.centered (ContinuousMap.evalCLM ℝ s)
    simp only [ContinuousMap.evalCLM_apply] at this
    rw [hρ0, this]
  · rw [hρc, h.cov_eval h2]

/-- The Lorenz limit law in `A(0, 1)` is unique. -/
theorem IsLorenzLawA.unique {ν₁ ν₂ : Measure C(unitInterval, ℝ)}
    (h₁ : IsLorenzLawA μ ν₁) (h₂ : IsLorenzLawA μ ν₂) : ν₁ = ν₂ := by
  have := h₁.isGaussian
  have := h₂.isGaussian
  refine alex_gaussian_ext (fun s => ?_) (fun s t => ?_)
  · have e₁ := h₁.centered (ContinuousMap.evalCLM ℝ s)
    have e₂ := h₂.centered (ContinuousMap.evalCLM ℝ s)
    simp only [ContinuousMap.evalCLM_apply] at e₁ e₂
    rw [e₁, e₂]
  · have e₁ := h₁.cov_dual (ContinuousMap.evalCLM ℝ s) (ContinuousMap.evalCLM ℝ t)
    have e₂ := h₂.cov_dual (ContinuousMap.evalCLM ℝ s) (ContinuousMap.evalCLM ℝ t)
    simp only [ContinuousMap.evalCLM_apply] at e₁ e₂
    rw [e₁, e₂]

end Laws

/-! ### The limit with its covariance kernel -/

section Process

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} {X : ℕ → Ω → ℝ}

/-- **The Lorenz limit in `L¹(0, 1)`, with its covariance kernel**: for an i.i.d. sample with
law `μ`, `E X ≠ 0` and `E X² < ∞`, `𝕃_n` converges in distribution in `L¹(0, 1)` to the law `ν`
of `IsLorenzLawL1 μ`, which is the only limit law of `𝕃_n`; for bounded measurable `φ, φ'`,
`Cov(ℓ_φ(𝕃), ℓ_{φ'}(𝕃)) = ∬ φ(u) φ'(v) E[ℓ_X(u) ℓ_X(v)] du dv`; and every Gaussian measure with
centered functionals `ℓ_φ` and these covariances is `ν`. -/
theorem lorenz_limit_l1_kernel (hX : IIDSample μ P X) (hμ : ∫ x, x ∂μ ≠ 0)
    (h2 : MemLp id 2 μ) :
    ∃ ν : Measure (Lp ℝ 1 unifP), ∃ _ : IsGaussian ν, IsLorenzLawL1 μ ν ∧
      TendstoInDistribution (fun n ω => lorenzProcL1 μ (fun i => X i ω) n) atTop id
        (fun _ => P) ν ∧
      (∀ ν' : Measure (Lp ℝ 1 unifP), ∀ _ : IsProbabilityMeasure ν',
        TendstoInDistribution (fun n ω => lorenzProcL1 μ (fun i => X i ω) n) atTop id
          (fun _ => P) ν' → ν' = ν) ∧
      (∀ (φ : ℝ → ℝ), Measurable φ → ∀ C : ℝ, (∀ u, |φ u| ≤ C) →
        ∀ (φ' : ℝ → ℝ), Measurable φ' → ∀ C' : ℝ, (∀ u, |φ' u| ≤ C') →
        cov[fun f => intAgainst φ f, fun f => intAgainst φ' f; ν] =
          ∫ z, φ z.1 * φ' z.2 * lorenzKernel μ z.1 z.2 ∂(unifP.prod unifP)) ∧
      ∀ ρ : Measure (Lp ℝ 1 unifP), IsGaussian ρ →
        (∀ (φ : ℝ → ℝ), Measurable φ → ∀ C : ℝ, (∀ u, |φ u| ≤ C) →
          ∫ f, intAgainst φ f ∂ρ = 0) →
        (∀ (φ : ℝ → ℝ), Measurable φ → ∀ C : ℝ, (∀ u, |φ u| ≤ C) →
          ∀ (φ' : ℝ → ℝ), Measurable φ' → ∀ C' : ℝ, (∀ u, |φ' u| ≤ C') →
          cov[fun f => intAgainst φ f, fun f => intAgainst φ' f; ρ] =
            ∫ z, φ z.1 * φ' z.2 * lorenzKernel μ z.1 z.2 ∂(unifP.prod unifP)) →
        ρ = ν := by
  have := hX.isProbabilityMeasure
  obtain ⟨⟨ν, hG, hlaw, hconv⟩, hall⟩ := lorenz_limit_l1 hX hμ h2
  refine ⟨ν, hG, hlaw, hconv, fun ν' _ h' => (hall ν' inferInstance h').unique hlaw,
    hlaw.cov_kernel h2, fun ρ hρG h0 hc => ?_⟩
  have := hρG
  exact hlaw.eq_of_cov h2 h0 hc

/-- **The Lorenz limit in `A(0, 1)`, with its covariance kernel**: for an i.i.d. sample with law
`μ`, `E X ≠ 0` and `E X² < ∞`, the primitives `𝕃̄_n = J𝕃_n` converge in distribution in `C([0, 1])`
to the law `ν` of `IsLorenzLawA μ` (the image of the `L¹` limit under `primL1`), which is the only
limit law; `Cov(𝕃̄(s), 𝕃̄(t)) = ∬ 1_{[0,s)}(u) 1_{[0,t)}(v) E[ℓ_X(u) ℓ_X(v)] du dv`; and every
Gaussian measure with centered evaluations and these covariances is `ν`. -/
theorem lorenz_limit_alex_kernel (hX : IIDSample μ P X) (hμ : ∫ x, x ∂μ ≠ 0)
    (h2 : MemLp id 2 μ) :
    ∃ ν : Measure C(unitInterval, ℝ), ∃ _ : IsGaussian ν, IsLorenzLawA μ ν ∧
      TendstoInDistribution (fun n ω => primL1 (lorenzProcL1 μ (fun i => X i ω) n)) atTop id
        (fun _ => P) ν ∧
      (∀ ν' : Measure C(unitInterval, ℝ), ∀ _ : IsProbabilityMeasure ν',
        TendstoInDistribution (fun n ω => primL1 (lorenzProcL1 μ (fun i => X i ω) n)) atTop id
          (fun _ => P) ν' → ν' = ν) ∧
      (∀ s t : unitInterval, cov[fun g => g s, fun g => g t; ν] =
        ∫ z, indIio s z.1 * indIio t z.2 * lorenzKernel μ z.1 z.2 ∂(unifP.prod unifP)) ∧
      ∀ ρ : Measure C(unitInterval, ℝ), IsGaussian ρ → (∀ s : unitInterval, ∫ g, g s ∂ρ = 0) →
        (∀ s t : unitInterval, cov[fun g => g s, fun g => g t; ρ] =
          ∫ z, indIio s z.1 * indIio t z.2 * lorenzKernel μ z.1 z.2 ∂(unifP.prod unifP)) →
        ρ = ν := by
  have := hX.isProbabilityMeasure
  obtain ⟨⟨ν, hG, hlaw, hconv⟩, -⟩ := lorenz_limit_l1 hX hμ h2
  have hA := hlaw.map_primL1
  have hconvA : TendstoInDistribution (fun n ω => primL1 (lorenzProcL1 μ (fun i => X i ω) n))
      atTop id (fun _ => P) (ν.map primL1) := by
    have h := Core.tendstoInDistribution_map_id (hconv.continuous_comp primL1.continuous)
    rwa [Function.comp_id] at h
  refine ⟨ν.map primL1, inferInstance, hA, hconvA, fun ν' _ h' => ?_, hA.cov_eval h2,
    fun ρ hρG h0 hc => ?_⟩
  · have e := tendsto_nhds_unique h'.tendsto hconvA.tendsto
    simpa [Measure.map_id] using congrArg Subtype.val e
  · have := hρG
    exact hA.eq_of_cov h2 h0 hc

end Process

end QuantileProcess.IntegratedQuantile
