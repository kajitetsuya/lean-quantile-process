/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.TailsExact
import QuantileProcess.IntegratedQuantile.AlexiewiczNotL1
import QuantileProcess.IntegratedQuantile.TailsL1Marginal
import QuantileProcess.IntegratedQuantile.BootstrapIntegral
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.CovarianceBilinDual

/-!
# The limit and its covariance kernel

Let `μ` be a law with cdf `F` and quantile function `Q`, satisfying (W) and `E[K(X_1)²] < ∞`,
and let `B` be `L¹(0, 1)` or `A(0, 1)` (represented by primitives in `C([0, 1])`). If
`J_u𝓠_n ⇝ ν` in `B`, then `ν` is a centered Gaussian law with
`Cov(ℓ₁(𝕎), ℓ₂(𝕎)) = E[ℓ₁(ψ_{X_1}) ℓ₂(ψ_{X_1})]` for all continuous linear `ℓ₁, ℓ₂`, and, for
`ℓ_φ(f) = ∫_0^1 φ f` with bounded measurable `φ` (on `L¹(0, 1)`) and for `ℓ_s(f) = ∫_0^s f`,
the evaluation of the primitive at `s` (on `A(0, 1)`, `φ = 1_{[0, s)}`),
`Cov(ℓ_{φ₁}(𝕎), ℓ_{φ₂}(𝕎)) = ∬ φ₁(u) φ₂(v) κ(u, v) du dv`,
`κ(u, v) = Cov(X_1 ∧ Q(u), X_1 ∧ Q(v))` (`limKernel`).

`‖R_n‖_{L¹} → 0` in probability is not an assumption: under (W) and `E[K(X_1)²] < ∞` it holds
by `tendstoInMeasure_iqProcL1_sub_linL1_of_C3`, through (R3), which `E[K(X_1)²] < ∞` implies.
No finite mean is assumed.

* `tendstoInDistribution_dual_iqProcL1`: for every continuous linear `Λ` on `L¹(0, 1)`,
  `Λ(J_u𝓠_n) ⇝ N(0, Var Λ(ψ_{X_1}))` (classical CLT and Slutsky's lemma).
* `limit_kernel_l1`, `limit_kernel_alex`: the limit for `B = L¹(0, 1)` and `B = A(0, 1)`, stated
  through `IsKernelLawL1`, `IsKernelLawA`.
* Uniqueness: `l1_gaussian_ext` (two Gaussian laws on `L¹(0, 1)` with the same means and
  covariances on the functionals `ℓ_φ` are equal), `alex_gaussian_ext` (the same on
  `C([0, 1])` for the evaluations `g ↦ g(s)`), and `IsKernelLawL1.unique`,
  `IsKernelLawA.unique`, `IsKernelLawL1.eq_of_cov`, `IsKernelLawA.eq_of_cov`: the kernel `κ`
  determines the limit law. The generic step is `ext_of_map_span`: two finite measures on a
  separable Banach space agreeing on the laws of all functionals in the span of a
  point-separating family are equal.
* Strengthened corollaries: `primitive_l1_kernel`, `alexiewicz_exact_limit_kernel`,
  `finite_mean_exact_limits_kernel`, `alexiewicz_not_l1_kernel`; each keeps the hypotheses of
  the theorem it strengthens.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal NNReal

attribute [local instance] Core.fact_one_ne_top

/-! ### Gaussian measures through their marginals -/

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Mean and variance of `L` under `ν` from a Gaussian marginal. -/
theorem moments_of_map_eq_gaussianReal {ν : Measure E} (L : StrongDual ℝ E) {m : ℝ} {v : ℝ≥0}
    (h : ν.map L = gaussianReal m v) :
    ∫ f, L f ∂ν = m ∧ Var[fun f => L f; ν] = v ∧ MemLp (fun f => L f) 2 ν := by
  have hL : Measurable L := L.continuous.measurable
  refine ⟨?_, ?_, ?_⟩
  · rw [← integral_map (f := fun y => y) hL.aemeasurable aestronglyMeasurable_id, h,
      integral_id_gaussianReal]
  · have := variance_map (X := id) aemeasurable_id hL.aemeasurable (μ := ν)
    rw [h, variance_id_gaussianReal] at this
    exact this.symm
  · have : MemLp id 2 (ν.map L) := by rw [h]; exact memLp_id_gaussianReal 2
    exact this.comp_of_map hL.aemeasurable

/-- If every marginal of `ν` is `N(0, Var L(Y))` for a random element `Y` whose functionals are
centered and square integrable, then `ν` is a centered Gaussian law with
`Cov(L, L') = E[L(Y) L'(Y)]` (polarization). -/
theorem isGaussian_cov_of_marginals {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {ν : Measure E} [IsProbabilityMeasure ν] (Y : Ω' → E)
    (hY : ∀ L : StrongDual ℝ E, MemLp (fun ω => L (Y ω)) 2 Q ∧ ∫ ω, L (Y ω) ∂Q = 0)
    (hmarg : ∀ L : StrongDual ℝ E,
      ν.map L = gaussianReal 0 (Var[fun ω => L (Y ω); Q]).toNNReal) :
    IsGaussian ν ∧ (∀ L : StrongDual ℝ E, ∫ f, L f ∂ν = 0) ∧
      ∀ L L' : StrongDual ℝ E,
        cov[fun f => L f, fun f => L' f; ν] = ∫ ω, L (Y ω) * L' (Y ω) ∂Q := by
  refine ⟨isGaussian_of_map_eq_gaussianReal fun L => ⟨_, _, hmarg L⟩,
    fun L => (moments_of_map_eq_gaussianReal L (hmarg L)).1, fun L L' => ?_⟩
  obtain ⟨-, e1, h1⟩ := moments_of_map_eq_gaussianReal L (hmarg L)
  obtain ⟨-, e2, h2⟩ := moments_of_map_eq_gaussianReal L' (hmarg L')
  obtain ⟨-, e3, -⟩ := moments_of_map_eq_gaussianReal (L + L') (hmarg (L + L'))
  obtain ⟨a2, a0⟩ := hY L
  obtain ⟨b2, b0⟩ := hY L'
  simp only [add_apply] at e3
  rw [variance_fun_add h1 h2, e1, e2] at e3
  have hv : Var[fun ω => L (Y ω) + L' (Y ω); Q] = Var[fun ω => L (Y ω); Q] +
      2 * ∫ ω, L (Y ω) * L' (Y ω) ∂Q + Var[fun ω => L' (Y ω); Q] := by
    rw [variance_fun_add a2 b2, covariance_eq_sub a2 b2]
    simp only [Pi.mul_apply, a0, b0, mul_zero, sub_zero]
  rw [Real.coe_toNNReal _ (variance_nonneg _ _), Real.coe_toNNReal _ (variance_nonneg _ _),
    Real.coe_toNNReal _ (variance_nonneg _ _), hv] at e3
  linarith

variable [CompleteSpace E] [SecondCountableTopology E]

/-- Two finite measures on a separable Banach space whose marginals agree on the span of a
point-separating family of continuous linear functionals are equal. -/
theorem ext_of_map_span (s : Set (StrongDual ℝ E))
    (hs : ∀ v : E, v ≠ 0 → ∃ w ∈ s, w v ≠ 0) {μ ν : Measure E} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : ∀ w ∈ Submodule.span ℝ s, μ.map w = ν.map w) : μ = ν := by
  let B : E →ₗ[ℝ] (Submodule.span ℝ s) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun v (w : Submodule.span ℝ s) => (w : StrongDual ℝ E) v)
      (fun v₁ v₂ w => map_add _ v₁ v₂) (fun c v w => map_smul _ c v)
      (fun v w₁ w₂ => by simp) (fun c w v => by simp)
  have hB : Continuous fun p : E × (Submodule.span ℝ s) => B p.1 p.2 :=
    isBoundedBilinearMap_apply.continuous.comp
      ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)
  refine ext_of_integral_char_eq (W := Submodule.span ℝ s) (L := B) Real.continuous_probChar
    Real.probChar_ne_one ?_ hB ?_
  · intro v hv h0
    obtain ⟨w, hw, hwv⟩ := hs v hv
    exact hwv (LinearMap.congr_fun h0 ⟨w, Submodule.subset_span hw⟩)
  · intro w
    change charFunDual μ (w : StrongDual ℝ E) = charFunDual ν (w : StrongDual ℝ E)
    rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one, h w w.2]

/-- Two Gaussian measures on a separable Banach space with the same means and covariances on a
point-separating family of continuous linear functionals are equal. -/
theorem gaussian_ext_of_span (s : Set (StrongDual ℝ E))
    (hs : ∀ v : E, v ≠ 0 → ∃ w ∈ s, w v ≠ 0) {μ ν : Measure E} [IsGaussian μ] [IsGaussian ν]
    (hm : ∀ w ∈ s, ∫ x, w x ∂μ = ∫ x, w x ∂ν)
    (hc : ∀ w ∈ s, ∀ w' ∈ s,
      cov[fun x => w x, fun x => w' x; μ] = cov[fun x => w x, fun x => w' x; ν]) :
    μ = ν := by
  have hmean : ∀ w ∈ Submodule.span ℝ s, w (∫ x, x ∂μ) = w (∫ x, x ∂ν) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      rw [← IsGaussian.integral_dual, ← IsGaussian.integral_dual]
      exact hm w hw
    | zero => simp
    | add w₁ w₂ _ _ h₁ h₂ => simp only [add_apply, h₁, h₂]
    | smul c w _ h => simp only [smul_apply, h]
  have hcμ : ∀ w w' : StrongDual ℝ E,
      covarianceBilinDual μ w w' = cov[fun x => w x, fun x => w' x; μ] := fun w w' =>
    covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id w w'
  have hcν : ∀ w w' : StrongDual ℝ E,
      covarianceBilinDual ν w w' = cov[fun x => w x, fun x => w' x; ν] := fun w w' =>
    covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id w w'
  have h1 : ∀ w' ∈ s, ∀ w ∈ Submodule.span ℝ s,
      covarianceBilinDual μ w w' = covarianceBilinDual ν w w' := by
    intro w' hw' w hw
    induction hw using Submodule.span_induction with
    | mem w hw => rw [hcμ, hcν]; exact hc w hw w' hw'
    | zero => simp
    | add w₁ w₂ _ _ h₁ h₂ => simp only [map_add, add_apply, h₁, h₂]
    | smul c w _ h => simp only [map_smul, smul_apply, h]
  have h2 : ∀ w ∈ Submodule.span ℝ s, ∀ w' ∈ Submodule.span ℝ s,
      covarianceBilinDual μ w w' = covarianceBilinDual ν w w' := by
    intro w hw w' hw'
    induction hw' using Submodule.span_induction with
    | mem w' hw' => exact h1 w' hw' w hw
    | zero => simp
    | add w₁ w₂ _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | smul c w' _ h => simp only [map_smul, h]
  refine ext_of_map_span s hs fun w hw => ?_
  rw [IsGaussian.map_eq_gaussianReal, IsGaussian.map_eq_gaussianReal, IsGaussian.integral_dual,
    IsGaussian.integral_dual (μ := ν), hmean w hw,
    ← covarianceBilinDual_self_eq_variance IsGaussian.memLp_two_id,
    ← covarianceBilinDual_self_eq_variance IsGaussian.memLp_two_id, h2 w hw w hw]

end Generic

/-! ### Uniqueness in `A(0, 1)` and in `L¹(0, 1)` -/

/-- **Uniqueness in `A(0, 1)`.** Two Gaussian measures on `C([0, 1])` with the same means and
covariances of the evaluations `g ↦ g(s)` (in `A(0, 1)`: `ℓ_s(f) = ∫_0^s f`) are equal. -/
theorem alex_gaussian_ext {μ ν : Measure C(unitInterval, ℝ)} [IsGaussian μ] [IsGaussian ν]
    (hm : ∀ s : unitInterval, ∫ g, g s ∂μ = ∫ g, g s ∂ν)
    (hc : ∀ s t : unitInterval,
      cov[fun g => g s, fun g => g t; μ] = cov[fun g => g s, fun g => g t; ν]) :
    μ = ν := by
  refine gaussian_ext_of_span
    (Set.range fun s : unitInterval =>
      (ContinuousMap.evalCLM ℝ s : StrongDual ℝ C(unitInterval, ℝ))) ?_ ?_ ?_
  · intro g hg
    obtain ⟨s, hs⟩ : ∃ s, g s ≠ 0 := by
      by_contra h
      exact hg (ContinuousMap.ext fun s => not_not.mp fun hs => h ⟨s, hs⟩)
    exact ⟨_, ⟨s, rfl⟩, by simpa using hs⟩
  · rintro _ ⟨s, rfl⟩
    simpa using hm s
  · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
    simpa using hc s t

/-- The functionals `ℓ_φ` separate the points of `L¹(0, 1)`: for `f ≠ 0`, take `φ = sign f`. -/
theorem exists_intAgainst_ne_zero (f : Lp ℝ 1 unifP) (hf : f ≠ 0) :
    ∃ φ : ℝ → ℝ, Measurable φ ∧ (∃ C, ∀ u, |φ u| ≤ C) ∧ intAgainst φ f ≠ 0 := by
  have hae := Lp.aestronglyMeasurable f
  set g := hae.mk (f : ℝ → ℝ) with hgdef
  have hgm : Measurable g := hae.stronglyMeasurable_mk.measurable
  have hfg : (f : ℝ → ℝ) =ᵐ[unifP] g := hae.ae_eq_mk
  let φ : ℝ → ℝ := fun u => if 0 ≤ g u then 1 else -1
  have hφm : Measurable φ :=
    Measurable.ite (measurableSet_le measurable_const hgm) measurable_const measurable_const
  have hφ : ∀ u, |φ u| ≤ 1 := fun u => by
    simp only [φ]
    split_ifs <;> simp
  refine ⟨φ, hφm, ⟨1, hφ⟩, ?_⟩
  have e : intAgainst φ f = ‖f‖ := by
    rw [intAgainst_apply hφm hφ, L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [hfg] with u hu
    simp only [φ, hu, Real.norm_eq_abs]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.mp h)]
      ring
  rw [e]
  exact norm_ne_zero_iff.mpr hf

/-- **Uniqueness in `L¹(0, 1)`.** Two Gaussian measures on `L¹(0, 1)` with the same means and
covariances of the functionals `ℓ_φ(f) = ∫_0^1 φ f`, `φ` bounded measurable, are equal. -/
theorem l1_gaussian_ext {μ ν : Measure (Lp ℝ 1 unifP)} [IsGaussian μ] [IsGaussian ν]
    (hm : ∀ φ : ℝ → ℝ, Measurable φ → ∀ C : ℝ, (∀ u, |φ u| ≤ C) →
      ∫ f, intAgainst φ f ∂μ = ∫ f, intAgainst φ f ∂ν)
    (hc : ∀ φ : ℝ → ℝ, Measurable φ → ∀ C : ℝ, (∀ u, |φ u| ≤ C) →
      ∀ φ' : ℝ → ℝ, Measurable φ' → ∀ C' : ℝ, (∀ u, |φ' u| ≤ C') →
      cov[fun f => intAgainst φ f, fun f => intAgainst φ' f; μ] =
        cov[fun f => intAgainst φ f, fun f => intAgainst φ' f; ν]) :
    μ = ν := by
  refine gaussian_ext_of_span
    {L | ∃ φ : ℝ → ℝ, Measurable φ ∧ (∃ C, ∀ u, |φ u| ≤ C) ∧ L = intAgainst φ} ?_ ?_ ?_
  · intro f hf
    obtain ⟨φ, hφm, hC, h⟩ := exists_intAgainst_ne_zero f hf
    exact ⟨_, ⟨φ, hφm, hC, rfl⟩, h⟩
  · rintro _ ⟨φ, hφm, ⟨C, hφ⟩, rfl⟩
    exact hm φ hφm C hφ
  · rintro _ ⟨φ, hφm, ⟨C, hφ⟩, rfl⟩ _ ⟨φ', hφm', ⟨C', hφ'⟩, rfl⟩
    exact hc φ hφm C hφ φ' hφm' C' hφ'

/-! ### The kernel -/

/-- `1_{[0, s)}` (on `(0, 1)`, `ℓ_s(f) = ∫_0^s f = ∫_0^1 1_{[0,s)} f`). -/
noncomputable def indIio (s : ℝ) : ℝ → ℝ := (Iio s).indicator fun _ => 1

theorem measurable_indIio (s : ℝ) : Measurable (indIio s) :=
  measurable_const.indicator measurableSet_Iio

theorem abs_indIio_le (s u : ℝ) : |indIio s u| ≤ 1 := by
  unfold indIio
  by_cases h : u ∈ Iio s <;> simp [h]

/-- The primitive at `s` is `ℓ_φ` with `φ = 1_{[0, s)}`. -/
theorem primL1_apply_eq_intAgainst (f : Lp ℝ 1 unifP) (s : unitInterval) :
    primL1 f s = intAgainst (indIio s) f := by
  rw [primL1_apply, intAgainst_apply (measurable_indIio s) (abs_indIio_le s)]
  have e1 : (fun u => indIio s u * f u) = (Iio (s : ℝ)).indicator (fun u => f u) := by
    funext u
    unfold indIio
    by_cases h : u ∈ Iio (s : ℝ) <;> simp [h]
  have e2 : Iio (s : ℝ) ∩ Ioo 0 1 = Ioo 0 (s : ℝ) := by
    ext u
    simp only [mem_inter_iff, mem_Iio, mem_Ioo]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1, h2.trans_le s.2.2⟩
  rw [e1, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, e2]

section Kernel

/-- The covariance kernel `κ(u, v) = Cov(X_1 ∧ Q(u), X_1 ∧ Q(v))` for `X_1 ~ μ`. -/
noncomputable def limKernel (μ : Measure ℝ) (u v : ℝ) : ℝ :=
  cov[fun y => min y (quantileFn (cdf μ) u), fun y => min y (quantileFn (cdf μ) v); μ]

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- `κ(u, v) = E[ψ_{X_1}(u) ψ_{X_1}(v)]` for `u, v ∈ (0, 1)`. -/
theorem limKernel_eq_integral {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    limKernel μ u v = ∫ y, psiL μ y u * psiL μ y v ∂μ := by
  simp only [limKernel, covariance, psiL_of_mem (μ := μ) hu, psiL_of_mem (μ := μ) hv]

/-- The law form of `E[K(X_1)²] < ∞`. -/
theorem memLp_intSurvivalFn_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₀ : Ω → ℝ} (hm : Measurable X₀) (hlaw : P.map X₀ = μ)
    (hK : MemLp (fun ω => intSurvivalFn (cdf μ) (X₀ ω)) 2 P) :
    MemLp (intSurvivalFn (cdf μ)) 2 μ := by
  have h := (memLp_map_measure_iff (μ := P) (g := intSurvivalFn (cdf μ))
    (isCDF_cdf μ).continuous_intSurvivalFn.aestronglyMeasurable hm.aemeasurable).mpr hK
  rwa [hlaw] at h

/-- `E‖ψ_{X₀}‖²_{L¹} < ∞` under (W) whenever `E[K(X₀)²] < ∞`. -/
theorem memLp_psiL1_comp {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → ℝ}
    (hm : Measurable X₀) (hW : CondW μ)
    (hK : MemLp (fun ω => intSurvivalFn (cdf μ) (X₀ ω)) 2 P) :
    MemLp (fun ω => psiL1 μ (X₀ ω)) 2 P := by
  obtain ⟨hc, -, -, hb⟩ := psiL1_props hW
  exact memLp_two_of_norm_le (hc.comp_aestronglyMeasurable hm.aestronglyMeasurable) hK _
    fun ω => hb (X₀ ω)

/-- `Λ(ψ_{X_1})` is square integrable and centered for every continuous linear `Λ`, for
`X_1 = X₀` with law `μ`. -/
theorem memLp_dual_psiL1_comp {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → ℝ} (hm : Measurable X₀) (hlaw : P.map X₀ = μ) (hW : CondW μ)
    (hK : MemLp (fun ω => intSurvivalFn (cdf μ) (X₀ ω)) 2 P) (Λ : StrongDual ℝ (Lp ℝ 1 unifP)) :
    MemLp (fun ω => Λ (psiL1 μ (X₀ ω))) 2 P ∧ ∫ ω, Λ (psiL1 μ (X₀ ω)) ∂P = 0 := by
  obtain ⟨hc, hi, h0, -⟩ := psiL1_props hW
  refine ⟨Λ.comp_memLp' (memLp_psiL1_comp hm hW hK), ?_⟩
  have h := integral_map (μ := P) (f := fun y => Λ (psiL1 μ y)) hm.aemeasurable
    (Λ.continuous.comp hc).aestronglyMeasurable
  rw [hlaw] at h
  rw [← h, Λ.integral_comp_comm hi, h0, map_zero]

/-- The law form of `memLp_dual_psiL1_comp`. -/
theorem memLp_dual_psiL1 (hW : CondW μ) (hK : MemLp (intSurvivalFn (cdf μ)) 2 μ)
    (Λ : StrongDual ℝ (Lp ℝ 1 unifP)) :
    MemLp (fun y => Λ (psiL1 μ y)) 2 μ ∧ ∫ y, Λ (psiL1 μ y) ∂μ = 0 :=
  memLp_dual_psiL1_comp (P := μ) measurable_id Measure.map_id hW hK Λ

theorem intAgainst_psiL1 (hW : CondW μ) {φ : ℝ → ℝ} (hφm : Measurable φ) {C : ℝ}
    (hφ : ∀ u, |φ u| ≤ C) (x : ℝ) :
    intAgainst φ (psiL1 μ x) = ∫ u, φ u * psiL μ x u ∂unifP := by
  rw [intAgainst_apply hφm hφ]
  have h : (psiL1 μ x : ℝ → ℝ) =ᵐ[unifP] psiL μ x := coeFn_psiL1 hW x
  exact integral_congr_ae (h.mono fun u hu => by simp only [hu])

theorem integral_norm_mul_psiL_le (hW : CondW μ) {φ : ℝ → ℝ} (hφm : Measurable φ) {C : ℝ}
    (hφ : ∀ u, |φ u| ≤ C) (x : ℝ) :
    ∫ u, ‖φ u * psiL μ x u‖ ∂unifP ≤ C * ‖psiL1 μ x‖ := by
  have hi : Integrable (psiL μ x) unifP := memLp_one_iff_integrable.mp (memLp_psiL hW x)
  have h : (psiL1 μ x : ℝ → ℝ) =ᵐ[unifP] psiL μ x := coeFn_psiL1 hW x
  rw [L1.norm_eq_integral_norm, ← integral_const_mul]
  calc ∫ u, ‖φ u * psiL μ x u‖ ∂unifP ≤ ∫ u, C * ‖psiL μ x u‖ ∂unifP :=
        integral_mono (hi.bdd_mul hφm.aestronglyMeasurable
          (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hφ u)).norm
          (hi.norm.const_mul C) fun u => by
            rw [norm_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hφ u) (norm_nonneg _)
    _ = ∫ u, C * ‖psiL1 μ x u‖ ∂unifP :=
        integral_congr_ae (h.mono fun u hu => by simp only [hu])

/-- **Fubini**: `E[ℓ_φ(ψ_{X_1}) ℓ_{φ'}(ψ_{X_1})] = ∬ φ(u) φ'(v) κ(u, v) du dv`, the integrand
being integrable on `(0, 1)²`. -/
theorem integral_intAgainst_psiL1_mul_eq (hW : CondW μ) (hK : MemLp (intSurvivalFn (cdf μ)) 2 μ)
    {φ φ' : ℝ → ℝ} (hφm : Measurable φ) (hφm' : Measurable φ') {C C' : ℝ}
    (hφ : ∀ u, |φ u| ≤ C) (hφ' : ∀ u, |φ' u| ≤ C') :
    ∫ y, intAgainst φ (psiL1 μ y) * intAgainst φ' (psiL1 μ y) ∂μ =
        ∫ z, φ z.1 * φ' z.2 * limKernel μ z.1 z.2 ∂(unifP.prod unifP) ∧
      Integrable (fun z => φ z.1 * φ' z.2 * limKernel μ z.1 z.2) (unifP.prod unifP) := by
  set g : ℝ → ℝ × ℝ → ℝ := fun y z =>
    φ z.1 * psiL μ y z.1 * (φ' z.2 * psiL μ y z.2) with hg
  have hψ := measurable_uncurry_psiL μ
  have hgm : Measurable (Function.uncurry g) := by
    have h1 : Measurable fun p : ℝ × (ℝ × ℝ) => psiL μ p.1 p.2.1 :=
      hψ.comp (measurable_fst.prodMk measurable_snd.fst)
    have h2 : Measurable fun p : ℝ × (ℝ × ℝ) => psiL μ p.1 p.2.2 :=
      hψ.comp (measurable_fst.prodMk measurable_snd.snd)
    exact ((hφm.comp measurable_snd.fst).mul h1).mul ((hφm'.comp measurable_snd.snd).mul h2)
  have hC : 0 ≤ C := (abs_nonneg _).trans (hφ 0)
  have hi : ∀ x, Integrable (psiL μ x) unifP := fun x =>
    memLp_one_iff_integrable.mp (memLp_psiL hW x)
  have hsq : Integrable (fun y => C * C' * ‖psiL1 μ y‖ ^ 2) μ :=
    ((memLp_psiL1_comp (P := μ) measurable_id hW hK).norm.integrable_sq).const_mul _
  have hint : Integrable (Function.uncurry g) (μ.prod (unifP.prod unifP)) := by
    rw [integrable_prod_iff hgm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun y => ?_, ?_⟩
    · exact (hi y).bdd_mul hφm.aestronglyMeasurable
        (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hφ u) |>.mul_prod
        ((hi y).bdd_mul hφm'.aestronglyMeasurable
          (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hφ' u))
    · refine hsq.mono' (hgm.norm.stronglyMeasurable.integral_prod_right'
        (ν := unifP.prod unifP)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
      have he : ∫ z, ‖Function.uncurry g (y, z)‖ ∂(unifP.prod unifP) =
          (∫ u, ‖φ u * psiL μ y u‖ ∂unifP) * ∫ v, ‖φ' v * psiL μ y v‖ ∂unifP := by
        rw [← integral_prod_mul]
        exact integral_congr_ae (ae_of_all _ fun z => norm_mul _ _)
      rw [he, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (integral_nonneg fun _ => norm_nonneg _)
        (integral_nonneg fun _ => norm_nonneg _))]
      calc (∫ u, ‖φ u * psiL μ y u‖ ∂unifP) * ∫ v, ‖φ' v * psiL μ y v‖ ∂unifP
          ≤ (C * ‖psiL1 μ y‖) * (C' * ‖psiL1 μ y‖) :=
            mul_le_mul (integral_norm_mul_psiL_le hW hφm hφ _)
              (integral_norm_mul_psiL_le hW hφm' hφ' _)
              (integral_nonneg fun _ => norm_nonneg _) (mul_nonneg hC (norm_nonneg _))
        _ = C * C' * ‖psiL1 μ y‖ ^ 2 := by ring
  have hpt : ∀ z : ℝ × ℝ, ∫ y, g y z ∂μ =
      φ z.1 * φ' z.2 * ∫ y, psiL μ y z.1 * psiL μ y z.2 ∂μ := fun z => by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y => by simp only [hg]; ring)
  have hae : ∀ᵐ z ∂(unifP.prod unifP), ∫ y, g y z ∂μ = φ z.1 * φ' z.2 * limKernel μ z.1 z.2 := by
    filter_upwards [ae_mem_Ioo_prod] with z hz
    rw [hpt z, limKernel_eq_integral hz.1 hz.2]
  refine ⟨?_, (hint.integral_prod_right).congr hae⟩
  calc ∫ y, intAgainst φ (psiL1 μ y) * intAgainst φ' (psiL1 μ y) ∂μ
      = ∫ y, ∫ z, g y z ∂(unifP.prod unifP) ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        beta_reduce
        rw [intAgainst_psiL1 hW hφm hφ, intAgainst_psiL1 hW hφm' hφ', ← integral_prod_mul]
    _ = ∫ z, ∫ y, g y z ∂μ ∂(unifP.prod unifP) := integral_integral_swap hint
    _ = _ := integral_congr_ae hae

/-- `κ` is integrable on `(0, 1)²` under (W) and `E[K(X_1)²] < ∞`. -/
theorem integrable_limKernel (hW : CondW μ) (hK : MemLp (intSurvivalFn (cdf μ)) 2 μ) :
    Integrable (fun z : ℝ × ℝ => limKernel μ z.1 z.2) (unifP.prod unifP) := by
  have h1 : ∀ u : ℝ, |(fun _ : ℝ => (1 : ℝ)) u| ≤ 1 := fun u => by simp
  have := (integral_intAgainst_psiL1_mul_eq hW hK measurable_const measurable_const h1 h1).2
  simpa using this

end Kernel

/-! ### The limit laws -/

section Laws

/-- The limit in `L¹(0, 1)` for the law `μ`: `ν` is centered Gaussian with
`Cov(L(𝕎), L'(𝕎)) = E[L(ψ_{X_1}) L'(ψ_{X_1})]` and
`Cov(ℓ_φ(𝕎), ℓ_{φ'}(𝕎)) = ∬ φ(u) φ'(v) κ(u, v) du dv`. -/
structure IsKernelLawL1 (μ : Measure ℝ) (ν : Measure (Lp ℝ 1 unifP)) : Prop where
  isGaussian : IsGaussian ν
  centered : ∀ L : StrongDual ℝ (Lp ℝ 1 unifP), ∫ f, L f ∂ν = 0
  cov_dual : ∀ L L' : StrongDual ℝ (Lp ℝ 1 unifP), cov[fun f => L f, fun f => L' f; ν] =
    ∫ y, L (psiL1 μ y) * L' (psiL1 μ y) ∂μ
  cov_kernel : ∀ φ : ℝ → ℝ, Measurable φ → ∀ C : ℝ, (∀ u, |φ u| ≤ C) →
    ∀ φ' : ℝ → ℝ, Measurable φ' → ∀ C' : ℝ, (∀ u, |φ' u| ≤ C') →
    cov[fun f => intAgainst φ f, fun f => intAgainst φ' f; ν] =
      ∫ z, φ z.1 * φ' z.2 * limKernel μ z.1 z.2 ∂(unifP.prod unifP)

/-- The limit in `A(0, 1)` for the law `μ`, through primitives in `C([0, 1])`: `ν` is centered
Gaussian with `Cov(L(𝕎), L'(𝕎)) = E[L(Jψ_{X_1}) L'(Jψ_{X_1})]` and, for the evaluations
`ℓ_s(f) = ∫_0^s f`, `Cov(ℓ_s(𝕎), ℓ_t(𝕎)) = ∬ 1_{[0,s)}(u) 1_{[0,t)}(v) κ(u, v) du dv`. -/
structure IsKernelLawA (μ : Measure ℝ) (ν : Measure C(unitInterval, ℝ)) : Prop where
  isGaussian : IsGaussian ν
  centered : ∀ L : StrongDual ℝ C(unitInterval, ℝ), ∫ g, L g ∂ν = 0
  cov_dual : ∀ L L' : StrongDual ℝ C(unitInterval, ℝ), cov[fun g => L g, fun g => L' g; ν] =
    ∫ y, L (primL1 (psiL1 μ y)) * L' (primL1 (psiL1 μ y)) ∂μ
  cov_eval : ∀ s t : unitInterval, cov[fun g => g s, fun g => g t; ν] =
    ∫ z, indIio s z.1 * indIio t z.2 * limKernel μ z.1 z.2 ∂(unifP.prod unifP)

variable {μ : Measure ℝ}

/-- The kernel determines the law in `L¹(0, 1)`: a Gaussian measure whose functionals `ℓ_φ` are
centered with covariance `∬ φ φ' κ` is the law of the limit. -/
theorem IsKernelLawL1.eq_of_cov {ν : Measure (Lp ℝ 1 unifP)} (h : IsKernelLawL1 μ ν)
    {ρ : Measure (Lp ℝ 1 unifP)} [IsGaussian ρ]
    (hρ0 : ∀ φ : ℝ → ℝ, Measurable φ → ∀ C : ℝ, (∀ u, |φ u| ≤ C) →
      ∫ f, intAgainst φ f ∂ρ = 0)
    (hρc : ∀ φ : ℝ → ℝ, Measurable φ → ∀ C : ℝ, (∀ u, |φ u| ≤ C) →
      ∀ φ' : ℝ → ℝ, Measurable φ' → ∀ C' : ℝ, (∀ u, |φ' u| ≤ C') →
      cov[fun f => intAgainst φ f, fun f => intAgainst φ' f; ρ] =
        ∫ z, φ z.1 * φ' z.2 * limKernel μ z.1 z.2 ∂(unifP.prod unifP)) :
    ρ = ν := by
  have := h.isGaussian
  refine l1_gaussian_ext (fun φ hφm C hφ => ?_) (fun φ hφm C hφ φ' hφm' C' hφ' => ?_)
  · rw [hρ0 φ hφm C hφ, h.centered]
  · rw [hρc φ hφm C hφ φ' hφm' C' hφ', h.cov_kernel φ hφm C hφ φ' hφm' C' hφ']

theorem IsKernelLawL1.unique {ν₁ ν₂ : Measure (Lp ℝ 1 unifP)} (h₁ : IsKernelLawL1 μ ν₁)
    (h₂ : IsKernelLawL1 μ ν₂) : ν₁ = ν₂ := by
  have := h₁.isGaussian
  exact h₂.eq_of_cov (fun φ _ _ _ => h₁.centered _) h₁.cov_kernel

/-- The kernel determines the law in `A(0, 1)`: a Gaussian measure on `C([0, 1])` whose
evaluations are centered with covariance `∬ 1_{[0,s)} 1_{[0,t)} κ` is the law of the limit. -/
theorem IsKernelLawA.eq_of_cov {ν : Measure C(unitInterval, ℝ)} (h : IsKernelLawA μ ν)
    {ρ : Measure C(unitInterval, ℝ)} [IsGaussian ρ]
    (hρ0 : ∀ s : unitInterval, ∫ g, g s ∂ρ = 0)
    (hρc : ∀ s t : unitInterval, cov[fun g => g s, fun g => g t; ρ] =
      ∫ z, indIio s z.1 * indIio t z.2 * limKernel μ z.1 z.2 ∂(unifP.prod unifP)) :
    ρ = ν := by
  have := h.isGaussian
  refine alex_gaussian_ext (fun s => ?_) (fun s t => ?_)
  · have := h.centered (ContinuousMap.evalCLM ℝ s)
    simp only [ContinuousMap.evalCLM_apply] at this
    rw [hρ0, this]
  · rw [hρc, h.cov_eval]

theorem IsKernelLawA.unique {ν₁ ν₂ : Measure C(unitInterval, ℝ)} (h₁ : IsKernelLawA μ ν₁)
    (h₂ : IsKernelLawA μ ν₂) : ν₁ = ν₂ := by
  have := h₁.isGaussian
  refine h₂.eq_of_cov (fun s => ?_) h₁.cov_eval
  have := h₁.centered (ContinuousMap.evalCLM ℝ s)
  simpa only [ContinuousMap.evalCLM_apply] using this

end Laws

/-! ### The limit and its kernel -/

section Process

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} {X : ℕ → Ω → ℝ}

/-- `E[K(X_1)²] < ∞` implies (W). -/
theorem condW_of_iidSample_memLp_intSurvivalFn (hX : IIDSample μ P X)
    (hK : MemLp (fun ω => intSurvivalFn (cdf μ) (X 0 ω)) 2 P) : CondW μ := by
  have hX' := hX
  obtain ⟨hXm, -, -, rfl⟩ := hX'
  exact condW_of_memLp_intSurvivalFn (hXm 0) hK

/-- **The marginals of the integrated quantile process.** Under (W) and `E[K(X_1)²] < ∞`, for
every continuous linear `Λ` on `L¹(0, 1)`, `Λ(J_u𝓠_n) ⇝ N(0, Var Λ(ψ_{X_1}))`: the classical
central limit theorem for the i.i.d. variables `Λ(ψ_{X_i})` and Slutsky's lemma with
`|Λ(R_n)| ≤ ‖Λ‖ ‖R_n‖_{L¹} → 0` in probability (through (R3)). -/
theorem tendstoInDistribution_dual_iqProcL1 (hX : IIDSample μ P X) (hW : CondW μ)
    (hK : MemLp (fun ω => intSurvivalFn (cdf μ) (X 0 ω)) 2 P)
    (Λ : StrongDual ℝ (Lp ℝ 1 unifP)) :
    TendstoInDistribution (fun n ω => Λ (iqProcL1 μ (fun i => X i ω) n)) atTop id (fun _ => P)
      (gaussianReal 0 (Var[fun ω => Λ (psiL1 μ (X 0 ω)); P]).toNNReal) := by
  have := hX.isProbabilityMeasure
  have hm := hX.measurable 0
  have hc := (psiL1_props hW).1
  have hgm : Measurable fun x => Λ (psiL1 μ x) := (Λ.continuous.comp hc).measurable
  set ξ : ℕ → Ω → ℝ := fun i ω => Λ (psiL1 μ (X i ω)) with hξdef
  obtain ⟨hξ2, hξ0⟩ := memLp_dual_psiL1_comp hm hX.map_eq hW hK Λ
  have hmean : P[ξ 0] = 0 := hξ0
  have hξind : iIndepFun ξ P := hX.indep.comp _ fun _ => hgm
  have hξid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P := fun i => (hX.identDistrib i).comp hgm
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (P' := gaussianReal 0 Var[ξ 0; P].toNNReal) (Y := id) HasLaw.id hξ2 hξind hξid
  have e : (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, ξ k ω - n * P[ξ 0])) =
      fun n ω => Λ (linL1 μ (fun i => X i ω) n) := by
    funext n ω
    rw [hmean, mul_zero, sub_zero, linL1, map_smul, map_sum, smul_eq_mul]
  rw [e] at hclt
  have hcond : LeftSecondMoment μ ∧ CondC3 μ := by
    have hX' := hX
    obtain ⟨hXm, -, -, rfl⟩ := hX'
    exact (memLp_intSurvivalFn_iff (hXm 0)).mp hK
  have h3 := tendstoInMeasure_iqProcL1_sub_linL1_of_C3 hX hW hcond.2
  have hsmall : TendstoInMeasure P ((fun (n : ℕ) ω => Λ (iqProcL1 μ (fun i => X i ω) n)) -
      fun n ω => Λ (linL1 μ (fun i => X i ω) n)) atTop 0 := by
    rw [tendstoInMeasure_iff_norm] at h3 ⊢
    intro ε hε
    have hε' : 0 < ε / (‖Λ‖ + 1) := div_pos hε (by positivity)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h3 (ε / (‖Λ‖ + 1)) hε') (fun n => bot_le) (fun n => measure_mono fun ω hω => ?_)
    simp only [mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply, sub_zero] at hω ⊢
    rw [← map_sub] at hω
    have h := Λ.le_opNorm (iqProcL1 μ (fun i => X i ω) n - linL1 μ (fun i => X i ω) n)
    rw [div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (iqProcL1 μ (fun i => X i ω) n - linL1 μ (fun i => X i ω) n),
      norm_nonneg Λ]
  exact tendstoInDistribution_of_tendstoInMeasure_sub _ id hclt hsmall fun n =>
    (Λ.continuous.measurable.comp (measurable_iqProcL1 μ hX.measurable n)).aemeasurable

omit [IsProbabilityMeasure P] in
/-- `Var[f(X_1)] = Var_μ[f]`. -/
theorem variance_comp_eq (hX : IIDSample μ P X) {f : ℝ → ℝ} (hf : Measurable f) :
    Var[fun ω => f (X 0 ω); P] = Var[f; μ] := by
  have h := variance_map (μ := P) (X := f) hf.aemeasurable (hX.measurable 0).aemeasurable
  rw [hX.map_eq] at h
  exact h.symm

/-- The marginals of a limit in `L¹(0, 1)`. -/
theorem map_dual_eq_gaussianReal_l1 (hX : IIDSample μ P X) (hW : CondW μ)
    (hK : MemLp (fun ω => intSurvivalFn (cdf μ) (X 0 ω)) 2 P)
    {ν : Measure (Lp ℝ 1 unifP)} [IsProbabilityMeasure ν]
    (hconv : TendstoInDistribution (fun n ω => iqProcL1 μ (fun i => X i ω) n) atTop id
      (fun _ => P) ν)
    (L : StrongDual ℝ (Lp ℝ 1 unifP)) :
    ν.map L = gaussianReal 0 (Var[fun y => L (psiL1 μ y); μ]).toNNReal := by
  have := hX.isProbabilityMeasure
  have hY' := hconv.continuous_comp L.continuous
  have hY := tendstoInDistribution_dual_iqProcL1 hX hW hK L
  have e := tendsto_nhds_unique hY'.tendsto hY.tendsto
  have e' := congrArg Subtype.val e
  rw [← variance_comp_eq hX (f := fun y => L (psiL1 μ y))
    (L.continuous.comp (psiL1_props hW).1).measurable]
  simpa [Measure.map_id] using e'

/-- The marginals of a limit in `A(0, 1)`. -/
theorem map_dual_eq_gaussianReal_alex (hX : IIDSample μ P X) (hW : CondW μ)
    (hK : MemLp (fun ω => intSurvivalFn (cdf μ) (X 0 ω)) 2 P)
    {ν : Measure C(unitInterval, ℝ)} [IsProbabilityMeasure ν]
    (hconv : TendstoInDistribution (fun n ω => primL1 (iqProcL1 μ (fun i => X i ω) n)) atTop id
      (fun _ => P) ν)
    (L : StrongDual ℝ C(unitInterval, ℝ)) :
    ν.map L = gaussianReal 0 (Var[fun y => L (primL1 (psiL1 μ y)); μ]).toNNReal := by
  have := hX.isProbabilityMeasure
  have hY' := hconv.continuous_comp L.continuous
  have hY := tendstoInDistribution_dual_iqProcL1 hX hW hK (L.comp primL1)
  simp only [ContinuousLinearMap.comp_apply] at hY
  have e := tendsto_nhds_unique hY'.tendsto hY.tendsto
  have e' := congrArg Subtype.val e
  rw [← variance_comp_eq hX (f := fun y => L (primL1 (psiL1 μ y)))
    ((L.comp primL1).continuous.comp (psiL1_props hW).1).measurable]
  simpa [Measure.map_id] using e'

/-- **The limit and its kernel, `B = L¹(0, 1)`.** Under (W) and `E[K(X_1)²] < ∞` (no finite
mean), if `J_u𝓠_n ⇝ ν` in `L¹(0, 1)`, then `ν` is centered Gaussian with
`Cov(L(𝕎), L'(𝕎)) = E[L(ψ_{X_1}) L'(ψ_{X_1})]` and
`Cov(ℓ_φ(𝕎), ℓ_{φ'}(𝕎)) = ∬ φ(u) φ'(v) κ(u, v) du dv`. By `IsKernelLawL1.eq_of_cov` this
determines `ν`. -/
theorem limit_kernel_l1 (hX : IIDSample μ P X) (hW : CondW μ)
    (hK : MemLp (fun ω => intSurvivalFn (cdf μ) (X 0 ω)) 2 P)
    {ν : Measure (Lp ℝ 1 unifP)} [IsProbabilityMeasure ν]
    (hconv : TendstoInDistribution (fun n ω => iqProcL1 μ (fun i => X i ω) n) atTop id
      (fun _ => P) ν) :
    IsKernelLawL1 μ ν := by
  have := hX.isProbabilityMeasure
  have hKμ := memLp_intSurvivalFn_law (hX.measurable 0) hX.map_eq hK
  obtain ⟨hG, hc, hcov⟩ := isGaussian_cov_of_marginals (Q := μ) (fun y => psiL1 μ y)
    (fun L => memLp_dual_psiL1 hW hKμ L) (map_dual_eq_gaussianReal_l1 hX hW hK hconv)
  refine ⟨hG, hc, hcov, fun φ hφm C hφ φ' hφm' C' hφ' => ?_⟩
  rw [hcov]
  exact (integral_intAgainst_psiL1_mul_eq hW hKμ hφm hφm' hφ hφ').1

/-- **The limit and its kernel, `B = A(0, 1)`.** Under (W) and `E[K(X_1)²] < ∞` (no finite
mean), if `J_u𝓠_n ⇝ ν` in `A(0, 1)` (primitives in `C([0, 1])`), then `ν` is centered Gaussian
with `Cov(L(𝕎), L'(𝕎)) = E[L(Jψ_{X_1}) L'(Jψ_{X_1})]` and
`Cov(ℓ_s(𝕎), ℓ_t(𝕎)) = ∬ 1_{[0,s)}(u) 1_{[0,t)}(v) κ(u, v) du dv`. By `IsKernelLawA.eq_of_cov`
this determines `ν`. -/
theorem limit_kernel_alex (hX : IIDSample μ P X) (hW : CondW μ)
    (hK : MemLp (fun ω => intSurvivalFn (cdf μ) (X 0 ω)) 2 P)
    {ν : Measure C(unitInterval, ℝ)} [IsProbabilityMeasure ν]
    (hconv : TendstoInDistribution (fun n ω => primL1 (iqProcL1 μ (fun i => X i ω) n)) atTop id
      (fun _ => P) ν) :
    IsKernelLawA μ ν := by
  have := hX.isProbabilityMeasure
  have hKμ := memLp_intSurvivalFn_law (hX.measurable 0) hX.map_eq hK
  obtain ⟨hG, hc, hcov⟩ := isGaussian_cov_of_marginals (Q := μ)
    (fun y => primL1 (psiL1 μ y))
    (fun L => memLp_dual_psiL1 hW hKμ (L.comp primL1))
    (map_dual_eq_gaussianReal_alex hX hW hK hconv)
  refine ⟨hG, hc, hcov, fun s t => ?_⟩
  have h := hcov (ContinuousMap.evalCLM ℝ s) (ContinuousMap.evalCLM ℝ t)
  simp only [ContinuousMap.evalCLM_apply] at h
  rw [h]
  simp_rw [primL1_apply_eq_intAgainst]
  exact (integral_intAgainst_psiL1_mul_eq hW hKμ (measurable_indIio s) (measurable_indIio t)
    (abs_indIio_le s) (abs_indIio_le t)).1

/-! ### Strengthened corollaries -/

/-- **Convergence in `L¹(0, 1)`, with the limit identified.** If `E[X₋²] < ∞` and (R2) hold, then
(W) holds and `J_u𝓠_n` converges in distribution in `L¹(0, 1)` to the centered Gaussian law with
covariance kernel `κ`. -/
theorem primitive_l1_kernel (hX : IIDSample μ P X) (h2 : LeftSecondMoment μ) (hC2 : CondC2 μ) :
    CondW μ ∧ ∃ ν : Measure (Lp ℝ 1 unifP), ∃ _ : IsGaussian ν,
      IsKernelLawL1 μ ν ∧
      TendstoInDistribution (fun n ω => iqProcL1 μ (fun i => X i ω) n) atTop id
        (fun _ => P) ν := by
  obtain ⟨hW, ν, hG, -, hconv⟩ := primitive_l1 hX h2 hC2
  have hK := memLp_intSurvivalFn_of_condC2 hX h2 hC2
  exact ⟨hW, ν, hG, limit_kernel_l1 hX hW hK hconv, hconv⟩

/-- **Exactness in `A(0, 1)`, the limits, with the kernel.** Under `E[K(X_1)²] < ∞`, `J_u𝓠_n`
converges in distribution in `A(0, 1)` to the centered Gaussian law with covariance kernel `κ`, and
`U_n(1)` converges in distribution to `N(0, Var K(X_1))`. -/
theorem alexiewicz_exact_limit_kernel
 (hX : IIDSample μ P X)
    (hK : MemLp (fun ω => intSurvivalFn (cdf μ) (X 0 ω)) 2 P) :
    ∃ ν : Measure C(unitInterval, ℝ), ∃ _ : IsGaussian ν, IsKernelLawA μ ν ∧
      (∀ᵐ g ∂ν, g 0 = 0) ∧
      TendstoInDistribution (fun n ω => primL1 (iqProcL1 μ (fun i => X i ω) n)) atTop id
        (fun _ => P) ν ∧
      TendstoInDistribution (fun n ω => primL1 (iqProcL1 μ (fun i => X i ω) n) 1) atTop id
        (fun _ => P) (gaussianReal 0 (Var[fun ω => intSurvivalFn (cdf μ) (X 0 ω); P]).toNNReal) := by
  obtain ⟨ν, hG, -, hz, hconv, hend⟩ := alexiewicz_exact_limit hX hK
  exact ⟨ν, hG, limit_kernel_alex hX (condW_of_iidSample_memLp_intSurvivalFn hX hK) hK hconv, hz, hconv,
    hend⟩

/-- **Exactness under a finite mean, the limits, with the kernel.** Under `E|X_1| < ∞` and
`E[X₋²] < ∞`, the limits of `J_u𝓠_n` in `L¹(0, 1)` and in `A(0, 1)` are the centered Gaussian
laws with covariance kernel `κ`. -/
theorem finite_mean_exact_limits_kernel
 (hX : IIDSample μ P X) (hX₀ : Integrable (X 0) P)
    (h2 : LeftSecondMoment μ) :
    (∃ ν : Measure (Lp ℝ 1 unifP), ∃ _ : IsGaussian ν,
      IsKernelLawL1 μ ν ∧
      TendstoInDistribution (fun n ω => iqProcL1 μ (fun i => X i ω) n) atTop id
        (fun _ => P) ν) ∧
    ∃ ν : Measure C(unitInterval, ℝ), ∃ _ : IsGaussian ν,
      IsKernelLawA μ ν ∧
      (∀ᵐ g ∂ν, g 0 = 0) ∧
      TendstoInDistribution (fun n ω => primL1 (iqProcL1 μ (fun i => X i ω) n)) atTop id
        (fun _ => P) ν := by
  have hK : MemLp (fun ω => intSurvivalFn (cdf μ) (X 0 ω)) 2 P := by
    have hX' := hX
    obtain ⟨hXm, -, -, rfl⟩ := hX'
    exact (memLp_intSurvivalFn_iff_of_integrable (hXm 0) hX₀).mpr h2
  have hW := condW_of_iidSample_memLp_intSurvivalFn hX hK
  obtain ⟨⟨ν₁, hG₁, -, hconv₁⟩, ⟨ν₂, hG₂, -, hz₂, hconv₂⟩⟩ :=
    finite_mean_exact_limits hX hX₀ h2
  exact ⟨⟨ν₁, hG₁, limit_kernel_l1 hX hW hK hconv₁, hconv₁⟩,
    ⟨ν₂, hG₂, limit_kernel_alex hX hW hK hconv₂, hz₂, hconv₂⟩⟩

/-- **Alexiewicz but not `L¹`, with the kernel.** For an i.i.d. sample from `μ_{1/2}`: `X_1 ≥ 0`,
`E X_1 = ∞`, (W) holds, `J_u𝓠_n` converges in distribution in `A(0, 1)` to the centered Gaussian law
with covariance kernel `κ`, `U_n(1) ⇝ N(0, Var K(X_1))`, and `J_u𝓠_n` is not tight in `L¹(0, 1)`. -/
theorem alexiewicz_not_l1_kernel
 (hX : IIDSample (TailsStrict.lawB (1 / 2)) P X) :
    (∀ᵐ ω ∂P, 0 ≤ X 0 ω) ∧ ¬ Integrable (X 0) P ∧ CondW (TailsStrict.lawB (1 / 2)) ∧
      (∃ ν : Measure C(unitInterval, ℝ), ∃ _ : IsGaussian ν,
        IsKernelLawA (TailsStrict.lawB (1 / 2)) ν ∧
        (∀ᵐ g ∂ν, g 0 = 0) ∧
        TendstoInDistribution
          (fun n ω => primL1 (iqProcL1 (TailsStrict.lawB (1 / 2)) (fun i => X i ω) n)) atTop id
          (fun _ => P) ν ∧
        TendstoInDistribution
          (fun n ω => primL1 (iqProcL1 (TailsStrict.lawB (1 / 2)) (fun i => X i ω) n) 1) atTop
          id (fun _ => P)
          (gaussianReal 0 (Var[fun ω => intSurvivalFn (cdf (TailsStrict.lawB (1 / 2))) (X 0 ω);
            P]).toNNReal)) ∧
      ¬ IsTightMeasureSet (range fun n =>
        P.map (fun ω => iqProcL1 (TailsStrict.lawB (1 / 2)) (fun i => X i ω) n)) := by
  obtain ⟨hpos, hni, hW, ⟨ν, hG, -, hz, hconv, hend⟩, hnt⟩ := alexiewicz_not_l1 hX
  exact ⟨hpos, hni, hW, ⟨ν, hG,
    limit_kernel_alex hX hW (memLp_intSurvivalFn_lawB_half hX) hconv, hz, hconv, hend⟩, hnt⟩

end Process

end QuantileProcess.IntegratedQuantile
