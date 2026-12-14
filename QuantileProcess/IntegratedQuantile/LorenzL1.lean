/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.LorenzBasic
import QuantileProcess.IntegratedQuantile.TailsLimitKernel
import QuantileProcess.Core.Weak.TightSequence

/-!
# The Lorenz process in `L¹(0, 1)` and `A(0, 1)`

Let `X` be an i.i.d. sample with law `μ` (`IIDSample μ P X`), `m = E X ≠ 0`, `L` the Lorenz curve
of `μ`, and `𝕃_n = √n (L̂_n - L)` the Lorenz process, as an element of `L¹(0, 1)`
(`lorenzProcL1 μ (fun i => X i ω) n`).

* `ellL μ x`, `ellL1 μ x`: the influence function `ℓ_x = (ψ_x - L (x - m))/m` as a function
  (`0` off `(0, 1)`) and as an element of `L¹(0, 1)`; `ellL1 μ x` is defined directly from the
  total elements `psiL1 μ x` and `lorenzL1 μ`, and `ellL1_eq_toLp` identifies it with the class
  of `ellL μ x` under `E|X| < ∞`.
* `lorenz_l1_clt`: under `E X² < ∞`, `𝕃_n ⇝ ν` in `L¹(0, 1)`, `ν` centered Gaussian, the limit of
  the normalized sums `n^{-1/2} ∑ ℓ_{X_i}`. The proof uses the `L¹` central limit
  theorem for pregaussian kernels (`l1PregaussianCLT`) for `ℓ`, the asymptotic linearity of the
  integrated quantile process in `L¹(0, 1)` (`tendstoInMeasure_iqProcL1_sub_linL1`), the strong
  law for `X̄_n` and Slutsky's lemma.
* `IsLorenzLawL1 μ ν`, `lorenz_limit_l1`, `IsLorenzLawL1.unique`: the limit is the centered
  Gaussian law with `Cov(Λ(𝕃), Λ'(𝕃)) = E[Λ(ℓ_X) Λ'(ℓ_X)]`; this determines it.
* `memLp_two_of_isTightMeasureSet_lorenzArea`: for `X ≥ 0`, tightness of `∫_0^1 𝕃_n` forces
  `E X² < ∞`, through `X̄_n ∫_0^1 𝕃_n = ∫_0^1 W_n - a V_n` (`lorenz_area_identity`),
  `a = ∫_0^1 L > 0`, tightness of `∫_0^1 W_n` under a finite mean, and the fact that tight
  normalized sums have a finite second moment.
* `lorenz_exact_integral`: for `X ≥ 0` and `0 < E X < ∞` the following are equivalent:
  `E X² < ∞`; `𝕃_n` converges in distribution in `L¹(0, 1)`; is tight in `L¹(0, 1)`; converges
  in distribution in `A(0, 1)`; is tight in `A(0, 1)`; `∫_0^1 𝕃_n` is tight.

Tightness of a sequence of random elements `Y n` is `IsTightMeasureSet (range fun n => P.map (Y n))`;
`A(0, 1)` is represented by the primitives `primL1 f ∈ C([0, 1])`.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal NNReal

/-! ### The influence function `ℓ_x` -/

section Kernel

variable {μ : Measure ℝ}

/-- The influence function `ℓ_x(u) = (ψ_x(u) - L(u)(x - m))/m`, `m = E X` (`0` off `(0, 1)`). -/
noncomputable def ellL (μ : Measure ℝ) (x u : ℝ) : ℝ :=
  (∫ y, y ∂μ)⁻¹ * (psiL μ x u - (x - ∫ y, y ∂μ) * lorenzK (cdf μ) u)

/-- `ℓ_x = (ψ_x - (x - m) L)/m` as an element of `L¹(0, 1)`, from the total elements
`psiL1 μ x` and `lorenzL1 μ`. -/
noncomputable def ellL1 (μ : Measure ℝ) (x : ℝ) : Lp ℝ 1 unifP :=
  (∫ y, y ∂μ)⁻¹ • (psiL1 μ x - (x - ∫ y, y ∂μ) • lorenzL1 μ)

variable [IsProbabilityMeasure μ]

theorem measurable_uncurry_ellL (hint : Integrable id μ) :
    Measurable (Function.uncurry (ellL μ)) := by
  have e : Function.uncurry (ellL μ) = fun p : ℝ × ℝ => (∫ y, y ∂μ)⁻¹ *
      (Function.uncurry (psiL μ) p - (p.1 - ∫ y, y ∂μ) * lorenzK (cdf μ) p.2) := rfl
  rw [e]
  exact measurable_const.mul ((measurable_uncurry_psiL μ).sub
    ((measurable_fst.sub_const _).mul ((measurable_lorenzK (isIntegrableCDF_cdf hint)).comp
      measurable_snd)))

theorem measurable_ellL (hint : Integrable id μ) : Measurable (ellL μ) :=
  Measurable.of_eval fun _ =>
    (measurable_uncurry_ellL hint).comp (measurable_id.prodMk measurable_const)

theorem memLp_ellL (hint : Integrable id μ) (x : ℝ) : MemLp (ellL μ x) 1 unifP :=
  ((memLp_psiL (condW_of_integrable hint) x).sub
    ((memLp_lorenzK (integrableOn_genLorenz_of_integrable hint)).const_mul
      (x - ∫ y, y ∂μ))).const_mul _

theorem ellL1_eq_toLp (hint : Integrable id μ) (x : ℝ) :
    ellL1 μ x = (memLp_ellL hint x).toLp (ellL μ x) := by
  have hGL := integrableOn_genLorenz_of_integrable hint
  rw [ellL1, psiL1_eq (condW_of_integrable hint), lorenzL1,
    lorenzLp_eq_toLp (memLp_lorenzFn hGL), ← MemLp.toLp_const_smul, ← MemLp.toLp_sub,
    ← MemLp.toLp_const_smul]
  refine MemLp.toLp_congr _ _ ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  simp only [ellL, lorenzK_of_mem hu, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]

theorem coeFn_ellL1 (hint : Integrable id μ) (x : ℝ) :
    (ellL1 μ x : ℝ → ℝ) =ᵐ[unifP] ellL μ x := by
  rw [ellL1_eq_toLp hint]
  exact (memLp_ellL hint x).coeFn_toLp

theorem continuous_ellL1 (hint : Integrable id μ) : Continuous (ellL1 μ) :=
  have hc := (psiL1_props (condW_of_integrable hint)).1
  show Continuous fun x => (∫ y, y ∂μ)⁻¹ • (psiL1 μ x - (x - ∫ y, y ∂μ) • lorenzL1 μ) by
    fun_prop

/-- `y ↦ ℓ_y` is Bochner integrable under `μ` with mean `0` in `L¹(0, 1)`. -/
theorem integrable_ellL1_and_integral_eq_zero (hint : Integrable id μ) :
    Integrable (ellL1 μ) μ ∧ ∫ y, ellL1 μ y ∂μ = 0 := by
  obtain ⟨-, hψi, hψ0, -⟩ := psiL1_props (condW_of_integrable hint)
  have hL : Integrable (fun y => (y - ∫ y, y ∂μ) • lorenzL1 μ) μ :=
    (hint.sub (integrable_const _)).smul_const _
  have e : ellL1 μ = fun y => (∫ y, y ∂μ)⁻¹ • (psiL1 μ y - (y - ∫ y, y ∂μ) • lorenzL1 μ) :=
    rfl
  rw [e]
  refine ⟨Integrable.smul ((∫ y, y ∂μ)⁻¹) (hψi.sub hL), ?_⟩
  have hint' : Integrable (fun y : ℝ => y) μ := hint
  rw [integral_smul, integral_sub hψi hL, hψ0, integral_smul_const,
    integral_sub hint' (integrable_const _), integral_const]
  simp

/-- `E‖ℓ_X‖² < ∞` under `E X² < ∞`. -/
theorem memLp_two_ellL1 (hint : Integrable id μ) (h2 : MemLp id 2 μ) :
    MemLp (ellL1 μ) 2 μ := by
  obtain ⟨-, -, -, hb⟩ := psiL1_props (condW_of_integrable hint)
  set m := ∫ y, y ∂μ
  set Λ := lorenzL1 μ
  have hF := isCDF_cdf μ
  have hg : MemLp (fun y => ‖m⁻¹‖ * (‖y‖ + ‖y - m‖ * ‖Λ‖)) 2 μ :=
    (h2.norm.add ((h2.sub (memLp_const m)).norm.mul_const ‖Λ‖)).const_mul _
  refine memLp_two_of_norm_le (continuous_ellL1 hint).aestronglyMeasurable hg
    (‖m⁻¹‖ * ∫ y, |intSurvivalFn (cdf μ) y| ∂μ) fun y => ?_
  have hg0 : 0 ≤ ‖m⁻¹‖ * (‖y‖ + ‖y - m‖ * ‖Λ‖) := by positivity
  rw [abs_of_nonneg hg0]
  have h1 : ‖psiL1 μ y - (y - m) • Λ‖ ≤ ‖psiL1 μ y‖ + ‖y - m‖ * ‖Λ‖ :=
    (norm_sub_le _ _).trans (by rw [norm_smul])
  have h3 := hb y
  have h4 := hF.abs_intSurvivalFn_le_abs y
  have hμ0 := norm_nonneg m⁻¹
  calc ‖ellL1 μ y‖ = ‖m⁻¹‖ * ‖psiL1 μ y - (y - m) • Λ‖ := norm_smul _ _
    _ ≤ ‖m⁻¹‖ * (‖y‖ + ∫ y, |intSurvivalFn (cdf μ) y| ∂μ + ‖y - m‖ * ‖Λ‖) := by
        refine mul_le_mul_of_nonneg_left ?_ hμ0
        rw [Real.norm_eq_abs y]
        linarith
    _ = ‖m⁻¹‖ * (‖y‖ + ‖y - m‖ * ‖Λ‖) + ‖m⁻¹‖ * ∫ y, |intSurvivalFn (cdf μ) y| ∂μ := by ring

/-- Pointwise mean zero: for `unifP`-a.e. `u`, `y ↦ ℓ_y(u)` is `μ`-integrable with mean `0`. -/
theorem ae_integrable_ellL_and_integral_eq_zero (hint : Integrable id μ) :
    ∀ᵐ u ∂unifP, Integrable (fun y => ellL μ y u) μ ∧ ∫ y, ellL μ y u ∂μ = 0 := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  obtain ⟨hψi, hψ0⟩ := integrable_psiL_and_integral_eq_zero (condW_of_integrable hint).1 hu
  have hY : Integrable (fun y => (y - ∫ y, y ∂μ) * lorenzK (cdf μ) u) μ :=
    (hint.sub (integrable_const _)).mul_const _
  refine ⟨(hψi.sub hY).const_mul _, ?_⟩
  have hint' : Integrable (fun y : ℝ => y) μ := hint
  simp only [ellL]
  rw [integral_const_mul, integral_sub hψi hY, hψ0, integral_mul_const,
    integral_sub hint' (integrable_const _), integral_const]
  simp

/-- The pregaussian condition for `ℓ`: `∫_0^1 (E ℓ_X(u)²)^{1/2} du < ∞` under `E X² < ∞`. -/
theorem lintegral_sqrt_ellL_lt_top (hint : Integrable id μ) (h2 : MemLp id 2 μ) :
    ∫⁻ u, (∫⁻ y, ENNReal.ofReal (ellL μ y u ^ 2) ∂μ) ^ ((1 : ℝ) / 2) ∂unifP < ∞ := by
  set m := ∫ y, y ∂μ
  set F := cdf μ
  have hF := isIntegrableCDF_cdf hint
  have h2' : LeftSecondMoment μ :=
    h2.of_le (measurable_neg.max measurable_const).aestronglyMeasurable (ae_of_all _ fun y => by
      simp only [Real.norm_eq_abs, id]
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (neg_le_abs _) (abs_nonneg _))
  have hψ := lintegral_sqrt_psiL_lt_top h2' (condC2_of_integrable hint)
  set A := eLpNorm (fun y : ℝ => y - m) 2 μ
  have hA : A < ∞ := (h2.sub (memLp_const m)).eLpNorm_lt_top
  have hpt : ∀ᵐ u ∂unifP, (∫⁻ y, ENNReal.ofReal (ellL μ y u ^ 2) ∂μ) ^ ((1 : ℝ) / 2) ≤
      ‖m⁻¹‖ₑ * ((∫⁻ y, ENNReal.ofReal (psiL μ y u ^ 2) ∂μ) ^ ((1 : ℝ) / 2) +
        ‖lorenzK F u‖ₑ * A) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hψm : AEStronglyMeasurable (fun y => psiL μ y u) μ :=
      ((measurable_uncurry_psiL μ).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    have hm' : AEStronglyMeasurable (fun y => ellL μ y u) μ :=
      ((measurable_uncurry_ellL hint).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    rw [lintegral_sq_rpow_half_eq hm', lintegral_sq_rpow_half_eq hψm]
    have e : (fun y => ellL μ y u) = m⁻¹ • ((fun y => psiL μ y u) -
        fun y => (y - m) * lorenzK F u) := rfl
    have e2 : (fun y : ℝ => (y - m) * lorenzK F u) = lorenzK F u • fun y => y - m := by
      funext y
      simp [mul_comm]
    rw [e, eLpNorm_const_smul]
    gcongr
    refine (eLpNorm_sub_le one_le_two).trans ?_
    rw [e2, eLpNorm_const_smul]
  have hK : ∫⁻ u, ‖lorenzK F u‖ₑ ∂unifP < ∞ :=
    (memLp_one_iff_integrable.mp (memLp_lorenzK (integrableOn_genLorenz_of_integrable hint))).2
  calc _ ≤ ∫⁻ u, ‖m⁻¹‖ₑ * ((∫⁻ y, ENNReal.ofReal (psiL μ y u ^ 2) ∂μ) ^ ((1 : ℝ) / 2) +
        ‖lorenzK F u‖ₑ * A) ∂unifP := lintegral_mono_ae hpt
    _ = ‖m⁻¹‖ₑ * (∫⁻ u, (∫⁻ y, ENNReal.ofReal (psiL μ y u ^ 2) ∂μ) ^ ((1 : ℝ) / 2)
        ∂unifP + (∫⁻ u, ‖lorenzK F u‖ₑ ∂unifP) * A) := by
        rw [lintegral_const_mul' _ _ enorm_ne_top,
          lintegral_add_right _ ((measurable_lorenzK hF).enorm.mul_const _),
          lintegral_mul_const _ (measurable_lorenzK hF).enorm]
    _ < ∞ := ENNReal.mul_lt_top enorm_lt_top
        (ENNReal.add_lt_top.mpr ⟨hψ, ENNReal.mul_lt_top hK hA⟩)

omit [IsProbabilityMeasure μ] in
/-- `n^{-1/2} ∑_{i<n} ℓ_{x_i} = m⁻¹ (n^{-1/2} ∑_{i<n} ψ_{x_i} - √n (X̄_n - m) L)`. -/
theorem sum_ellL1_eq (x : ℕ → ℝ) (n : ℕ) :
    (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, ellL1 μ (x i) =
      (∫ y, y ∂μ)⁻¹ • (linL1 μ x n -
        (√(n : ℝ) * (sampleMean x n - ∫ y, y ∂μ)) • lorenzL1 μ) := by
  rw [sqrt_mul_sampleMean_sub]
  simp only [ellL1, linL1, ← Finset.smul_sum, Finset.sum_sub_distrib, ← Finset.sum_smul,
    mul_smul]
  module

end Kernel

/-! ### Convergence -/

section Process

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} {X : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- Scaling preserves convergence in probability to `0`. -/
theorem tendstoInMeasure_const_smul_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : ℕ → Ω → E} (c : ℝ) (hD : TendstoInMeasure P D atTop (fun _ => 0)) :
    TendstoInMeasure P (fun n ω => c • D n ω) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm] at hD ⊢
  intro ε hε
  have hε' : 0 < ε / (|c| + 1) := div_pos hε (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hD _ hε')
    (fun _ => bot_le) fun n => measure_mono fun ω hω => ?_
  simp only [mem_ofPred_eq, sub_zero, norm_smul, Real.norm_eq_abs] at hω ⊢
  rw [div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg (D n ω), abs_nonneg c]

/-- The marginals of a limit of the normalized sums `n^{-1/2} ∑ ℓ_{X_i}`: if they converge to
`ν`, then `ν.map Λ = N(0, Var_μ Λ(ℓ))` for every continuous linear `Λ` (classical central limit
theorem). -/
theorem map_dual_eq_gaussianReal_ellL1 (hX : IIDSample μ P X) (h2 : MemLp id 2 μ)
    {ν : Measure (Lp ℝ 1 unifP)} [IsProbabilityMeasure ν]
    (hS : TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ •
      ∑ i ∈ Finset.range n, ellL1 μ (X i ω)) atTop id (fun _ => P) ν)
    (Λ : StrongDual ℝ (Lp ℝ 1 unifP)) :
    ν.map Λ = gaussianReal 0 (Var[fun y => Λ (ellL1 μ y); μ]).toNNReal := by
  have := hX.isProbabilityMeasure
  have hint : Integrable id μ := h2.integrable one_le_two
  have hm := hX.measurable 0
  have hgm : Measurable fun x => Λ (ellL1 μ x) :=
    (Λ.continuous.comp (continuous_ellL1 hint)).measurable
  set ξ : ℕ → Ω → ℝ := fun i ω => Λ (ellL1 μ (X i ω)) with hξdef
  obtain ⟨hi, h0⟩ := integrable_ellL1_and_integral_eq_zero hint
  have hξ2μ : MemLp (fun y => Λ (ellL1 μ y)) 2 μ := Λ.comp_memLp' (memLp_two_ellL1 hint h2)
  have hξ2 : MemLp (ξ 0) 2 P := by
    have h := (memLp_map_measure_iff (μ := P) (g := fun y => Λ (ellL1 μ y))
      hgm.aestronglyMeasurable hm.aemeasurable).mp (by rw [hX.map_eq]; exact hξ2μ)
    exact h
  have hmean : P[ξ 0] = 0 := by
    have h := integral_map (μ := P) (f := fun y => Λ (ellL1 μ y)) hm.aemeasurable
      hgm.aestronglyMeasurable
    rw [hX.map_eq] at h
    change ∫ ω, Λ (ellL1 μ (X 0 ω)) ∂P = 0
    rw [← h, Λ.integral_comp_comm hi, h0, map_zero]
  have hξind : iIndepFun ξ P := hX.indep.comp _ fun _ => hgm
  have hξid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P := fun i => (hX.identDistrib i).comp hgm
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (P' := gaussianReal 0 Var[ξ 0; P].toNNReal) (Y := id) HasLaw.id hξ2 hξind hξid
  have e : (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, ξ k ω - n * P[ξ 0])) =
      fun (n : ℕ) ω => Λ ((√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, ellL1 μ (X i ω)) := by
    funext n ω
    rw [hmean, mul_zero, sub_zero, map_smul, map_sum, smul_eq_mul]
  rw [e] at hclt
  have hY' := hS.continuous_comp Λ.continuous
  have e1 := tendsto_nhds_unique hY'.tendsto hclt.tendsto
  have e2 := congrArg Subtype.val e1
  rw [← variance_comp_eq hX hgm]
  simpa [Measure.map_id] using e2

/-- **The central limit theorem for the Lorenz process in `L¹(0, 1)`.** If `m = E X ≠ 0` and
`E X² < ∞` (nonnegativity is not used), then `𝕃_n = √n (L̂_n - L)` converges in distribution in
`L¹(0, 1)` to a centered Gaussian law `ν`, which is also the limit of `n^{-1/2} ∑_{i<n} ℓ_{X_i}`.

Proof: the `L¹` central limit theorem for the kernel `ℓ` gives `n^{-1/2} ∑ ℓ_{X_i} ⇝ ν`; by the
normalization identity, `X̄_n 𝕃_n = W_n - V_n L = m n^{-1/2} ∑ ℓ_{X_i} + (W_n - n^{-1/2} ∑ ψ_{X_i})`
with `‖W_n - n^{-1/2} ∑ ψ_{X_i}‖_{L¹} → 0` in probability (under (R2), which a finite mean
implies); then `m/X̄_n → 1` almost surely (strong law), Slutsky's lemma, and
`P(X̄_n = 0) → 0`. -/
theorem lorenz_l1_clt (hX : IIDSample μ P X) (hμ : ∫ x, x ∂μ ≠ 0) (h2 : MemLp id 2 μ) :
    ∃ ν : Measure (Lp ℝ 1 unifP), ∃ _ : IsGaussian ν,
      (∀ L : StrongDual ℝ (Lp ℝ 1 unifP), ∫ f, L f ∂ν = 0) ∧
      TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ •
        ∑ i ∈ Finset.range n, ellL1 μ (X i ω)) atTop id (fun _ => P) ν ∧
      TendstoInDistribution (fun n ω => lorenzProcL1 μ (fun i => X i ω) n) atTop id
        (fun _ => P) ν := by
  have := hX.isProbabilityMeasure
  have hint : Integrable id μ := h2.integrable one_le_two
  set m := ∫ x, x ∂μ with hmdef
  have hW := condW_of_integrable hint
  -- the pointwise mean and the pregaussian condition on `Ω`
  have hmeanP : ∀ᵐ u ∂unifP, Integrable (fun ω => ellL μ (X 0 ω) u) P ∧
      ∫ ω, ellL μ (X 0 ω) u ∂P = 0 := by
    filter_upwards [ae_integrable_ellL_and_integral_eq_zero hint] with u ⟨hi, hz⟩
    have hφm : Measurable fun y => ellL μ y u :=
      (measurable_uncurry_ellL hint).comp (measurable_id.prodMk measurable_const)
    have hi' : Integrable (fun y => ellL μ y u) (P.map (X 0)) := by
      rw [hX.map_eq]; exact hi
    have hz' : ∫ y, ellL μ y u ∂(P.map (X 0)) = 0 := by
      rw [hX.map_eq]; exact hz
    refine ⟨(integrable_map_measure hφm.aestronglyMeasurable
      (hX.measurable 0).aemeasurable).mp hi', ?_⟩
    rw [← integral_map (hX.measurable 0).aemeasurable hφm.aestronglyMeasurable]
    exact hz'
  have hpgP : ∫⁻ u, (∫⁻ ω, ENNReal.ofReal (ellL μ (X 0 ω) u ^ 2) ∂P) ^ ((1 : ℝ) / 2) ∂unifP <
      ∞ := by
    have e : ∀ u, ∫⁻ ω, ENNReal.ofReal (ellL μ (X 0 ω) u ^ 2) ∂P =
        ∫⁻ y, ENNReal.ofReal (ellL μ y u ^ 2) ∂μ := fun u => by
      have hφ : Measurable fun y => ENNReal.ofReal (ellL μ y u ^ 2) :=
        ENNReal.measurable_ofReal.comp (((measurable_uncurry_ellL hint).comp
          (measurable_id.prodMk measurable_const)).pow_const 2)
      exact (lintegral_map hφ (hX.measurable 0)).symm.trans (by rw [hX.map_eq])
    simp_rw [e]
    exact lintegral_sqrt_ellL_lt_top hint h2
  obtain ⟨ν, hG, hc, hS⟩ := l1PregaussianCLT P unifP (fun i ω => ellL μ (X i ω))
    (fun i => (measurable_uncurry_ellL hint).comp
      (((hX.measurable i).comp measurable_fst).prodMk measurable_snd))
    (hX.indep.comp (fun _ => ellL μ) fun _ => measurable_ellL hint)
    (fun i => (hX.identDistrib i).comp (measurable_ellL hint))
    hmeanP hpgP (fun i ω => memLp_ellL hint (X i ω))
  have hS' : TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ •
      ∑ i ∈ Finset.range n, ellL1 μ (X i ω)) atTop id (fun _ => P) ν := by
    have e : (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, ellL1 μ (X i ω)) =
        fun (n : ℕ) ω => (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n,
          (memLp_ellL hint (X i ω)).toLp (ellL μ (X i ω)) := by
      funext n ω
      simp only [ellL1_eq_toLp hint]
    rw [e]
    exact hS
  refine ⟨ν, hG, hc, hS', ?_⟩
  -- `T_n = m⁻¹ (W_n - V_n L)`
  set G : ℕ → Ω → Lp ℝ 1 unifP := fun n ω =>
    iqProcL1 μ (fun i => X i ω) n - normSum X m n ω • lorenzL1 μ with hGdef
  have hGm : ∀ n, Measurable (G n) := fun n =>
    (measurable_iqProcL1 μ hX.measurable n).sub
      ((measurable_normSum hX.measurable m n).smul_const _)
  have hT : TendstoInDistribution (fun n ω => m⁻¹ • G n ω) atTop id (fun _ => P) ν := by
    refine tendstoInDistribution_of_tendstoInMeasure_sub _ id hS' ?_ fun n =>
      ((hGm n).const_smul m⁻¹).aemeasurable
    have hD := tendstoInMeasure_const_smul_zero m⁻¹
      (tendstoInMeasure_iqProcL1_sub_linL1 hX hW (condC2_of_integrable hint))
    refine hD.congr_left fun n => ae_of_all _ fun ω => ?_
    simp only [Pi.sub_apply, sum_ellL1_eq, hGdef, sqrt_mul_sampleMean_sub_eq_normSum]
    rw [← smul_sub]
    congr 1
    abel
  -- `Y_n = m / X̄_n → 1`
  have hYae : ∀ᵐ ω ∂P, Tendsto (fun n => m * (sampleMean (fun i => X i ω) n)⁻¹) atTop
      (𝓝 1) := by
    filter_upwards [ae_tendsto_sampleMean hX hint] with ω hω
    have := (hω.inv₀ hμ).const_mul m
    rwa [mul_inv_cancel₀ hμ] at this
  have hYm : ∀ n, Measurable fun ω => m * (sampleMean (fun i => X i ω) n)⁻¹ := fun n =>
    measurable_const.mul (measurable_sampleMean_comp hX.measurable n).inv
  have hY : TendstoInMeasure P (fun n ω => m * (sampleMean (fun i => X i ω) n)⁻¹) atTop
      (fun _ => 1) :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hYm n).aestronglyMeasurable) hYae
  have hYT := hT.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : Lp ℝ 1 unifP × ℝ => p.2 • p.1) (continuous_snd.smul continuous_fst) hY
    (fun n => (hYm n).aemeasurable)
  have hYT' : TendstoInDistribution (fun n ω => (m * (sampleMean (fun i => X i ω) n)⁻¹) •
      (m⁻¹ • G n ω)) atTop id (fun _ => P) ν :=
    hYT.congr (fun _ => ae_of_all _ fun _ => rfl) (ae_of_all _ fun f => by simp)
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ id hYT' ?_ fun n =>
    (measurable_lorenzProcL1 hX.measurable hint hμ n).aemeasurable
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_measure_sampleMean_eq_zero hX hint hμ) (fun _ => bot_le)
    fun n => measure_mono fun ω hω => ?_
  simp only [mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply, sub_zero] at hω ⊢
  by_contra hne
  rw [lorenzProcL1_of_ne hint hμ hne, smul_smul,
    show m * (sampleMean (fun i => X i ω) n)⁻¹ * m⁻¹ = (sampleMean (fun i => X i ω) n)⁻¹ by
      field_simp, sub_self, norm_zero] at hω
  linarith

/-! ### Identification of the limit -/

/-- The law of the Lorenz limit `𝕃` in `L¹(0, 1)` for the law `μ`: centered Gaussian with
`Cov(Λ(𝕃), Λ'(𝕃)) = E[Λ(ℓ_X) Λ'(ℓ_X)]`, `ℓ` the influence function. -/
structure IsLorenzLawL1 (μ : Measure ℝ) (ν : Measure (Lp ℝ 1 unifP)) : Prop where
  isGaussian : IsGaussian ν
  centered : ∀ L : StrongDual ℝ (Lp ℝ 1 unifP), ∫ f, L f ∂ν = 0
  cov_dual : ∀ L L' : StrongDual ℝ (Lp ℝ 1 unifP), cov[fun f => L f, fun f => L' f; ν] =
    ∫ y, L (ellL1 μ y) * L' (ellL1 μ y) ∂μ

/-- The covariance determines the law. -/
theorem IsLorenzLawL1.unique {ν₁ ν₂ : Measure (Lp ℝ 1 unifP)} (h₁ : IsLorenzLawL1 μ ν₁)
    (h₂ : IsLorenzLawL1 μ ν₂) : ν₁ = ν₂ := by
  have := h₁.isGaussian
  have := h₂.isGaussian
  refine gaussian_ext_of_span Set.univ (fun v hv => ?_)
    (fun w _ => by rw [h₁.centered, h₂.centered])
    (fun w _ w' _ => by rw [h₁.cov_dual, h₂.cov_dual])
  obtain ⟨f, hf⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hv
  exact ⟨f, mem_univ _, hf⟩

/-- **The limit in `L¹(0, 1)`**: under `E X ≠ 0` and `E X² < ∞`, `𝕃_n` converges in
distribution in `L¹(0, 1)` to the law `IsLorenzLawL1 μ`, and every limit law of `𝕃_n` is that
law. -/
theorem lorenz_limit_l1 (hX : IIDSample μ P X) (hμ : ∫ x, x ∂μ ≠ 0) (h2 : MemLp id 2 μ) :
    (∃ ν : Measure (Lp ℝ 1 unifP), ∃ _ : IsGaussian ν, IsLorenzLawL1 μ ν ∧
      TendstoInDistribution (fun n ω => lorenzProcL1 μ (fun i => X i ω) n) atTop id
        (fun _ => P) ν) ∧
    ∀ ν' : Measure (Lp ℝ 1 unifP), ∀ _ : IsProbabilityMeasure ν',
      TendstoInDistribution (fun n ω => lorenzProcL1 μ (fun i => X i ω) n) atTop id
        (fun _ => P) ν' → IsLorenzLawL1 μ ν' := by
  have := hX.isProbabilityMeasure
  have hint : Integrable id μ := h2.integrable one_le_two
  obtain ⟨ν, hG, -, hS, hconv⟩ := lorenz_l1_clt hX hμ h2
  obtain ⟨hi, h0⟩ := integrable_ellL1_and_integral_eq_zero hint
  obtain ⟨hG', hc', hcov'⟩ := isGaussian_cov_of_marginals (Q := μ) (fun y => ellL1 μ y)
    (fun L => ⟨L.comp_memLp' (memLp_two_ellL1 hint h2), by
      rw [L.integral_comp_comm hi, h0, map_zero]⟩)
    (map_dual_eq_gaussianReal_ellL1 hX h2 hS)
  have hlaw : IsLorenzLawL1 μ ν := ⟨hG', hc', hcov'⟩
  refine ⟨⟨ν, hG, hlaw, hconv⟩, fun ν' _ h' => ?_⟩
  have e := tendsto_nhds_unique h'.tendsto hconv.tendsto
  have e' : ν' = ν := by simpa [Measure.map_id] using congrArg Subtype.val e
  rw [e']
  exact hlaw

/-! ### Necessity -/

omit [IsProbabilityMeasure P] in
/-- For `X ≥ 0` `μ`-almost surely, the quantile is nonnegative on `(0, ∞)`. -/
theorem quantileFn_cdf_nonneg [IsProbabilityMeasure μ] (hpos : ∀ᵐ x ∂μ, 0 ≤ x) {v : ℝ}
    (hv : 0 < v) : 0 ≤ quantileFn (cdf μ) v := by
  refine Real.sInf_nonneg fun x hx => ?_
  by_contra h
  push Not at h
  have e : μ (Iic x) = 0 := by
    refine measure_mono_null (fun y hy => ?_) (ae_iff.mp hpos)
    simp only [mem_Iic, mem_ofPred_eq, not_le] at hy ⊢
    exact lt_of_le_of_lt hy h
  have hx' : v ≤ cdf μ x := hx
  rw [cdf_eq_real, measureReal_def, e, ENNReal.toReal_zero] at hx'
  linarith

omit [IsProbabilityMeasure P] in
/-- `a = ∫_0^1 L > 0` for `X ≥ 0` `μ`-almost surely with `0 < E X < ∞`. -/
theorem integral_lorenzK_pos [IsProbabilityMeasure μ] (hpos : ∀ᵐ x ∂μ, 0 ≤ x)
    (hint : Integrable id μ) (hμ : 0 < ∫ x, x ∂μ) :
    0 < ∫ v in Ioo (0 : ℝ) 1, lorenzK (cdf μ) v := by
  set F := cdf μ
  have hF := isIntegrableCDF_cdf hint
  have hμ1 : intQuantileFn F 1 = ∫ x, x ∂μ := genLorenz_one hint
  have hc := continuousOn_intQuantileFn hF 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hc ((∫ x, x ∂μ) / 2)
    (by positivity)
  set c := max 0 (1 - δ / 2) with hcdef
  have hc1 : c < 1 := max_lt one_pos (by linarith)
  have hc0 : 0 ≤ c := le_max_left _ _
  have hnn : ∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ lorenzK F v := by
    intro v hv
    rw [lorenzK_of_mem hv, lorenzFn, hμ1]
    refine div_nonneg ?_ hμ.le
    rw [intQuantileFn, intervalIntegral.integral_of_le hv.1.le]
    exact setIntegral_nonneg measurableSet_Ioc fun w hw => quantileFn_cdf_nonneg hpos hw.1
  have hlow : ∀ v ∈ Ioo c 1, (1 / 2 : ℝ) ≤ lorenzK F v := by
    intro v hv
    have hv01 : v ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hc0 hv.1, hv.2⟩
    rw [lorenzK_of_mem hv01, lorenzFn, hμ1, le_div_iff₀ hμ]
    have hd : dist v 1 < δ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith [hv.2])]
      linarith [le_max_right 0 (1 - δ / 2), hv.1]
    have h1 := hball ⟨hv01.1.le, hv01.2.le⟩ hd
    rw [Real.dist_eq, hμ1] at h1
    linarith [(abs_lt.mp h1).1]
  have hint' : IntegrableOn (lorenzK F) (Ioo 0 1) :=
    memLp_one_iff_integrable.mp (memLp_lorenzK (integrableOn_genLorenz_of_integrable hint))
  calc (0 : ℝ) < (1 - c) * (1 / 2) := by nlinarith
    _ = ∫ v in Ioo c 1, (1 / 2 : ℝ) := by
        rw [setIntegral_const, measureReal_def, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    _ ≤ ∫ v in Ioo c 1, lorenzK F v :=
        setIntegral_mono_on (integrableOn_const (by simp))
          (hint'.mono_set (Ioo_subset_Ioo_left hc0)) measurableSet_Ioo hlow
    _ ≤ ∫ v in Ioo (0 : ℝ) 1, lorenzK F v :=
        setIntegral_mono_set hint' (ae_restrict_of_forall_mem measurableSet_Ioo hnn)
          (Ioo_subset_Ioo_left hc0).eventuallyLE

omit [IsProbabilityMeasure P] in
theorem primL1_lorenzL1_one [IsProbabilityMeasure μ] (hint : Integrable id μ) :
    primL1 (lorenzL1 μ) 1 = ∫ v in Ioo (0 : ℝ) 1, lorenzK (cdf μ) v := by
  rw [lorenzL1, lorenzLp_eq_toLp (memLp_lorenzFn (integrableOn_genLorenz_of_integrable hint)),
    primL1_toLp]
  refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
  exact (lorenzK_of_mem hv).symm

omit [IsProbabilityMeasure P] in
/-- `∫_0^1 𝕃_n = primL1 (𝕃_n) 1`. -/
theorem primL1_lorenzProcL1_one [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (x : ℕ → ℝ) (n : ℕ) :
    primL1 (lorenzProcL1 μ x n) 1 = ∫ u in Ioo (0 : ℝ) 1, lorenzProc μ x n u := by
  rw [lorenzProcL1, lorenzLpOf_eq_toLp (integrableOn_genLorenz_of_integrable hint), primL1_toLp]
  rfl

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
/-- The area identity `X̄_n ∫_0^1 𝕃_n = ∫_0^1 W_n - a V_n`, `a = ∫_0^1 L`,
`V_n = normSum X (E X) n ω`, at every `ω` where the observations are nonnegative. -/
theorem lorenz_area_identity [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (hμ : ∫ x, x ∂μ ≠ 0) (n : ℕ) {ω : Ω} (hpos : ∀ i, 0 ≤ X i ω) :
    sampleMean (fun i => X i ω) n * primL1 (lorenzProcL1 μ (fun i => X i ω) n) 1 =
      primL1 (iqProcL1 μ (fun i => X i ω) n) 1 -
        normSum X (∫ x, x ∂μ) n ω * primL1 (lorenzL1 μ) 1 := by
  have h := congrArg (fun f => primL1 f 1) (sampleMean_smul_lorenzProcL1 hint hμ n hpos)
  simpa only [map_smul, map_sub, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
    smul_eq_mul] using h

/-- Under a finite mean and `E[X₋²] < ∞`, `∫_0^1 W_n = primL1 (W_n) 1` is tight (by
`primitive_l1`). -/
theorem isTightMeasureSet_primL1_iqProcL1_one (hX : IIDSample μ P X) (hint : Integrable id μ)
    (h2 : LeftSecondMoment μ) :
    IsTightMeasureSet (range fun n =>
      P.map fun ω => primL1 (iqProcL1 μ (fun i => X i ω) n) 1) := by
  have := hX.isProbabilityMeasure
  obtain ⟨-, ν, _, -, hconv⟩ := primitive_l1 hX h2 (condC2_of_integrable hint)
  have ht := isTightMeasureSet_range_map_of_tendstoInDistribution
    (measurable_iqProcL1 μ hX.measurable) hconv
  exact IsTightMeasureSet.range_map_comp (f := fun g : Lp ℝ 1 unifP => primL1 g 1)
    (measurable_iqProcL1 μ hX.measurable) ht
    ((continuous_eval_const (1 : unitInterval)).comp primL1.continuous)

/-- `X̄_n` is tight (it converges almost surely). -/
theorem isTightMeasureSet_sampleMean (hX : IIDSample μ P X) (hint : Integrable id μ) :
    IsTightMeasureSet (range fun n => P.map fun ω => sampleMean (fun i => X i ω) n) := by
  have h := (tendstoInMeasure_sampleMean hX hint).tendstoInDistribution
    (fun n => (measurable_sampleMean_comp hX.measurable n).aemeasurable)
  exact isTightMeasureSet_range_map_of_tendstoInDistribution
    (fun n => measurable_sampleMean_comp hX.measurable n) h

/-- **Necessity**: for `X ≥ 0` `μ`-almost surely with `0 < E X < ∞`, if `∫_0^1 𝕃_n` is tight, then
`E X² < ∞`. -/
theorem memLp_two_of_isTightMeasureSet_lorenzArea (hX : IIDSample μ P X)
    (hpos : ∀ᵐ x ∂μ, 0 ≤ x) (hint : Integrable id μ) (hμ : 0 < ∫ x, x ∂μ)
    (h : IsTightMeasureSet (range fun n =>
      P.map fun ω => primL1 (lorenzProcL1 μ (fun i => X i ω) n) 1)) :
    MemLp id 2 μ := by
  have := hX.isProbabilityMeasure
  set m := ∫ x, x ∂μ with hmdef
  set a := primL1 (lorenzL1 μ) 1 with hadef
  have ha : 0 < a := by
    rw [hadef, primL1_lorenzL1_one hint]
    exact integral_lorenzK_pos hpos hint hμ
  have hev : Continuous fun g : Lp ℝ 1 unifP => primL1 g 1 :=
    (continuous_eval_const (1 : unitInterval)).comp primL1.continuous
  have hUm : ∀ n, Measurable fun ω => primL1 (iqProcL1 μ (fun i => X i ω) n) 1 := fun n =>
    hev.measurable.comp (measurable_iqProcL1 μ hX.measurable n)
  have hAm : ∀ n, Measurable fun ω => primL1 (lorenzProcL1 μ (fun i => X i ω) n) 1 := fun n =>
    hev.measurable.comp (measurable_lorenzProcL1 hX.measurable hint hμ.ne' n)
  have hSm : ∀ n, Measurable fun ω => sampleMean (fun i => X i ω) n := fun n =>
    measurable_sampleMean_comp hX.measurable n
  have hU := isTightMeasureSet_primL1_iqProcL1_one hX hint (leftSecondMoment_of_ae_nonneg hpos)
  have hprod := isTightMeasureSet_range_map_mul hSm hAm (isTightMeasureSet_sampleMean hX hint) h
  have hdiff := isTightMeasureSet_range_map_sub hUm (fun n => (hSm n).mul (hAm n)) hU hprod
  have e : ∀ n, (fun ω => primL1 (iqProcL1 μ (fun i => X i ω) n) 1 -
      sampleMean (fun i => X i ω) n * primL1 (lorenzProcL1 μ (fun i => X i ω) n) 1) =ᵐ[P]
      fun ω => a * normSum X m n ω := fun n => by
    filter_upwards [ae_forall_nonneg_of_iidSample hX hpos] with ω hω
    rw [lorenz_area_identity hint hμ.ne' n hω, hadef]
    ring
  have hV := isTightMeasureSet_range_map_of_const_mul (measurable_normSum hX.measurable m)
    ha.ne' (isTightMeasureSet_range_map_congr_ae hdiff e)
  rw [hmdef, ← integral_zero_of_iidSample hX] at hV
  have hX2 := memLp_two_of_isTightMeasureSet hX.indep hX.identDistrib hX.measurable hV
  have hmap : MemLp id 2 (P.map (X 0)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id (hX.measurable 0).aemeasurable).mpr hX2
  rwa [hX.map_eq] at hmap

/-! ### Equivalence in the integral norms -/

/-- **Exactness of the Lorenz process in the integral norms.** For an i.i.d. sample with law `μ`,
`X ≥ 0` `μ`-almost surely and `0 < E X < ∞`, the following are equivalent: (i) `E X² < ∞`; (ii)
`𝕃_n` converges in distribution in `L¹(0, 1)`; (iii) `𝕃_n` is tight in `L¹(0, 1)`; (iv) `𝕃_n`
converges in distribution in `A(0, 1)` (primitives in `C([0, 1])`); (v) `𝕃_n` is tight in `A(0, 1)`;
(vi) `∫_0^1 𝕃_n` is tight. The limit is identified in `lorenz_limit_l1`. -/
theorem lorenz_exact_integral (hX : IIDSample μ P X) (hpos : ∀ᵐ x ∂μ, 0 ≤ x)
    (hint : Integrable id μ) (hμ : 0 < ∫ x, x ∂μ) :
    List.TFAE
      [MemLp id 2 μ,
        ∃ ν : Measure (Lp ℝ 1 unifP), ∃ _ : IsProbabilityMeasure ν,
          TendstoInDistribution (fun n ω => lorenzProcL1 μ (fun i => X i ω) n) atTop id
            (fun _ => P) ν,
        IsTightMeasureSet (range fun n => P.map fun ω => lorenzProcL1 μ (fun i => X i ω) n),
        ∃ ν : Measure C(unitInterval, ℝ), ∃ _ : IsProbabilityMeasure ν,
          TendstoInDistribution (fun n ω => primL1 (lorenzProcL1 μ (fun i => X i ω) n)) atTop
            id (fun _ => P) ν,
        IsTightMeasureSet (range fun n =>
          P.map fun ω => primL1 (lorenzProcL1 μ (fun i => X i ω) n)),
        IsTightMeasureSet (range fun n =>
          P.map fun ω => primL1 (lorenzProcL1 μ (fun i => X i ω) n) 1)] := by
  have := hX.isProbabilityMeasure
  have hm : ∀ n, Measurable fun ω => lorenzProcL1 μ (fun i => X i ω) n :=
    measurable_lorenzProcL1 hX.measurable hint hμ.ne'
  have hpm : ∀ n, Measurable fun ω => primL1 (lorenzProcL1 μ (fun i => X i ω) n) := fun n =>
    primL1.continuous.measurable.comp (hm n)
  tfae_have 1 → 2 := fun h2 => by
    obtain ⟨ν, hG, -, -, hconv⟩ := lorenz_l1_clt hX hμ.ne' h2
    exact ⟨ν, inferInstance, hconv⟩
  tfae_have 2 → 3 := by
    rintro ⟨ν, _, hconv⟩
    exact isTightMeasureSet_range_map_of_tendstoInDistribution hm hconv
  tfae_have 2 → 4 := by
    rintro ⟨ν, _, hconv⟩
    have h := hconv.continuous_comp primL1.continuous
    exact ⟨ν.map (primL1 ∘ id), inferInstance, Core.tendstoInDistribution_map_id h⟩
  tfae_have 4 → 5 := by
    rintro ⟨ν, _, hconv⟩
    exact isTightMeasureSet_range_map_of_tendstoInDistribution hpm hconv
  tfae_have 3 → 5 := fun h =>
    IsTightMeasureSet.range_map_comp (f := fun g : Lp ℝ 1 unifP => primL1 g) hm h
      primL1.continuous
  tfae_have 5 → 6 := fun h =>
    IsTightMeasureSet.range_map_comp (f := fun g : C(unitInterval, ℝ) => g 1) hpm h
      (continuous_eval_const (1 : unitInterval))
  tfae_have 6 → 1 := memLp_two_of_isTightMeasureSet_lorenzArea hX hpos hint hμ
  tfae_finish

/-- `lorenz_exact_integral` under pointwise nonnegativity `X i ω ≥ 0`. -/
theorem lorenz_exact_integral_of_forall_nonneg (hX : IIDSample μ P X) (hpos : ∀ i ω, 0 ≤ X i ω)
    (hint : Integrable id μ) (hμ : 0 < ∫ x, x ∂μ) :
    List.TFAE
      [MemLp id 2 μ,
        ∃ ν : Measure (Lp ℝ 1 unifP), ∃ _ : IsProbabilityMeasure ν,
          TendstoInDistribution (fun n ω => lorenzProcL1 μ (fun i => X i ω) n) atTop id
            (fun _ => P) ν,
        IsTightMeasureSet (range fun n => P.map fun ω => lorenzProcL1 μ (fun i => X i ω) n),
        ∃ ν : Measure C(unitInterval, ℝ), ∃ _ : IsProbabilityMeasure ν,
          TendstoInDistribution (fun n ω => primL1 (lorenzProcL1 μ (fun i => X i ω) n)) atTop
            id (fun _ => P) ν,
        IsTightMeasureSet (range fun n =>
          P.map fun ω => primL1 (lorenzProcL1 μ (fun i => X i ω) n)),
        IsTightMeasureSet (range fun n =>
          P.map fun ω => primL1 (lorenzProcL1 μ (fun i => X i ω) n) 1)] := by
  have hpos' : ∀ᵐ x ∂μ, 0 ≤ x := by
    rw [← hX.map_eq]
    exact (ae_map_iff (hX.measurable 0).aemeasurable
      (measurableSet_le measurable_const measurable_id)).mpr (ae_of_all _ (hpos 0))
  exact lorenz_exact_integral hX hpos' hint hμ

end Process

end QuantileProcess.IntegratedQuantile
