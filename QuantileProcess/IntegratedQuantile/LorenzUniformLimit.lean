/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.LorenzUniform
import QuantileProcess.IntegratedQuantile.EmpiricalBridge
import QuantileProcess.Core.Weak.TightSequence

/-!
# The uniform limit of the Lorenz process: endpoints and covariance

* `ae_mem_of_tendstoInDistribution_of_forall_mem`: a weak limit of random elements that all lie
  in a closed set is concentrated on that set (portmanteau).
* `lorenz_uniform_limit_endpoints`: every limit law of `𝕃_n` in `C([0, 1])` is concentrated on
  paths vanishing at both endpoints, `∀ᵐ g ∂ν, g 0 = 0 ∧ g 1 = 0`.
* `lorenz_exact_uniform_limit_cov`: under `E X² < ∞`, `E X ≠ 0` and continuity of `Q` on `(0, 1)`
  (as in `lorenz_exact_uniform_limit`), the uniform limit `𝕃 = (W - W(1) L)/E X` of `𝕃_n` is
  centered, has paths vanishing at both endpoints almost surely, and has the pointwise covariance
  `Cov(𝕃(u), 𝕃(v)) = E[ℓ_X(u) ℓ_X(v)]` for all `u, v ∈ [0, 1]`, with `ℓ_x = (ψ_x - L (x - E X))/E X`
  the influence function (`ellL`, which is `0` at the endpoints).

The covariance is computed from that of `W = -Z ∘ Q` (`quantile_clt`):
`Cov(W(u), W(v)) = Cov(h_{Q(u)}(X), h_{Q(v)}(X))`, where `h_{Q(u)}(x) - E h_{Q(u)}(X) = ψ_x(u)`
for `u ∈ (0, 1)` and `h_{Q(1)}(X) - E h_{Q(1)}(X) = X - E X` almost surely.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal NNReal

/-! ### Real-valued bilinear expansion -/

/-- `∫ (a - p b)(c - q d) = ∫ ac - q ∫ ad - p ∫ bc + p q ∫ bd` for square-integrable `a, b, c, d`. -/
theorem integral_sub_mul_mul_sub_mul {α : Type*} [MeasurableSpace α] {m : Measure α}
    {a b c d : α → ℝ} (ha : MemLp a 2 m) (hb : MemLp b 2 m) (hc : MemLp c 2 m)
    (hd : MemLp d 2 m) (p q : ℝ) :
    ∫ x, (a x - p * b x) * (c x - q * d x) ∂m =
      ∫ x, a x * c x ∂m - q * ∫ x, a x * d x ∂m - p * ∫ x, b x * c x ∂m +
        p * q * ∫ x, b x * d x ∂m := by
  have i1 : Integrable (fun x => a x * c x) m := ha.integrable_mul hc
  have i2 : Integrable (fun x => a x * d x) m := ha.integrable_mul hd
  have i3 : Integrable (fun x => b x * c x) m := hb.integrable_mul hc
  have i4 : Integrable (fun x => b x * d x) m := hb.integrable_mul hd
  have e : (fun x => (a x - p * b x) * (c x - q * d x)) = fun x =>
      a x * c x - q * (a x * d x) - p * (b x * c x) + p * q * (b x * d x) := by
    funext x
    ring
  have i12 : Integrable (fun x => a x * c x - q * (a x * d x)) m := i1.sub (i2.const_mul q)
  have i123 : Integrable (fun x => a x * c x - q * (a x * d x) - p * (b x * c x)) m :=
    i12.sub (i3.const_mul p)
  rw [e, integral_add i123 (i4.const_mul _), integral_sub i12 (i3.const_mul p),
    integral_sub i1 (i2.const_mul q), integral_const_mul, integral_const_mul, integral_const_mul]

/-! ### The index functions at the quantiles -/

section Law

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- For `x` in the support, `h_{β_F}(x) - E h_{β_F}(X) = x - E X`, `β_F` the upper endpoint. -/
theorem hIdx_upperEnd_sub_integral (hint : Integrable id μ) {x : ℝ}
    (hx : InSupport (cdf μ) x) :
    hIdx (upperEnd (cdf μ)) x - ∫ y, hIdx (upperEnd (cdf μ)) y ∂μ = x - ∫ y, y ∂μ := by
  by_cases hb : upperEnd (cdf μ) = ⊤
  · simp [hb]
  have hb' : upperEnd (cdf μ) = ((upperEnd (cdf μ)).toReal : EReal) :=
    (EReal.coe_toReal hb (ne_bot_of_le_ne_bot (EReal.coe_ne_bot x) hx.2)).symm
  have hlin : ∀ z : ℝ, InSupport (cdf μ) z → hIdx (upperEnd (cdf μ)) z =
      z - (if (upperEnd (cdf μ)).toReal < 0 then (upperEnd (cdf μ)).toReal else 0) :=
    fun z hz => by
      have hle : z ≤ (upperEnd (cdf μ)).toReal := by
        have := hz.2
        rw [hb'] at this
        exact EReal.coe_le_coe_iff.mp this
      rw [hb', hIdx_coe, min_eq_left hle, EReal.toReal_coe]
  have hint' : Integrable (fun y : ℝ => y) μ := hint
  rw [hlin x hx, integral_congr_ae ((ae_inSupport hint).mono fun y hy => hlin y hy),
    integral_sub hint' (integrable_const _), integral_const, probReal_univ, one_smul]
  ring

/-- `h_{Q(u)}(x) - E h_{Q(u)}(X) = ψ_x(u)` for `u ∈ (0, 1)`. -/
theorem hIdx_extQuantile_sub_integral (hint : Integrable id μ) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    hIdx (extQuantile (cdf μ) u) x - ∫ y, hIdx (extQuantile (cdf μ) u) y ∂μ = psiL μ x u := by
  have hmin : Integrable (fun y => min y (quantileFn (cdf μ) u)) μ :=
    hint.inf (integrable_const _)
  rw [extQuantile_of_mem hu, psiL_of_mem hu]
  simp only [hIdx_coe]
  rw [integral_sub hmin (integrable_const _), integral_const, probReal_univ, one_smul]
  ring

end Law

/-! ### The Lorenz process -/

section Process

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} {X : ℕ → Ω → ℝ}

/-- **Endpoints of the uniform limit.** Under `E|X| < ∞` and `E X ≠ 0`, every limit law `ν` of `𝕃_n`
in `C([0, 1])` is concentrated on paths vanishing at both endpoints. -/
theorem lorenz_uniform_limit_endpoints [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (hμ : ∫ x, x ∂μ ≠ 0) {ν : Measure C(unitInterval, ℝ)} [IsProbabilityMeasure ν]
    (hconv : TendstoInDistribution (fun n ω => lorenzProcC μ (fun i => X i ω) n) atTop id
      (fun _ => P) ν) :
    ∀ᵐ g ∂ν, g 0 = 0 ∧ g 1 = 0 := by
  have hC : IsClosed {g : C(unitInterval, ℝ) | g 0 = 0 ∧ g 1 = 0} :=
    (isClosed_eq (continuous_eval_const 0) continuous_const).inter
      (isClosed_eq (continuous_eval_const 1) continuous_const)
  exact ae_mem_of_tendstoInDistribution_of_forall_mem hconv hC fun n ω =>
    ⟨lorenzProcC_apply_zero μ _ n, lorenzProcC_apply_one hint hμ _ n⟩

omit [IsProbabilityMeasure P] in
/-- For an i.i.d. sample with law `μ`, `E h_e(X_0)` on `(Ω, P)` is the mean under `μ`. -/
theorem integral_hIdx_comp_eq (hX : IIDSample μ P X) (e : EReal) :
    ∫ ω, hIdx e (X 0 ω) ∂P = ∫ y, hIdx e y ∂μ := by
  have h := integral_map (μ := P) (f := hIdx e) (hX.measurable 0).aemeasurable
    (continuous_hIdx_right e).aestronglyMeasurable
  rw [hX.map_eq] at h
  exact h.symm

/-- **The uniform limit, its endpoints and its covariance.** Under `E X² < ∞`, `E X ≠ 0` and
continuity of `Q` on `(0, 1)`, with `ν_W` the centered Gaussian limit of `W_n` (the law of
`W = -Z ∘ Q`), `𝕃_n` converges in distribution in `C([0, 1])` to the law of `𝕃 = (W - W(1) L)/E X`
(`lorenzMapC`), which is centered Gaussian, has paths vanishing at both endpoints almost surely, and
has the pointwise covariance `Cov(𝕃(u), 𝕃(v)) = E[ℓ_X(u) ℓ_X(v)]` for all `u, v ∈ [0, 1]`, with `ℓ`
the influence function (`ellL`). -/
theorem lorenz_exact_uniform_limit_cov
 (hX : IIDSample μ P X) (hint : Integrable id μ)
    (hμ : ∫ x, x ∂μ ≠ 0) (h2 : MemLp id 2 μ) (hQ : ContinuousOn (quantileFn (cdf μ)) (Ioo 0 1)) :
    ∃ νW : Measure C(unitInterval, ℝ), ∃ _ : IsGaussian νW,
      TendstoInDistribution (fun n ω => iqProcC μ (fun i => X i ω) n) atTop id (fun _ => P) νW ∧
      IsGaussian (νW.map (lorenzMapC (cdf μ))) ∧
      TendstoInDistribution (fun n ω => lorenzProcC μ (fun i => X i ω) n) atTop id (fun _ => P)
        (νW.map (lorenzMapC (cdf μ))) ∧
      (∀ᵐ g ∂(νW.map (lorenzMapC (cdf μ))), g 0 = 0 ∧ g 1 = 0) ∧
      (∀ u : unitInterval, ∫ g, g u ∂(νW.map (lorenzMapC (cdf μ))) = 0) ∧
      (∀ u v : unitInterval,
        ∫ g, g u * g v ∂(νW.map (lorenzMapC (cdf μ))) = ∫ y, ellL μ y u * ellL μ y v ∂μ) ∧
      (∀ u v : unitInterval,
        cov[fun g => g u, fun g => g v; νW.map (lorenzMapC (cdf μ))] =
          ∫ y, ellL μ y u * ellL μ y v ∂μ) := by
  have := hX.isProbabilityMeasure
  have hF := isIntegrableCDF_cdf hint
  have hX2 := memLp_two_zero_of_iidSample hX h2
  obtain ⟨νZ, hGZ, -, -, -, hqc, hGV, hcV, hcov⟩ := quantile_clt hX
    (integrable_zero_of_iidSample hX hint) hX2 hQ
  set νW := νZ.map (negComp (extQuantileC (cdf μ))) with hνW
  have hW : TendstoInDistribution (fun n ω => iqProcC μ (fun i => X i ω) n) atTop id
      (fun _ => P) νW :=
    tendstoInDistribution_id_of hνW.symm hqc
  set M := lorenzMapC (cdf μ) with hM
  have hL := lorenz_uniform_of_tendsto hX hint hμ hW
  have hend := lorenz_uniform_limit_endpoints hint hμ hL
  have hi2 : ∀ v : unitInterval, MemLp (fun g : C(unitInterval, ℝ) => g v) 2 νW := fun v =>
    IsGaussian.memLp_dual νW (ContinuousMap.evalCLM ℝ v) 2 (by norm_num)
  have hi : ∀ v : unitInterval, Integrable (fun g : C(unitInterval, ℝ) => g v) νW := fun v =>
    (hi2 v).integrable one_le_two
  have hMapp : ∀ (w : C(unitInterval, ℝ)) (u : unitInterval),
      M w u = (∫ x, x ∂μ)⁻¹ * (w u - lorenzFn (cdf μ) u * w 1) := fun w u => by
    simp only [hM, lorenzMapC_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
      smul_eq_mul, lorenzFnC_apply hF]
    rw [intQuantileFn_cdf_one hint]
    ring
  -- centered
  have hcent : ∀ u : unitInterval, ∫ g, g u ∂(νW.map M) = 0 := fun u => by
    rw [integral_map M.continuous.measurable.aemeasurable
      (continuous_eval_const u).aestronglyMeasurable]
    simp only [hMapp]
    rw [integral_const_mul, integral_sub (hi u) ((hi 1).const_mul _), integral_const_mul,
      hcV u, hcV 1]
    simp
  -- endpoint values vanish
  have hend' : ∀ u : unitInterval, (u : ℝ) ∉ Ioo (0 : ℝ) 1 → ∀ᵐ g ∂(νW.map M), g u = 0 := by
    intro u hu
    have hu' : u = 0 ∨ u = 1 := by
      rcases eq_or_lt_of_le u.2.1 with h0 | h0
      · exact Or.inl (Subtype.ext h0.symm)
      rcases eq_or_lt_of_le u.2.2 with h1 | h1
      · exact Or.inr (Subtype.ext h1)
      exact absurd ⟨h0, h1⟩ hu
    filter_upwards [hend] with g hg
    rcases hu' with rfl | rfl
    · exact hg.1
    · exact hg.2
  have hell0 : ∀ (u : unitInterval), (u : ℝ) ∉ Ioo (0 : ℝ) 1 → ∀ x, ellL μ x u = 0 :=
    fun u hu x => by simp [ellL, psiL, lorenzK, hu]
  -- the pointwise covariance, on `(Ω, P)`
  have hmainP : ∀ u v : unitInterval, ∫ g, g u * g v ∂(νW.map M) =
      ∫ ω, ellL μ (X 0 ω) u * ellL μ (X 0 ω) v ∂P := by
    intro u v
    by_cases hu : (u : ℝ) ∈ Ioo (0 : ℝ) 1
    · by_cases hv : (v : ℝ) ∈ Ioo (0 : ℝ) 1
      · -- the model side
        set ξ : unitInterval → Ω → ℝ := fun s ω => hIdx (extQuantile (cdf μ) s) (X 0 ω)
          with hξ
        set a : unitInterval → Ω → ℝ := fun s ω => ξ s ω - ∫ ω', ξ s ω' ∂P with ha
        have ha2 : ∀ s, MemLp (a s) 2 P := fun s =>
          (memLp_hIdx (hX.measurable 0) hX2 (extQuantile (cdf μ) s)).sub
            (memLp_const (∫ ω', ξ s ω' ∂P))
        have hC : ∀ s t, ∫ ω, a s ω * a t ω ∂P = cov[ξ s, ξ t; P] := fun _ _ => rfl
        have hpsi : ∀ s : unitInterval, (s : ℝ) ∈ Ioo (0 : ℝ) 1 →
            ∀ ω, psiL μ (X 0 ω) s = a s ω := fun s hs ω => by
          show psiL μ (X 0 ω) s = hIdx (extQuantile (cdf μ) s) (X 0 ω) -
            ∫ ω', hIdx (extQuantile (cdf μ) s) (X 0 ω') ∂P
          rw [integral_hIdx_comp_eq hX]
          exact (hIdx_extQuantile_sub_integral hint hs (X 0 ω)).symm
        have hone : ∀ᵐ ω ∂P, X 0 ω - ∫ x, x ∂μ = a 1 ω := by
          filter_upwards [ae_all_inSupport hX hint] with ω hω
          show X 0 ω - ∫ x, x ∂μ = hIdx (extQuantile (cdf μ) ((1 : unitInterval) : ℝ)) (X 0 ω) -
            ∫ ω', hIdx (extQuantile (cdf μ) ((1 : unitInterval) : ℝ)) (X 0 ω') ∂P
          rw [integral_hIdx_comp_eq hX, Set.Icc.coe_one, extQuantile_one]
          exact (hIdx_upperEnd_sub_integral hint (hω 0)).symm
        have hlhs : ∫ g, g u * g v ∂(νW.map M) = ((∫ x, x ∂μ)⁻¹ * (∫ x, x ∂μ)⁻¹) *
            (cov[ξ u, ξ v; P] - lorenzFn (cdf μ) v * cov[ξ u, ξ 1; P] -
              lorenzFn (cdf μ) u * cov[ξ 1, ξ v; P] +
              lorenzFn (cdf μ) u * lorenzFn (cdf μ) v * cov[ξ 1, ξ 1; P]) := by
          have hmeas : AEStronglyMeasurable (fun g : C(unitInterval, ℝ) => g u * g v)
              (νW.map M) :=
            ((continuous_eval_const u).mul (continuous_eval_const v)).aestronglyMeasurable
          rw [integral_map M.continuous.measurable.aemeasurable hmeas]
          have e : (fun w : C(unitInterval, ℝ) => M w u * M w v) = fun w =>
              ((∫ x, x ∂μ)⁻¹ * (∫ x, x ∂μ)⁻¹) *
                ((w u - lorenzFn (cdf μ) u * w 1) * (w v - lorenzFn (cdf μ) v * w 1)) := by
            funext w
            rw [hMapp, hMapp]
            ring
          rw [e, integral_const_mul,
            integral_sub_mul_mul_sub_mul (hi2 u) (hi2 1) (hi2 v) (hi2 1), hcov, hcov, hcov, hcov]
        have hrhs : ∫ ω, ellL μ (X 0 ω) u * ellL μ (X 0 ω) v ∂P =
            ((∫ x, x ∂μ)⁻¹ * (∫ x, x ∂μ)⁻¹) *
            (cov[ξ u, ξ v; P] - lorenzFn (cdf μ) v * cov[ξ u, ξ 1; P] -
              lorenzFn (cdf μ) u * cov[ξ 1, ξ v; P] +
              lorenzFn (cdf μ) u * lorenzFn (cdf μ) v * cov[ξ 1, ξ 1; P]) := by
          have e : (fun ω => ellL μ (X 0 ω) u * ellL μ (X 0 ω) v) =ᵐ[P] fun ω =>
              ((∫ x, x ∂μ)⁻¹ * (∫ x, x ∂μ)⁻¹) *
                ((a u ω - lorenzFn (cdf μ) u * a 1 ω) * (a v ω - lorenzFn (cdf μ) v * a 1 ω)) := by
            filter_upwards [hone] with ω hω
            simp only [ellL, lorenzK_of_mem hu, lorenzK_of_mem hv, hpsi u hu ω, hpsi v hv ω]
            rw [hω]
            ring
          rw [integral_congr_ae e, integral_const_mul,
            integral_sub_mul_mul_sub_mul (ha2 u) (ha2 1) (ha2 v) (ha2 1), hC, hC, hC, hC]
        rw [hlhs, hrhs]
      · have hz : (fun g : C(unitInterval, ℝ) => g u * g v) =ᵐ[νW.map M] 0 := by
          filter_upwards [hend' v hv] with g hg
          simp [hg]
        rw [integral_congr_ae hz]
        simp [hell0 v hv]
    · have hz : (fun g : C(unitInterval, ℝ) => g u * g v) =ᵐ[νW.map M] 0 := by
        filter_upwards [hend' u hu] with g hg
        simp [hg]
      rw [integral_congr_ae hz]
      simp [hell0 u hu]
  -- the change of variables to `μ`
  have hmain : ∀ u v : unitInterval, ∫ g, g u * g v ∂(νW.map M) =
      ∫ y, ellL μ y u * ellL μ y v ∂μ := by
    intro u v
    have hm : ∀ s : ℝ, Measurable fun y => ellL μ y s := fun s =>
      (measurable_uncurry_ellL hint).comp (measurable_id.prodMk measurable_const)
    have h := integral_map (μ := P) (f := fun y => ellL μ y u * ellL μ y v)
      (hX.measurable 0).aemeasurable ((hm u).mul (hm v)).aestronglyMeasurable
    rw [hX.map_eq] at h
    rw [hmainP u v, h]
  refine ⟨νW, hGV, hW, inferInstance, hL, hend, hcent, hmain, fun u v => ?_⟩
  rw [covariance, hcent u, hcent v]
  simp only [sub_zero]
  exact hmain u v

end Process

end QuantileProcess.IntegratedQuantile
