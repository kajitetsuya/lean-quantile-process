/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.TailsKMoment
import QuantileProcess.IntegratedQuantile.TailsGamma
import QuantileProcess.IntegratedQuantile.TailsAlexLinear
import QuantileProcess.IntegratedQuantile.EmpiricalCLT
import QuantileProcess.IntegratedQuantile.UniformExact
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Convergence of the integrated quantile process in `A(0, 1)`

`A(0, 1)` is represented by primitives: `W_n ↦ U_n = ∫_0^· W_n ∈ C₀([0, 1])`, with
`U_n = primL1 (iqProcL1 μ x n)`, where `W_n = √n (GL_n - GL)` is the integrated quantile process.
For a measurable sample, `U_n` is a Borel random element of `C([0, 1])`
(`measurable_primL1_iqProcL1`).

* `tendstoInMeasure_iqProcL1_sub_linL1_of_C3`: under (W) and (R3),
  `W_n - n^{-1/2} ∑_{i<n} ψ_{X_i} → 0` in probability in `L¹(0, 1)`.
* `primitive_alexiewicz`: if `E[K(X₁)²] < ∞`, then `U_n` converges in distribution in
  `C([0, 1])` to a centered Gaussian law concentrated on `C₀([0, 1])`, with `U(1) ~ N(0, Var K(X₁))`.
  The proof uses the Donsker theorem for VC classes (`DonskerVCContinuous`, proved as
  `External.donskerVCContinuous`).

Proof of `primitive_alexiewicz`. With `Z_i = K(X_i)`, the hypothesis `E[K(X₁)²] < ∞` is the
hypothesis of the empirical central limit theorem for the `Z_i`, so the primitive `J𝔽_n` of their
empirical process converges in `C(EReal, ℝ)` to a centered Gaussian `Z`. The primitive of the
linear part of the exact decomposition is `Γ(J𝔽_n)`, with `Γ = gammaC (K ∘ Q)` a contraction from
`C(EReal, ℝ)` into `C₀([0, 1])`. The remainder is controlled in `L¹(0, 1)` under (R3), and
`‖U_n - Γ(J𝔽_n)‖_∞ ≤ ‖R_n‖_{L¹(0,1)}`. The endpoint variance comes from the covariance of `Z`:
`U(1) = -Z(sup K ∘ Q)` and `h_{sup K∘Q}(Z₁) = Z₁ - c` almost surely.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

/-! ### Auxiliary facts -/

/-- For `z ≤ t` in `EReal`, `h_t(z) = z - min(t, 0)`. -/
theorem hIdx_eq_sub_of_coe_le {t : EReal} {z : ℝ} (h : (z : EReal) ≤ t) :
    hIdx t z = z - (min t 0).toReal := by
  induction t using EReal.rec with
  | bot => exact absurd h (by simp)
  | top => simp
  | coe r =>
    rw [hIdx_coe, min_eq_left (EReal.coe_le_coe_iff.mp h)]
    have : min (r : EReal) 0 = ((min r 0 : ℝ) : EReal) := by
      rw [EReal.coe_strictMono.monotone.map_min, EReal.coe_zero]
    rw [this, EReal.toReal_coe]
    split_ifs with hr
    · rw [min_eq_left hr.le]
    · rw [min_eq_right (not_lt.mp hr)]

/-- `U_n(0) = 0`: the primitive of an `L¹(0, 1)` function vanishes at `0`, so `U_n ∈ C₀([0, 1])`. -/
theorem primL1_apply_zero (f : Lp ℝ 1 unifP) : primL1 f 0 = 0 := by
  rw [primL1_apply]
  simp

/-- Two continuous functions on `[0, 1]` that agree on `[0, 1)` are equal. -/
theorem eq_of_forall_lt_one_unitInterval {f g : C(unitInterval, ℝ)}
    (h : ∀ u : unitInterval, (u : ℝ) < 1 → f u = g u) : f = g := by
  ext u
  by_cases hu : (u : ℝ) < 1
  · exact h u hu
  have hu1 : u = 1 := Subtype.ext (le_antisymm u.2.2 (not_lt.mp hu))
  subst hu1
  have hpos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hle : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]
    linarith [n.cast_nonneg (α := ℝ)]
  let s : ℕ → unitInterval := fun n =>
    ⟨1 - 1 / ((n : ℝ) + 1), by linarith [hle n], by linarith [hpos n]⟩
  have hs : Tendsto s atTop (𝓝 1) := by
    rw [tendsto_subtype_rng]
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [s] using this
  have hlt : ∀ n, ((s n : unitInterval) : ℝ) < 1 := fun n => by
    show 1 - 1 / ((n : ℝ) + 1) < 1
    linarith [hpos n]
  exact tendsto_nhds_unique ((f.continuous.tendsto 1).comp hs)
    (((g.continuous.tendsto 1).comp hs).congr fun n => (h _ (hlt n)).symm)

/-- A Gaussian measure on `C(EReal, ℝ)` whose evaluations are centered is centered. -/
theorem integral_id_eq_zero_of_eval {ν : Measure C(EReal, ℝ)} [IsGaussian ν]
    (hmean : ∀ x, ∫ f, f x ∂ν = 0) : ∫ f, f ∂ν = 0 := by
  ext x
  rw [ContinuousMap.zero_apply, ← hmean x]
  exact ((ContinuousMap.evalCLM ℝ x : StrongDual ℝ C(EReal, ℝ)).integral_comp_comm
    IsGaussian.integrable_id).symm

section Process

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} {X : ℕ → Ω → ℝ}

/-- Under (W) and (R3), `W_n - n^{-1/2} ∑_{i<n} ψ_{X_i} → 0` in probability in `L¹(0, 1)`. -/
theorem tendstoInMeasure_iqProcL1_sub_linL1_of_C3 (hX : IIDSample μ P X) (hW : CondW μ)
    (hC3 : CondC3 μ) :
    TendstoInMeasure P
      (fun n ω => iqProcL1 μ (fun i => X i ω) n - linL1 μ (fun i => X i ω) n) atTop
      (fun _ => 0) := by
  have := hX.isProbabilityMeasure
  have hR := remainder_tendstoInMeasure_of_C3 hX hW hC3
  rw [tendstoInMeasure_iff_norm] at hR ⊢
  intro ε hε
  refine (hR ε hε).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  congr 1
  ext ω
  simp only [mem_ofPred_eq, sub_zero]
  rw [norm_iqProcL1_sub_linL1 hW _ hn, Real.norm_eq_abs, abs_of_nonneg
    (setIntegral_nonneg measurableSet_Ioo fun u _ => remainderProc_nonneg μ _ n u)]

/-- **Convergence in the primitive-Alexiewicz norm.** For an i.i.d. sample with law `μ`,
`E[K(X₁)²] < ∞` is equivalent to `E[X₋²] < ∞` and (R3) (the first conjunct; under the hypothesis
`hK` it records only the forward direction). If it holds, then (W) holds, and `U_n = ∫_0^· W_n`
converges in distribution in `C([0, 1])` to a centered Gaussian measure `ν` concentrated on
`C₀([0, 1])`. The law of `U(1)` under `ν` is `N(0, Var K(X₁))`, and `Var K(X₁) > 0` unless `X₁` is
almost surely constant.

`A(0, 1)` is represented by primitives in `C₀([0, 1])`, so this is the convergence `W_n ⇝ 𝔾` in
`A(0, 1)` with `U = ∫_0^· 𝔾`. -/
theorem primitive_alexiewicz
    (hX : IIDSample μ P X) (hK : MemLp (fun ω => intSurvivalFn (cdf μ) (X 0 ω)) 2 P) :
    (MemLp (fun ω => intSurvivalFn (cdf μ) (X 0 ω)) 2 P ↔
        LeftSecondMoment μ ∧ CondC3 μ) ∧
      CondW μ ∧ ∃ ν : Measure C(unitInterval, ℝ), ∃ _ : IsGaussian ν,
        (∀ L : StrongDual ℝ C(unitInterval, ℝ), ∫ g, L g ∂ν = 0) ∧
        (∀ᵐ g ∂ν, g 0 = 0) ∧
        TendstoInDistribution (fun n ω => primL1 (iqProcL1 μ (fun i => X i ω) n)) atTop id
          (fun _ => P) ν ∧
        ν.map (fun g => g 1) =
          gaussianReal 0 (Var[fun ω => intSurvivalFn (cdf μ) (X 0 ω); P]).toNNReal ∧
        (0 < Var[fun ω => intSurvivalFn (cdf μ) (X 0 ω); P] ∨
          ∃ c : ℝ, X 0 =ᵐ[P] fun _ => c) := by
  classical
  obtain ⟨hXm, hind, hid, hmap⟩ := hX
  subst hmap
  have hX : IIDSample (P.map (X 0)) P X := ⟨hXm, hind, hid, rfl⟩
  set μ := P.map (X 0) with hμdef
  set F := cdf μ with hFdef
  have hFc : IsCDF F := isCDF_cdf _
  set K := intSurvivalFn F with hKdef
  have hKm : Measurable K := (continuous_intSurvivalFn_cdf μ).measurable
  set Z : ℕ → Ω → ℝ := fun i ω => K (X i ω) with hZdef
  have hZm : ∀ i, Measurable (Z i) := fun i => hKm.comp (hXm i)
  have hindZ : iIndepFun Z P := hind.comp (fun _ => K) (fun _ => hKm)
  have hidZ : ∀ i, IdentDistrib (Z i) (Z 0) P P := fun i => (hid i).comp hKm
  have hZ : IIDSample (μ.map K) P Z :=
    ⟨hZm, hindZ, hidZ, (Measure.map_map hKm (hXm 0)).symm⟩
  have hZint : Integrable (Z 0) P := hK.integrable one_le_two
  have hcond := (memLp_intSurvivalFn_iff (hXm 0)).mp hK
  have hW : CondW μ := condW_of_memLp_intSurvivalFn (hXm 0) hK
  have hκ : MonotoneOn (intSurvivalQuantile F) (Ioo 0 1) := monotoneOn_intSurvivalQuantile_cdf μ
  obtain ⟨ν, hG, hmean, hcov, -, hconv⟩ :=
    tendstoInDistribution_of_memLp_two hZ hZint hK
  set Γ := gammaC (intSurvivalQuantile F) with hΓdef
  -- the linear part: `Γ(J𝔽_n)` is the primitive of `n^{-1/2} ∑ ψ_{X_i}`
  have hΓlin : ∀ n ω, Γ (empPrim (μ.map K) (fun i => Z i ω) n) =
      primL1 (linL1 μ (fun i => X i ω) n) :=
    fun n ω => eq_of_forall_lt_one_unitInterval fun u hu => by
      rw [hΓdef, gammaC_apply hκ]
      exact gammaFun_empPrim_eq_primL1_linL1 hW (fun i => X i ω) n u hu
  have hlin : TendstoInDistribution (fun n ω => Γ (empPrim (μ.map K) (fun i => Z i ω) n)) atTop
      id (fun _ => P) (ν.map Γ) :=
    Core.tendstoInDistribution_map_id (hconv.continuous_comp Γ.continuous)
  -- the remainder
  have hsmall : TendstoInMeasure P ((fun n ω => primL1 (iqProcL1 μ (fun i => X i ω) n)) -
      fun n ω => Γ (empPrim (μ.map K) (fun i => Z i ω) n)) atTop 0 := by
    have h3 := tendstoInMeasure_iqProcL1_sub_linL1_of_C3 hX hW hcond.2
    rw [tendstoInMeasure_iff_norm] at h3 ⊢
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h3 ε hε)
      (fun n => bot_le) (fun n => measure_mono fun ω hω => ?_)
    simp only [mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply, sub_zero] at hω ⊢
    calc ε ≤ _ := hω
      _ = ‖primL1 (iqProcL1 μ (fun i => X i ω) n - linL1 μ (fun i => X i ω) n)‖ := by
        rw [hΓlin, map_sub]
      _ ≤ _ := norm_primL1_apply_le _
  have hU := tendstoInDistribution_of_tendstoInMeasure_sub
    (fun n ω => primL1 (iqProcL1 μ (fun i => X i ω) n)) id hlin hsmall
    (fun n => (measurable_primL1_iqProcL1 μ hXm n).aemeasurable)
  -- the limit
  have hν0 := integral_id_eq_zero_of_eval hmean
  have hΓm : Measurable Γ := Γ.continuous.measurable
  have hcent : ∀ L : StrongDual ℝ C(unitInterval, ℝ), ∫ g, L g ∂(ν.map Γ) = 0 := fun L => by
    rw [integral_map hΓm.aemeasurable L.continuous.aestronglyMeasurable]
    have := (L.comp Γ).integral_comp_comm (IsGaussian.integrable_id (μ := ν))
    simp only [id, ContinuousLinearMap.coe_comp, Function.comp_apply] at this
    rw [this, hν0, map_zero, map_zero]
  have hzero : ∀ᵐ g ∂(ν.map Γ), g 0 = 0 := by
    rw [ae_iff, Measure.map_apply hΓm]
    · convert measure_empty (μ := ν)
      ext f
      simp [hΓdef, gammaC_apply_zero]
    · exact (isOpen_ne_fun (continuous_eval_const 0) continuous_const).measurableSet
  -- the endpoint
  set top := gammaTop (intSurvivalQuantile F)
  have hend : (ν.map Γ).map (fun g => g 1) =
      gaussianReal 0 (Var[fun ω => K (X 0 ω); P]).toNNReal := by
    have hmap := IsGaussian.map_eq_gaussianReal (μ := ν.map Γ)
      (ContinuousMap.evalCLM ℝ (1 : unitInterval))
    have h1 : ∀ f, (ContinuousMap.evalCLM ℝ (1 : unitInterval)) (Γ f) = -f top := fun f => by
      rw [ContinuousMap.evalCLM_apply, hΓdef, gammaC_apply_one hκ]
    have hmean1 : (ν.map Γ)[ContinuousMap.evalCLM ℝ (1 : unitInterval)] = 0 := hcent _
    have htopm : Measurable fun f : C(EReal, ℝ) => f top := (continuous_eval_const top).measurable
    have hvar : Var[ContinuousMap.evalCLM ℝ (1 : unitInterval); ν.map Γ] =
        Var[fun ω => K (X 0 ω); P] := by
      rw [variance_map (ContinuousMap.evalCLM ℝ _).continuous.measurable.aemeasurable
        hΓm.aemeasurable]
      have e : (⇑(ContinuousMap.evalCLM ℝ (1 : unitInterval)) ∘ ⇑Γ) =
          fun f : C(EReal, ℝ) => -f top := funext h1
      rw [e, variance_fun_neg, variance_of_integral_eq_zero htopm.aemeasurable (hmean top)]
      simp_rw [sq]
      rw [hcov top top, covariance_self (show Measurable fun ω => hIdx top (Z 0 ω) from
        (continuous_hIdx_right top).measurable.comp (hZm 0)).aemeasurable]
      have hae : (fun ω => hIdx top (Z 0 ω)) =ᵐ[P] fun ω => Z 0 ω - (min top 0).toReal := by
        filter_upwards [ae_intSurvivalFn_le_gammaTop (P := P) (hXm 0)] with ω hω
        exact hIdx_eq_sub_of_coe_le hω
      rw [variance_congr hae, variance_sub_const (hZm 0).aestronglyMeasurable]
    rw [hvar, hmean1] at hmap
    exact hmap
  refine ⟨memLp_intSurvivalFn_iff (hXm 0), hW, ν.map Γ, inferInstance, hcent, hzero, hU, hend, ?_⟩
  rcases (variance_nonneg (fun ω => K (X 0 ω)) P).lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr (exists_ae_eq_const_of_variance_intSurvivalFn_eq_zero (hXm 0) hK h.symm)

end Process

/-- Almost every point of `(0, 1)²` under `unifP ⊗ unifP` lies in `(0, 1)²`. -/
theorem ae_mem_Ioo_prod :
    ∀ᵐ z ∂(unifP.prod unifP), z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)

end QuantileProcess.IntegratedQuantile
