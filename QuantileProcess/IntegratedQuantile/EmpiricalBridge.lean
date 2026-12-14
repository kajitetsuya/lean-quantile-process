/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.BrownianBridge
import QuantileProcess.IntegratedQuantile.Distribution
import QuantileProcess.Core.Spaces.Primitive

/-!
# The identification `J⁻¹Z = 𝔹 ∘ F`

Let `ν` be a centered Gaussian measure on `C(EReal, ℝ)` with covariance
`∫ f(x) f(y) dν = Cov(h_x(X₁), h_y(X₁))`, the limit law of `J𝔽_n` (`E X₁² < ∞`), and let `𝔹` be a
Brownian bridge. For test functions `φ_1, …, φ_k`, `(L_{φ_j}(Z))_j = (-∫ Z φ_j')_j` under `ν` has
the law of `(∫ φ_j 𝔹(F(x)) dx)_j` (`empirical_clt_bridge`).

Both vectors are centered Gaussian, so it suffices to compare variances of linear combinations:
by integration by parts, `∫ φ'(x) h_x(u) dx = ∫ φ(x) 1{u ≤ x} dx + c` with `c` independent of
`u` (`integral_deriv_mul_hIdx`), whence
`∫∫ φ'φ' Cov(h_x(X), h_y(X)) = ∫∫ φφ κ(F(x), F(y))` (`variance_identify`). No Donsker theorem
for the empirical cdf is used.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped NNReal

/-! ### Test functions and integration by parts -/

section Test

variable {ψ : ℝ → ℝ}

theorem IsTest.continuous (hψ : IsTest ψ) : Continuous ψ := hψ.1.continuous

theorem IsTest.differentiable (hψ : IsTest ψ) : Differentiable ℝ ψ :=
  hψ.1.differentiable (by simp)

theorem IsTest.continuous_deriv (hψ : IsTest ψ) : Continuous (deriv ψ) :=
  hψ.1.continuous_deriv (by simp)

theorem IsTest.integrable (hψ : IsTest ψ) : Integrable ψ :=
  (IsTest.continuous hψ).integrable_of_hasCompactSupport hψ.2

theorem tendsto_atBot_of_hasCompactSupport {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    Tendsto f atBot (𝓝 0) :=
  hf.is_zero_at_infty.mono_left atBot_le_cocompact

theorem tendsto_atTop_of_hasCompactSupport {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    Tendsto f atTop (𝓝 0) :=
  hf.is_zero_at_infty.mono_left atTop_le_cocompact

/-- Integration by parts: `∫ ψ'(x) (u ∧ x) dx = -∫_{-∞}^u ψ`. -/
theorem integral_deriv_mul_min (hψ : IsTest ψ) (u : ℝ) :
    ∫ x, deriv ψ x * min u x = -∫ x in Iic u, ψ x := by
  have hc := IsTest.continuous hψ
  have hd := IsTest.continuous_deriv hψ
  have hI : Integrable (fun x => deriv ψ x * min u x) :=
    (hd.mul (continuous_const.min continuous_id)).integrable_of_hasCompactSupport
      hψ.2.deriv.mul_right
  rw [← intervalIntegral.integral_Iic_add_Ioi hI.integrableOn hI.integrableOn]
  -- the left piece
  have hA : ∫ x in Iic u, (ψ x + x * deriv ψ x) = u * ψ u - 0 := by
    refine integral_Iic_of_hasDerivAt_of_tendsto (f := fun x => x * ψ x)
      (continuous_id.mul hc).continuousAt.continuousWithinAt (fun x _ => ?_) ?_ ?_
    · have h := (hasDerivAt_id' x).mul ((IsTest.differentiable hψ x).hasDerivAt)
      simp only [one_mul] at h
      exact h
    · exact ((hc.add (continuous_id.mul hd)).integrable_of_hasCompactSupport
        (hψ.2.add hψ.2.deriv.mul_left)).integrableOn
    · exact tendsto_atBot_of_hasCompactSupport hψ.2.mul_left
  have hL : ∫ x in Iic u, deriv ψ x * min u x = (∫ x in Iic u, (ψ x + x * deriv ψ x)) -
      ∫ x in Iic u, ψ x := by
    rw [integral_add (f := ψ) (g := fun x => x * deriv ψ x)
      (IsTest.integrable hψ).integrableOn
      ((continuous_id.mul hd : Continuous fun x => x * deriv ψ x).integrable_of_hasCompactSupport
        hψ.2.deriv.mul_left).integrableOn]
    rw [add_sub_cancel_left]
    refine setIntegral_congr_fun measurableSet_Iic fun x hx => ?_
    simp only [min_eq_right (show x ≤ u from hx)]; ring
  -- the right piece
  have hB' : ∫ x in Ioi u, deriv ψ x = 0 - ψ u :=
    integral_Ioi_of_hasDerivAt_of_tendsto hc.continuousAt.continuousWithinAt
      (fun x _ => (IsTest.differentiable hψ x).hasDerivAt)
      (IsTest.integrable_deriv hψ).integrableOn
      (tendsto_atTop_of_hasCompactSupport hψ.2)
  have hR : ∫ x in Ioi u, deriv ψ x * min u x = (∫ x in Ioi u, deriv ψ x) * u := by
    rw [← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp only [min_eq_left (show u ≤ x from le_of_lt hx)]
  have key : ∀ p q r s t : ℝ, p = q - r → q = u * ψ u - 0 → s = t * u → t = 0 - ψ u →
      p + s = -r := by
    intro p q r s t h1 h2 h3 h4; rw [h1, h2, h3, h4]; ring
  exact key _ _ _ _ _ hL hA hR hB'

/-- `∫ ψ(x) 1{u ≤ x} dx = ∫ ψ - ∫_{-∞}^u ψ`. -/
theorem integral_mul_ite_le (hψ : Integrable ψ) (u : ℝ) :
    ∫ x, ψ x * (if u ≤ x then 1 else 0) = (∫ x, ψ x) - ∫ x in Iic u, ψ x := by
  have h1 : (fun x => ψ x * (if u ≤ x then 1 else 0)) = (Ici u).indicator ψ := by
    funext x; simp [Set.indicator_apply, mem_Ici]
  rw [h1, integral_indicator measurableSet_Ici]
  have h2 := integral_add_compl (μ := volume) (s := Ici u) measurableSet_Ici hψ
  rw [compl_Ici, ← integral_Iic_eq_integral_Iio] at h2
  exact eq_sub_of_add_eq h2

theorem ite_lt_eq_min (x : ℝ) : (if x < 0 then x else 0) = min 0 x := by
  split_ifs with h
  · exact (min_eq_right h.le).symm
  · exact (min_eq_left (not_lt.1 h)).symm

/-- `∫ ψ'(x) h_x(u) dx = ∫ ψ(x) 1{u ≤ x} dx + c` with `c` independent of `u`. -/
theorem integral_deriv_mul_hIdx (hψ : IsTest ψ) (u : ℝ) :
    ∫ x, deriv ψ x * hIdx (x : EReal) u =
      (∫ x, ψ x * (if u ≤ x then 1 else 0)) + ((∫ x in Iic 0, ψ x) - ∫ x, ψ x) := by
  have hd := IsTest.continuous_deriv hψ
  have hI : ∀ v : ℝ, Integrable (fun x => deriv ψ x * min v x) := fun v =>
    (hd.mul (continuous_const.min continuous_id)).integrable_of_hasCompactSupport
      hψ.2.deriv.mul_right
  have h1 : (fun x : ℝ => deriv ψ x * hIdx (x : EReal) u) =
      fun x => deriv ψ x * min u x - deriv ψ x * min 0 x := by
    funext x; rw [hIdx_coe, ite_lt_eq_min]; ring
  rw [h1, integral_sub (hI u) (hI 0), integral_deriv_mul_min hψ,
    integral_deriv_mul_min hψ]
  have := integral_mul_ite_le (IsTest.integrable hψ) u
  have key : ∀ A B C D : ℝ, C = D - A → (-A) - (-B) = C + (B - D) := by
    intros; linarith
  exact key _ _ _ _ this

end Test

/-! ### The law of `L_ψ(Z)` -/

section Left

variable {ν : Measure C(EReal, ℝ)} [IsGaussian ν]

theorem measurable_eval_field :
    Measurable (Function.uncurry fun (x : ℝ) (f : C(EReal, ℝ)) => f x) :=
  measurable_uncurry_of_continuous_of_measurable
    (fun f => f.continuous.comp continuous_coe_real_ereal)
    (fun x => (continuous_eval_const (x : EReal) :
      Continuous fun f : C(EReal, ℝ) => f x).measurable)

theorem memLp_eval_of_isGaussian (x : EReal) : MemLp (fun f : C(EReal, ℝ) => f x) 2 ν :=
  IsGaussian.memLp_dual ν (ContinuousMap.evalCLM ℝ x) 2 (by simp)

/-- For a centered Gaussian `ν` on `C(EReal, ℝ)`, `L_ψ` has law
`N(0, ∫∫ ψ'(x) ψ'(y) E_ν[f(x) f(y)] dx dy)`. -/
theorem map_distPair_of_isGaussian (hmean : ∀ x, ∫ f, f x ∂ν = 0) {M : ℝ}
    (hM : ∀ x : ℝ, ∫ f, f x ^ 2 ∂ν ≤ M) {ψ : ℝ → ℝ} (hψ : IsTest ψ) :
    ν.map (distPair ψ) = gaussianReal 0
      (∫ z, deriv ψ z.1 * deriv ψ z.2 * ∫ f, f z.1 * f z.2 ∂ν ∂(volume.prod volume)).toNNReal := by
  have hL := IsGaussian.map_eq_gaussianReal (μ := ν) (distPairCLM hψ)
  have hcoe : ⇑(distPairCLM hψ) = distPair ψ := rfl
  rw [hcoe] at hL
  rw [hL]
  have hfun : distPair ψ = fun f : C(EReal, ℝ) => -∫ x, deriv ψ x * f x := by
    funext f; simp only [distPair, mul_comm]
  have hg := measurable_eval_field
  have hg2 : ∀ x : ℝ, MemLp ((fun (x : ℝ) (f : C(EReal, ℝ)) => f x) x) 2 ν :=
    fun x => memLp_eval_of_isGaussian (x : EReal)
  have hwm := (IsTest.continuous_deriv hψ).measurable
  have hw := IsTest.integrable_deriv hψ
  have hmean' : ∫ f, distPair ψ f ∂ν = 0 := by
    rw [hfun, integral_neg, integral_wint hg hg2 hM hwm hw]
    simp [hmean]
  have hvar : Var[distPair ψ; ν] =
      ∫ z, deriv ψ z.1 * deriv ψ z.2 * ∫ f, f z.1 * f z.2 ∂ν ∂(volume.prod volume) := by
    rw [hfun, variance_fun_neg, variance_wint hg hg2 hM hwm hw]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [covariance_eq_sub (hg2 _) (hg2 _), hmean, hmean]
    simp
  rw [hmean', hvar]

end Left

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ}

/-! ### Identification of the variances -/

section Identify

theorem measurable_hIdx_field (hX0 : Measurable (X 0)) :
    Measurable (Function.uncurry fun (x : ℝ) ω => hIdx (x : EReal) (X 0 ω)) :=
  measurable_uncurry_of_continuous_of_measurable
    (fun _ => (continuous_hIdx _).comp continuous_coe_real_ereal)
    (fun _ => (continuous_hIdx_right _).measurable.comp hX0)

omit [IsProbabilityMeasure P] in
theorem memLp_hIdx (hX0 : Measurable (X 0)) (hX2 : MemLp (X 0) 2 P) (x : EReal) :
    MemLp (fun ω => hIdx x (X 0 ω)) 2 P :=
  hX2.of_le ((continuous_hIdx_right x).measurable.comp hX0).aestronglyMeasurable
    (Eventually.of_forall fun ω => by
      simpa [Real.norm_eq_abs] using abs_hIdx_le x (X 0 ω))

omit [IsProbabilityMeasure P] in
theorem integral_hIdx_sq_le (hX0 : Measurable (X 0)) (hX2 : MemLp (X 0) 2 P) (x : EReal) :
    ∫ ω, hIdx x (X 0 ω) ^ 2 ∂P ≤ ∫ ω, X 0 ω ^ 2 ∂P :=
  integral_mono (memLp_hIdx hX0 hX2 x).integrable_sq hX2.integrable_sq
    (fun ω => sq_le_sq.2 (abs_hIdx_le x (X 0 ω)))

theorem measurable_ind_field (hX0 : Measurable (X 0)) :
    Measurable (Function.uncurry fun (x : ℝ) ω => if X 0 ω ≤ x then (1 : ℝ) else 0) := by
  change Measurable fun p : ℝ × Ω => if X 0 p.2 ≤ p.1 then (1 : ℝ) else 0
  exact Measurable.ite (measurableSet_le (hX0.comp measurable_snd) measurable_fst)
    measurable_const measurable_const

theorem memLp_ind (hX0 : Measurable (X 0)) (x : ℝ) :
    MemLp (fun ω => if X 0 ω ≤ x then (1 : ℝ) else 0) 2 P :=
  MemLp.of_bound (Measurable.ite (measurableSet_le hX0 measurable_const) measurable_const
    measurable_const).aestronglyMeasurable 1
    (Eventually.of_forall fun ω => by split_ifs <;> simp)

theorem integral_ind_sq_le (hX0 : Measurable (X 0)) (x : ℝ) :
    ∫ ω, (if X 0 ω ≤ x then (1 : ℝ) else 0) ^ 2 ∂P ≤ 1 := by
  calc ∫ ω, (if X 0 ω ≤ x then (1 : ℝ) else 0) ^ 2 ∂P ≤ ∫ _ω, (1 : ℝ) ∂P :=
        integral_mono (memLp_ind hX0 x).integrable_sq (integrable_const _)
          (fun ω => by dsimp only; split_ifs <;> simp)
    _ = 1 := by simp

theorem cdf_map_eq_real (hX0 : Measurable (X 0)) (x : ℝ) :
    cdf (P.map (X 0)) x = P.real {ω | X 0 ω ≤ x} := by
  rw [cdf_eq_real, map_measureReal_apply hX0 measurableSet_Iic]
  rfl

theorem integral_ind (hX0 : Measurable (X 0)) (x : ℝ) :
    ∫ ω, (if X 0 ω ≤ x then (1 : ℝ) else 0) ∂P = cdf (P.map (X 0)) x := by
  have h : (fun ω => if X 0 ω ≤ x then (1 : ℝ) else 0) = {ω | X 0 ω ≤ x}.indicator 1 := by
    funext ω; simp [Set.indicator_apply]
  rw [h, integral_indicator_one (measurableSet_le hX0 measurable_const), cdf_map_eq_real hX0]

theorem cov_ind (hX0 : Measurable (X 0)) (x y : ℝ) :
    cov[fun ω => if X 0 ω ≤ x then (1 : ℝ) else 0, fun ω => if X 0 ω ≤ y then (1 : ℝ) else 0;
      P] = covKernel (cdfUnit (cdf (P.map (X 0))) x) (cdfUnit (cdf (P.map (X 0))) y) := by
  rw [covariance_eq_sub (memLp_ind hX0 x) (memLp_ind hX0 y)]
  have hprod : (fun ω => (if X 0 ω ≤ x then (1 : ℝ) else 0) * (if X 0 ω ≤ y then 1 else 0)) =
      fun ω => if X 0 ω ≤ min x y then (1 : ℝ) else 0 := by
    funext ω; simp only [le_min_iff]; split_ifs <;> simp_all
  simp only [Pi.mul_apply]
  rw [hprod, integral_ind hX0, integral_ind hX0, integral_ind hX0, coe_cdfUnit_cdf _,
    coe_cdfUnit_cdf _, (monotone_cdf _).map_min, covKernel]

/-- **The two variances agree**: `∫∫ ψ'ψ' Cov(h_x(X), h_y(X)) = ∫∫ ψψ K(F(x), F(y))`. -/
theorem variance_identify (hX0 : Measurable (X 0)) (hX2 : MemLp (X 0) 2 P) {ψ : ℝ → ℝ}
    (hψ : IsTest ψ) :
    ∫ z, deriv ψ z.1 * deriv ψ z.2 *
        cov[fun ω => hIdx (z.1 : EReal) (X 0 ω), fun ω => hIdx (z.2 : EReal) (X 0 ω); P]
        ∂(volume.prod volume) =
      ∫ z, ψ z.1 * ψ z.2 * covKernel (cdfUnit (cdf (P.map (X 0))) z.1) (cdfUnit (cdf (P.map (X 0))) z.2)
        ∂(volume.prod volume) := by
  have hL := variance_wint (measurable_hIdx_field hX0)
    (fun x => memLp_hIdx hX0 hX2 (x : EReal)) (fun x => integral_hIdx_sq_le hX0 hX2 x)
    (IsTest.continuous_deriv hψ).measurable (IsTest.integrable_deriv hψ)
  have hR := variance_wint (measurable_ind_field hX0) (memLp_ind hX0)
    (integral_ind_sq_le hX0) (IsTest.continuous hψ).measurable
    (IsTest.integrable hψ) (μ := P)
  rw [← hL]
  simp_rw [← cov_ind hX0]
  rw [← hR]
  simp_rw [integral_deriv_mul_hIdx hψ]
  exact variance_add_const (μ := P) (aestronglyMeasurable_wint (measurable_ind_field hX0)
    (IsTest.continuous hψ).measurable) _

end Identify

/-! ### Finite linear combinations of test functions -/

theorem hasCompactSupport_sum {k : ℕ} (c : Fin k → ℝ) (φ : Fin k → ℝ → ℝ)
    (h : ∀ j, HasCompactSupport (φ j)) :
    HasCompactSupport (fun x => ∑ j, c j * φ j x) := by
  classical
  have : ∀ s : Finset (Fin k), HasCompactSupport (fun x => ∑ j ∈ s, c j * φ j x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact HasCompactSupport.zero
    | insert j s hj ih =>
      simp_rw [Finset.sum_insert hj]
      exact ((h j).mul_left (f := fun _ => c j)).add ih
  exact this Finset.univ

theorem isTest_sum {k : ℕ} (c : Fin k → ℝ) {φ : Fin k → ℝ → ℝ} (hφ : ∀ j, IsTest (φ j)) :
    IsTest (fun x => ∑ j, c j * φ j x) :=
  ⟨ContDiff.sum fun j _ => contDiff_const.mul (hφ j).1,
    hasCompactSupport_sum c φ fun j => (hφ j).2⟩

/-- `L_ψ` is linear in `ψ`. -/
theorem distPair_sum {k : ℕ} (c : Fin k → ℝ) {φ : Fin k → ℝ → ℝ}
    (hφ : ∀ j, IsTest (φ j)) (f : C(EReal, ℝ)) :
    distPair (fun x => ∑ j, c j * φ j x) f = ∑ j, distPair (φ j) f * c j := by
  have hd : deriv (fun x => ∑ j, c j * φ j x) = fun x => ∑ j, c j * deriv (φ j) x := by
    funext x
    rw [deriv_fun_sum fun j _ =>
      ((IsTest.differentiable (hφ j)) x).const_mul (c j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact deriv_const_mul _ ((IsTest.differentiable (hφ j)) x)
  have hf : Continuous fun x : ℝ => f (x : EReal) := f.continuous.comp continuous_coe_real_ereal
  have hint : ∀ j, Integrable (fun x : ℝ => f (x : EReal) * (c j * deriv (φ j) x)) := fun j =>
    (hf.mul (continuous_const.mul (IsTest.continuous_deriv (hφ j)))
      ).integrable_of_hasCompactSupport
      ((hφ j).2.deriv.mul_left (f := fun _ => c j)).mul_left
  simp only [distPair, hd, Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => hint j, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [neg_mul, ← integral_mul_const]
  congr 2; funext x; ring

/-- The scalar identification: `L_ψ(Z)` and `∫ ψ 𝔹 ∘ F` have the same law. -/
theorem scalar_law_bridge (hX : ∀ i, Measurable (X i)) (hX2 : MemLp (X 0) 2 P)
    {ν : Measure C(EReal, ℝ)} [IsGaussian ν] (hmean : ∀ x, ∫ f, f x ∂ν = 0)
    (hcov : ∀ x y, ∫ f, f x * f y ∂ν = cov[fun ω => hIdx x (X 0 ω), fun ω => hIdx y (X 0 ω); P])
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} {B : unitInterval → Ω' → ℝ}
    (hB : IsBrownianBridgeAE B P') {ψ : ℝ → ℝ} (hψ : IsTest ψ) :
    AEMeasurable (fun ω => ∫ x, ψ x * bridgeF B (cdf (P.map (X 0))) x ω) P' ∧
      ν.map (distPair ψ) = P'.map (fun ω => ∫ x, ψ x * bridgeF B (cdf (P.map (X 0))) x ω) := by
  have hX0 := hX 0
  obtain ⟨hmeas, hlaw⟩ := IsBrownianBridgeAE.map_wint hB (IsTest.continuous hψ).measurable
    (IsTest.integrable hψ) (measurable_cdfUnit_cdf _)
  refine ⟨hmeas, ?_⟩
  have hM : ∀ x : ℝ, ∫ f, f x ^ 2 ∂ν ≤ ∫ ω, X 0 ω ^ 2 ∂P := by
    intro x
    have h := hcov x x
    simp only [← sq] at h
    rw [h, covariance_eq_sub (memLp_hIdx hX0 hX2 _) (memLp_hIdx hX0 hX2 _)]
    have := integral_hIdx_sq_le (P := P) hX0 hX2 x
    simp only [Pi.mul_apply, ← sq]
    nlinarith [sq_nonneg (∫ ω, hIdx x (X 0 ω) ∂P)]
  rw [map_distPair_of_isGaussian hmean hM hψ]
  simp_rw [hcov]
  rw [variance_identify hX0 hX2 hψ]
  exact hlaw.symm

/-- **Identification of the limit with `𝔹 ∘ F`**: the finite-dimensional laws of
`(L_{φ_j}(Z))_j` are those of `(∫ φ_j 𝔹 ∘ F)_j`. -/
theorem empirical_clt_bridge (hX : ∀ i, Measurable (X i)) (_hX₀ : Integrable (X 0) P)
    (hX2 : MemLp (X 0) 2 P) {ν : Measure C(EReal, ℝ)} [IsGaussian ν]
    (hmean : ∀ x, ∫ f, f x ∂ν = 0)
    (hcov : ∀ x y, ∫ f, f x * f y ∂ν = cov[fun ω => hIdx x (X 0 ω), fun ω => hIdx y (X 0 ω); P])
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} {B : unitInterval → Ω' → ℝ}
    (hB : IsBrownianBridgeAE B P') (k : ℕ) (φ : Fin k → ℝ → ℝ) (hφ : ∀ j, IsTest (φ j)) :
    ν.map (fun f j => distPair (φ j) f) =
      P'.map (fun ω j => ∫ x, φ j x * bridgeF B (cdf (P.map (X 0))) x ω) := by
  have hscal := fun (ψ : ℝ → ℝ) (hψ : IsTest ψ) =>
    scalar_law_bridge hX hX2 hmean hcov hB hψ
  have hV1 : Measurable (fun (f : C(EReal, ℝ)) (j : Fin k) => distPair (φ j) f) :=
    Measurable.of_eval fun j => (distPairCLM (hφ j)).continuous.measurable
  have hV2 : AEMeasurable (fun ω (j : Fin k) => ∫ x, φ j x * bridgeF B (cdf (P.map (X 0))) x ω)
      P' := AEMeasurable.of_eval fun j => (hscal _ (hφ j)).1
  have := hB.prob
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    Measure.map_map L.continuous.measurable hV1,
    AEMeasurable.map_map_of_aemeasurable L.continuous.aemeasurable hV2]
  congr 1
  set c : Fin k → ℝ := fun j => L (fun i => if j = i then 1 else 0) with hc
  have hLsum : ∀ v : Fin k → ℝ, L v = ∑ j, v j * c j := fun v => by
    have := L.toLinearMap.pi_apply_eq_sum_univ v
    simpa [smul_eq_mul, c] using this
  have hψ := isTest_sum c hφ
  have h1 : (L ∘ fun (f : C(EReal, ℝ)) (j : Fin k) => distPair (φ j) f) =
      distPair (fun x => ∑ j, c j * φ j x) := by
    funext f
    simp only [Function.comp_apply, hLsum]
    rw [distPair_sum c hφ f]
  have h2 : (L ∘ fun ω (j : Fin k) => ∫ x, φ j x * bridgeF B (cdf (P.map (X 0))) x ω) =ᵐ[P']
      fun ω => ∫ x, (∑ j, c j * φ j x) * bridgeF B (cdf (P.map (X 0))) x ω := by
    filter_upwards [hB.cont] with ω hcont
    obtain ⟨C, hC⟩ := (isCompact_univ (X := unitInterval)).exists_bound_of_continuousOn
      hcont.continuousOn
    have hbm : Measurable fun x => bridgeF B (cdf (P.map (X 0))) x ω :=
      hcont.measurable.comp (measurable_cdfUnit_cdf _)
    have hint : ∀ j, Integrable (fun x => c j * (φ j x * bridgeF B (cdf (P.map (X 0))) x ω)) :=
      fun j => by
        refine Integrable.const_mul ?_ _
        refine Integrable.mono' ((IsTest.integrable (hφ j)).norm.mul_const C)
          ((IsTest.integrable (hφ j)).aestronglyMeasurable.mul hbm.aestronglyMeasurable)
          (Eventually.of_forall fun x => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hC _ (mem_univ _)) (norm_nonneg _)
    simp only [Function.comp_apply, hLsum, Finset.sum_mul]
    rw [integral_finsetSum _ fun j _ => (hint j).congr (Eventually.of_forall fun x => by
      simp only; ring)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integral_mul_const]
    congr 1; funext x; ring
  rw [h1, Measure.map_congr h2]
  exact (hscal _ hψ).2

end QuantileProcess.IntegratedQuantile
