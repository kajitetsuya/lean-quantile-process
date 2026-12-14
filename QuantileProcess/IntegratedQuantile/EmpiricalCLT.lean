/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.EmpiricalPrimitive
import QuantileProcess.Core.Empirical.Sample
import QuantileProcess.Core.Empirical.VC
import QuantileProcess.Core.CLT.SecondMoment
import QuantileProcess.Core.Empirical.VCPiecewiseLinear
import QuantileProcess.External.Discharge.DonskerVCEquicontinuous

/-!
# Weak convergence of the primitive of the empirical process

For an i.i.d. sample with `E|X₁| < ∞`, `J𝔽_n` converges in distribution in `C(EReal, ℝ)` if and
only if `E X₁² < ∞`. In that case the limit is a centered Gaussian measure supported on
`C_e = {H | H(-∞) = 0}` with covariance `Cov(h_x(X₁), h_y(X₁))`.

* `memLp_two_of_tendstoInDistribution` (necessity): convergence in distribution of `J𝔽_n`, in
  fact of its value `J𝔽_n(∞)`, forces `E X₁² < ∞` (through the tightness of normalized sums,
  `memLp_two_of_charFun_ge`).
* `tendstoInDistribution_of_memLp_two` (sufficiency): by the Donsker theorem for VC-subgraph
  classes indexed continuously by `EReal` (`DonskerVCContinuous`, proved as
  `External.donskerVCContinuous`). The piecewise-linear class is VC-subgraph by
  `vcPiecewiseLinear`.
* `empirical_clt_iff`: the equivalence.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} {X : ℕ → Ω → ℝ}

/-! ### Necessity -/

/-- **Necessity**: if `J𝔽_n` converges in distribution in `C(EReal, ℝ)`, then `E X₁² < ∞`. -/
theorem memLp_two_of_tendstoInDistribution (hX : IIDSample μ P X) (hX₀ : Integrable (X 0) P)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → C(EReal, ℝ)}
    (hconv : TendstoInDistribution (fun n ω => empPrim μ (fun i => X i ω) n) atTop Z
      (fun _ => P) P') :
    MemLp (X 0) 2 P := by
  have hmap := hX.map_eq
  subst hmap
  set m := ∫ ω, X 0 ω ∂P
  set g : C(EReal, ℝ) → ℝ := fun f => f ⊤ with hgdef
  have hg : Continuous g := continuous_eval_const ⊤
  have h1 := hconv.continuous_comp hg
  have hrepr : ∀ n, g ∘ (fun ω => empPrim (P.map (X 0)) (fun i => X i ω) n) =
      normSum (fun i ω => -X i ω) (-m) n := by
    intro n
    funext ω
    simp only [Function.comp, hgdef, empPrim_map_apply hX₀ (hX.measurable 0), hIdx_top, normSum]
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  set φ := charFun (P'.map (g ∘ Z)) with hφ
  have hφ0 : φ 0 = 1 := by simp [hφ, charFun_zero]
  obtain ⟨δ, hδ, hδφ⟩ := Metric.continuousAt_iff.mp
    (continuous_charFun (μ := P'.map (g ∘ Z))).continuousAt (1 / 4) (by norm_num)
  set t := δ / 2
  have ht : t ≠ 0 := (half_pos hδ).ne'
  have hφt : 1 / 2 < ‖φ t‖ := by
    have := hδφ (x := t) (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
    rw [dist_eq_norm, ← hφ, hφ0] at this
    have h2 : ‖(1 : ℂ)‖ - ‖φ t‖ ≤ ‖φ t - 1‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le _ _
    rw [norm_one] at h2
    linarith
  have hlim := (continuous_norm.tendsto _).comp (h1.tendsto_charFun t)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (lt_mem_nhds hφt))
  have hindn : iIndepFun (fun i ω => -X i ω) P :=
    hX.indep.comp (fun _ x => -x) fun _ => measurable_neg
  have hidn : ∀ i, IdentDistrib (fun ω => -X i ω) (fun ω => -X 0 ω) P P := fun i =>
    (hX.identDistrib i).comp measurable_neg
  have hmem := memLp_two_of_charFun_ge hindn hidn (-m) ht (N := N) fun n hn => by
    have := (hN n hn).le
    simp only [Function.comp] at this
    rw [← hrepr n]
    exact this
  convert hmem.neg using 1
  funext ω
  simp

/-! ### Sufficiency -/

/-- The negated index functions belong to the piecewise-linear class. -/
theorem range_neg_hIdx_subset :
    range (fun x : EReal => fun u => -hIdx x u) ⊆ piecewiseLinearClass := by
  rintro _ ⟨x, rfl⟩
  induction x using EReal.rec with
  | bot => exact ⟨0, 0, 0, 0, 0, by funext u; simp⟩
  | top =>
    refine ⟨0, -1, 0, 0, -1, ?_⟩
    funext u
    show -hIdx ⊤ u = _
    rw [hIdx_top]
    split_ifs <;> ring
  | coe x =>
    rcases lt_or_ge x 0 with hx | hx
    · refine ⟨x, -1, x, 0, 0, ?_⟩
      funext u
      show -hIdx (x : EReal) u = _
      rw [hIdx_coe, ite_eq_left hx]
      simp only [min_def]
      split_ifs <;> ring
    · refine ⟨0, -1, x, -x, 0, ?_⟩
      funext u
      show -hIdx (x : EReal) u = _
      rw [hIdx_coe, ite_eq_right (not_lt.mpr hx)]
      simp only [min_def]
      split_ifs <;> ring

/-- **Sufficiency**: if `E X₁² < ∞`, then `J𝔽_n` converges in distribution in `C(EReal, ℝ)` to a
centered Gaussian measure supported on `C_e` with covariance `Cov(h_x(X₁), h_y(X₁))`. -/
theorem tendstoInDistribution_of_memLp_two
 (hX : IIDSample μ P X) (hX₀ : Integrable (X 0) P)
    (hX2 : MemLp (X 0) 2 P) :
    ∃ ν : Measure C(EReal, ℝ), ∃ _ : IsGaussian ν,
      (∀ x, ∫ f, f x ∂ν = 0) ∧
      (∀ x y, ∫ f, f x * f y ∂ν = cov[fun ω => hIdx x (X 0 ω), fun ω => hIdx y (X 0 ω); P]) ∧
      (∀ᵐ f ∂ν, f ⊥ = 0) ∧
      TendstoInDistribution (fun n ω => empPrim μ (fun i => X i ω) n) atTop id
        (fun _ => P) ν := by
  have henv : ∃ E : ℝ → ℝ, Measurable E ∧ (∀ t u, |(fun x u => -hIdx x u) t u| ≤ E u) ∧
      MemLp (fun ω => E (X 0 ω)) 2 P :=
    ⟨fun u => |u|, continuous_abs.measurable, fun t u => by simpa using abs_hIdx_le t u, by
      simpa [Real.norm_eq_abs] using hX2.norm⟩
  have hY : ∀ n ω t, empPrim μ (fun i => X i ω) n t = (√(n : ℝ))⁻¹ *
      ∑ i ∈ Finset.range n, ((fun x u => -hIdx x u) t (X i ω) -
        ∫ ω', (fun x u => -hIdx x u) t (X 0 ω') ∂P) := by
    intro n ω t
    rw [← hX.map_eq, empPrim_map_apply hX₀ (hX.measurable 0), ← mul_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_neg]
    ring
  obtain ⟨ν, hG, hmean, hcov, hconv⟩ := External.donskerVCContinuous (fun x u => -hIdx x u)
    (fun u => (continuous_hIdx u).neg) (fun t => (continuous_hIdx_right t).measurable.neg)
    (vcPiecewiseLinear.mono range_neg_hIdx_subset) P μ X hX henv
    (fun n ω => empPrim μ (fun i => X i ω) n) hY
  have hcov' : ∀ x y, ∫ f, f x * f y ∂ν =
      cov[fun ω => hIdx x (X 0 ω), fun ω => hIdx y (X 0 ω); P] := by
    intro x y
    rw [hcov x y]
    exact (show cov[-(fun ω => hIdx x (X 0 ω)), -(fun ω => hIdx y (X 0 ω)); P] = _ by
      rw [covariance_neg_left, covariance_neg_right, neg_neg])
  refine ⟨ν, hG, hmean, hcov', ?_, hconv⟩
  -- `f ⊥` has mean zero and variance zero, so it vanishes almost surely.
  have h2 : MemLp (fun f : C(EReal, ℝ) => f ⊥) 2 ν :=
    IsGaussian.memLp_dual ν (ContinuousMap.evalCLM ℝ ⊥) 2 (by norm_num)
  have hint : Integrable (fun f : C(EReal, ℝ) => f ⊥ * f ⊥) ν := h2.integrable_mul h2
  have h0 : ∫ f, f ⊥ * f ⊥ ∂ν = 0 := by
    rw [hcov' ⊥ ⊥]
    simp only [hIdx_bot]
    exact covariance_const_left 0
  have hae := (integral_eq_zero_iff_of_nonneg (f := fun f : C(EReal, ℝ) => f ⊥ * f ⊥)
    (fun f => mul_self_nonneg (f ⊥)) hint).mp h0
  filter_upwards [hae] with f hf
  exact mul_self_eq_zero.mp hf

/-- **Weak convergence of `J𝔽_n`**: with `E|X₁| < ∞`, `J𝔽_n` converges in distribution in
`C(EReal, ℝ)` if and only if `E X₁² < ∞`. -/
theorem empirical_clt_iff
    (hX : IIDSample μ P X) (hX₀ : Integrable (X 0) P) :
    (∃ ν : Measure C(EReal, ℝ), ∃ _ : IsProbabilityMeasure ν,
      TendstoInDistribution (fun n ω => empPrim μ (fun i => X i ω) n) atTop id
        (fun _ => P) ν) ↔
      MemLp (X 0) 2 P := by
  constructor
  · rintro ⟨ν, _, hconv⟩
    exact memLp_two_of_tendstoInDistribution hX hX₀ hconv
  · intro hX2
    obtain ⟨ν, hG, -, -, -, hconv⟩ := tendstoInDistribution_of_memLp_two hX hX₀ hX2
    exact ⟨ν, inferInstance, hconv⟩

end QuantileProcess.IntegratedQuantile
