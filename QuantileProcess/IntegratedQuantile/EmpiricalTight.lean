/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.EmpiricalCe
import QuantileProcess.IntegratedQuantile.QuantileCLT
import QuantileProcess.Core.Weak.TightSequence
import QuantileProcess.Core.CLT.SecondMoment
import QuantileProcess.Core.Weak.Tight

/-!
# Tight normalized sums with an arbitrary centering; tightness of `J𝔽_n` in `C_e`

A sequence of random elements is tight when the set of its laws is tight (`IsTightMeasureSet`).

* `memLp_two_of_isTightMeasureSet_center`: if `n^{-1/2} ∑_{i<n} (ξ_i - c)` is tight for some
  `c ∈ ℝ`, for i.i.d. `ξ_i`, then `E ξ² < ∞`. No moment assumption is made. Core's
  `memLp_two_of_isTightMeasureSet` is the case `c = ∫ ξ₀`.
* `memLp_two_of_isTightMeasureSet_empPrim`, `memLp_two_of_isTightMeasureSet_empPrimCe`: for an
  i.i.d. sample with `E|X| < ∞`, if `J𝔽_n` is tight in `C(EReal, ℝ)`, or in `C_e`, then
  `E X² < ∞`.
* `isTightMeasureSet_empPrimCe_iff`: with `E|X| < ∞`, `J𝔽_n` is tight in `C_e` iff `E X² < ∞`.
* `empirical_clt_lowerEnd`, `empirical_clt_Ce_lowerEnd`: the centered Gaussian limit `Z` of
  `J𝔽_n`, in `C(EReal, ℝ)` or in `C_e`, satisfies `Z(x) = 0` almost surely for every `x ≤ α_F`,
  in particular `Z(α_F) = 0`.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

/-! ### Tight normalized sums with an arbitrary centering -/

section Center

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- If `n^{-1/2} ∑_{i<n} (ξ_i - c)` is tight for some `c ∈ ℝ`, for i.i.d. `ξ_i`, then
`E ξ² < ∞`. No moment assumption is made on `ξ`. -/
theorem memLp_two_of_isTightMeasureSet_center {ξ : ℕ → Ω → ℝ} (hind : iIndepFun ξ P)
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (hξ : ∀ i, Measurable (ξ i)) (c : ℝ)
    (htight : IsTightMeasureSet (range fun n => P.map (normSum ξ c n))) : MemLp (ξ 0) 2 P := by
  obtain ⟨M₀, hM₀⟩ := exists_bound_of_isTightMeasureSet (fun n =>
    measurable_const.mul (Finset.measurable_sum _ fun i _ => (hξ i).sub_const _)) htight (1 / 8)
    (by norm_num)
  set M := max M₀ 0
  have hM : ∀ n, P.real {ω | M < |normSum ξ c n ω|} ≤ 1 / 8 := fun n =>
    (measureReal_mono fun ω hω => lt_of_le_of_lt (le_max_left M₀ 0) hω).trans (hM₀ n)
  set t := 1 / (8 * (M + 1))
  have htpos : 0 < t := by positivity
  refine memLp_two_of_charFun_ge hind hid c htpos.ne' (N := 0) fun n _ => ?_
  have hmeas : Measurable (normSum ξ c n) :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ => (hξ i).sub_const c)
  have h := norm_one_sub_charFun_le (P := P) hmeas t (le_max_right M₀ 0)
  have htM : |t| * M ≤ 1 / 8 := by
    rw [abs_of_pos htpos, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity)
      (by norm_num)]
    nlinarith [le_max_right M₀ 0]
  have h1 : ‖(1 : ℂ)‖ - ‖charFun (P.map (normSum ξ c n)) t‖ ≤
      ‖1 - charFun (P.map (normSum ξ c n)) t‖ := norm_sub_norm_le _ _
  rw [norm_one] at h1
  linarith [hM n]

end Center

/-! ### Tightness of `J𝔽_n` in `C_e` -/

section Empirical

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} {X : ℕ → Ω → ℝ}

/-- **Necessity from tightness**: with `E|X| < ∞`, if `J𝔽_n` is tight in `C(EReal, ℝ)`, then
`E X² < ∞`. -/
theorem memLp_two_of_isTightMeasureSet_empPrim (hX : IIDSample μ P X)
    (hX₀ : Integrable (X 0) P)
    (htight : IsTightMeasureSet (range fun n => P.map fun ω => empPrim μ (fun i => X i ω) n)) :
    MemLp (X 0) 2 P := by
  obtain ⟨hXm, hind, hid, rfl⟩ := hX
  set m := ∫ ω, X 0 ω ∂P
  have h1 := IsTightMeasureSet.range_map_comp
    (fun n => measurable_empPrim hXm (P.map (X 0)) n) htight (continuous_eval_const (⊤ : EReal))
  have hrepr : ∀ n, (fun ω => empPrim (P.map (X 0)) (fun i => X i ω) n ⊤) =
      normSum (fun i ω => -X i ω) (-m) n := by
    intro n
    funext ω
    simp only [empPrim_map_apply hX₀ (hXm 0), hIdx_top, normSum]
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp_rw [hrepr] at h1
  have hindn : iIndepFun (fun i ω => -X i ω) P := hind.comp (fun _ x => -x) fun _ => measurable_neg
  have hidn : ∀ i, IdentDistrib (fun ω => -X i ω) (fun ω => -X 0 ω) P P := fun i =>
    (hid i).comp measurable_neg
  have hmem := memLp_two_of_isTightMeasureSet_center hindn hidn (fun i => (hXm i).neg) (-m) h1
  convert hmem.neg using 1
  funext ω
  simp

/-- **Necessity from tightness in `C_e`**: with `E|X| < ∞`, if `J𝔽_n` is tight in `C_e`, then
`E X² < ∞`. -/
theorem memLp_two_of_isTightMeasureSet_empPrimCe (hX : IIDSample μ P X)
    (hX₀ : Integrable (X 0) P)
    (htight : IsTightMeasureSet (range fun n => P.map fun ω => empPrimCe μ (fun i => X i ω) n)) :
    MemLp (X 0) 2 P := by
  have h := IsTightMeasureSet.range_map_comp (fun n => measurable_empPrimCe hX.measurable μ n)
    htight continuous_subtype_val
  have he : ∀ n, (fun ω => ((empPrimCe μ (fun i => X i ω) n : Ce) : C(EReal, ℝ))) =
      fun ω => empPrim μ (fun i => X i ω) n := fun n => rfl
  simp only [he] at h
  exact memLp_two_of_isTightMeasureSet_empPrim hX hX₀ h

/-- **Tightness in `C_e` is equivalent to a finite second moment**: with `E|X| < ∞`, `J𝔽_n` is
tight in `C_e` iff `E X² < ∞`. -/
theorem isTightMeasureSet_empPrimCe_iff
 (hX : IIDSample μ P X) (hX₀ : Integrable (X 0) P) :
    IsTightMeasureSet (range fun n => P.map fun ω => empPrimCe μ (fun i => X i ω) n) ↔
      MemLp (X 0) 2 P := by
  refine ⟨memLp_two_of_isTightMeasureSet_empPrimCe hX hX₀, fun hX2 => ?_⟩
  obtain ⟨ν, hG, -, -, hconv⟩ := (empirical_clt_Ce hX hX₀).2 hX2
  exact isTightMeasureSet_range_map_of_tendstoInDistribution
    (fun n => measurable_empPrimCe hX.measurable μ n) hconv

/-- For `a ≤ z` in `EReal`, `a ≠ ⊤`, the index function `h_a(z)` does not depend on `z`. -/
theorem hIdx_eq_of_le {a : EReal} (ha : a ≠ ⊤) {z : ℝ} (hz : a ≤ (z : EReal)) :
    hIdx a z = (max a 0).toReal := by
  induction a using EReal.rec with
  | bot => simp
  | top => exact absurd rfl ha
  | coe r =>
    have hrz : r ≤ z := EReal.coe_le_coe_iff.mp hz
    rw [hIdx_coe_eq, max_eq_right (sub_nonpos.mpr hrz), sub_zero]
    have : max (r : EReal) 0 = ((max r 0 : ℝ) : EReal) := by
      rw [EReal.coe_strictMono.monotone.map_max, EReal.coe_zero]
    rw [this, EReal.toReal_coe]

/-- **The limit vanishes at `α_F`**, in `C(EReal, ℝ)`: if `E X² < ∞`, then `J𝔽_n` converges in
distribution to a centered Gaussian `Z` carried by `C_e` with covariance `Cov(h_x(X), h_y(X))`,
and `Z(x) = 0` almost surely for every `x ≤ α_F`; in particular `Z(α_F) = 0` almost surely. -/
theorem empirical_clt_lowerEnd
    (hX : IIDSample μ P X) (hX₀ : Integrable (X 0) P) (hX2 : MemLp (X 0) 2 P) :
    ∃ ν : Measure C(EReal, ℝ), ∃ _ : IsGaussian ν,
      (∀ x, ∫ f, f x ∂ν = 0) ∧
      (∀ x y, ∫ f, f x * f y ∂ν = cov[fun ω => hIdx x (X 0 ω), fun ω => hIdx y (X 0 ω); P]) ∧
      (∀ᵐ f ∂ν, f ⊥ = 0) ∧
      (∀ x : EReal, x ≤ lowerEnd (cdf μ) → ∀ᵐ f ∂ν, f x = 0) ∧
      TendstoInDistribution (fun n ω => empPrim μ (fun i => X i ω) n) atTop id
        (fun _ => P) ν := by
  have := hX.isProbabilityMeasure
  have hμ : Integrable id μ := by
    rw [← hX.map_eq]
    exact (integrable_map_measure aestronglyMeasurable_id (hX.measurable 0).aemeasurable).mpr hX₀
  obtain ⟨ν, hG, hmean, hcov, hsupp, hconv⟩ :=
    tendstoInDistribution_of_memLp_two hX hX₀ hX2
  refine ⟨ν, hG, hmean, hcov, hsupp, fun x hx => ?_, hconv⟩
  have hF : IsCDF (cdf μ) := isCDF_cdf μ
  have hxtop : x ≠ ⊤ := ne_top_of_le_ne_top hF.lowerEnd_ne_top hx
  -- `h_x(X)` is almost surely constant
  have hconst : (fun ω => hIdx x (X 0 ω)) =ᵐ[P] fun _ => (max x 0).toReal := by
    filter_upwards [ae_all_inSupport hX hμ] with ω hω
    exact hIdx_eq_of_le hxtop (hx.trans (hω 0).1)
  have h0 : ∫ f, f x * f x ∂ν = 0 := by
    rw [hcov x x]
    exact covariance_self_of_ae_const hconst
  have h2 : MemLp (fun f : C(EReal, ℝ) => f x) 2 ν :=
    IsGaussian.memLp_dual ν (ContinuousMap.evalCLM ℝ x) 2 (by norm_num)
  have hint : Integrable (fun f : C(EReal, ℝ) => f x * f x) ν := h2.integrable_mul h2
  have hae := (integral_eq_zero_iff_of_nonneg (f := fun f : C(EReal, ℝ) => f x * f x)
    (fun f => mul_self_nonneg (f x)) hint).mp h0
  filter_upwards [hae] with f hf
  exact mul_self_eq_zero.mp hf

/-- **The limit vanishes at `α_F`**, in `C_e`: if `E X² < ∞`, then `J𝔽_n` converges in
distribution in `C_e` to a centered Gaussian `Z` with covariance `Cov(h_x(X), h_y(X))`, and
`Z(x) = 0` almost surely for every `x ≤ α_F`; in particular `Z(α_F) = 0` almost surely. -/
theorem empirical_clt_Ce_lowerEnd
 (hX : IIDSample μ P X) (hX₀ : Integrable (X 0) P)
    (hX2 : MemLp (X 0) 2 P) :
    ∃ ν' : Measure Ce, ∃ _ : IsGaussian ν',
      (∀ x, ∫ f, (f : C(EReal, ℝ)) x ∂ν' = 0) ∧
      (∀ x y, ∫ f, (f : C(EReal, ℝ)) x * (f : C(EReal, ℝ)) y ∂ν' =
        cov[fun ω => hIdx x (X 0 ω), fun ω => hIdx y (X 0 ω); P]) ∧
      (∀ x : EReal, x ≤ lowerEnd (cdf μ) →
        ∀ᵐ (f : Ce) ∂ν', (f : C(EReal, ℝ)) x = 0) ∧
      TendstoInDistribution (fun n ω => empPrimCe μ (fun i => X i ω) n) atTop id
        (fun _ => P) ν' := by
  have hme := measurableEmbedding_Ce_val
  obtain ⟨ν, hG, hmean, hcov, hsupp, hzero, hconv⟩ :=
    empirical_clt_lowerEnd hX hX₀ hX2
  have hmap : (ν.comap Subtype.val : Measure Ce).map Subtype.val = ν := by
    rw [hme.map_comap, Subtype.range_coe_subtype]
    exact Measure.restrict_eq_self_of_ae_mem (hsupp.mono fun f hf => mem_Ce.mpr hf)
  have hprob : IsProbabilityMeasure (ν.comap Subtype.val : Measure Ce) := ⟨by
    rw [← Set.preimage_univ (f := (Subtype.val : Ce → C(EReal, ℝ))),
      ← Measure.map_apply hme.measurable MeasurableSet.univ, hmap, measure_univ]⟩
  refine ⟨ν.comap Subtype.val, isGaussian_of_map_val ν _ hmap, fun x => ?_, fun x y => ?_,
    fun x hx => ?_, tendstoInDistribution_Ce_of hX.measurable ν (ν.comap Subtype.val) hmap hconv⟩
  · have := hmean x
    rw [← hmap, hme.integral_map] at this
    exact this
  · have := hcov x y
    rw [← hmap, hme.integral_map] at this
    exact this
  · have := hzero x hx
    rw [← hmap, hme.ae_map_iff] at this
    exact this

end Empirical

end QuantileProcess.IntegratedQuantile
