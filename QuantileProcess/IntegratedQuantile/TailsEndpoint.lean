/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.EndpointNondegen

/-!
# The endpoint limit

Let `X₁, X₂, …` be i.i.d. with law `μ`, cdf `F` and `K(x) = ∫_0^x (1 - F)`, let
`W_n = √n (GL_n - GL)` be the integrated quantile process (`iqProcL1 μ x n`) and
`U_n(1) = ∫_0^1 W_n` the endpoint of its primitive. If `E K(X₁)² < ∞`, then
`U_n(1) ⇝ N(0, Var K(X₁))`, with positive variance unless `X₁` is almost surely constant.

The proof is scalar. By the endpoint identity (`integral_iqProc`),
`U_n(1) = n^{-1/2} ∑_{i<n} (K(X_i) - E K(X₁)) + ∫_0^1 R_n`; the scalar central limit theorem applies
to the first term, and `∫_0^1 R_n → 0` in probability under (W) and (R3)
(`remainder_tendstoInMeasure_of_C3`). Condition (W) follows from `E K(X₁)² < ∞`
(`condW_of_memLp_intSurvivalFn`), so it is not a hypothesis.

* `endpoint_limit`: (W) holds and `U_n(1) ⇝ N(0, Var K(X₁))` under `E K(X₁)² < ∞`.
* `endpoint_limit_nondegenerate`: in addition, `Var K(X₁) > 0` and the limit is not a Dirac
  mass when `X₁` is not almost surely constant.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} {X : ℕ → Ω → ℝ}

/-- **Endpoint limit**: for an i.i.d. sample with `E K(X₁)² < ∞`, (W) holds and
`U_n(1) ⇝ N(0, Var K(X₁))`. -/
theorem endpoint_limit (hX : IIDSample μ P X)
    (hK : MemLp (fun ω => intSurvivalFn (cdf μ) (X 0 ω)) 2 P) :
    CondW μ ∧
      TendstoInDistribution (fun n ω => primL1 (iqProcL1 μ (fun i => X i ω) n) 1) atTop id
        (fun _ => P) (gaussianReal 0 (Var[fun ω => intSurvivalFn (cdf μ) (X 0 ω); P]).toNNReal) := by
  have hX' := hX
  obtain ⟨hXm, hind, hid, rfl⟩ := hX
  have hW : CondW (P.map (X 0)) := condW_of_memLp_intSurvivalFn (hXm 0) hK
  refine ⟨hW, ?_⟩
  set F : ℝ → ℝ := ⇑(cdf (P.map (X 0))) with hFdef
  have hF : IsCDF F := isCDF_cdf _
  have hKm : Measurable (intSurvivalFn F) := hF.continuous_intSurvivalFn.measurable
  -- the variables `ξ_i = K(X_i)`
  set ξ : ℕ → Ω → ℝ := fun i ω => intSurvivalFn F (X i ω) with hξdef
  have hξind : iIndepFun ξ P := hind.comp (fun _ => intSurvivalFn F) fun _ => hKm
  have hξid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P := fun i => (hid i).comp hKm
  have hξ2 : MemLp (ξ 0) 2 P := hK
  have hmeanξ : P[ξ 0] = ∫ y, intSurvivalFn F y ∂(P.map (X 0)) :=
    (integral_map (hXm 0).aemeasurable hKm.aestronglyMeasurable).symm
  set γ := gaussianReal 0 Var[ξ 0; P].toNNReal with hγdef
  -- the central limit theorem for the linear term
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub (P' := γ) (Y := id) HasLaw.id hξ2
    hξind hξid
  -- the endpoint `U_n(1)`
  set Y : ℕ → Ω → ℝ := fun n ω => primL1 (iqProcL1 (P.map (X 0)) (fun i => X i ω) n) 1
    with hYdef
  have hYm : ∀ n, AEMeasurable (Y n) P := fun n =>
    ((continuous_eval_const 1).measurable.comp
      (measurable_primL1_iqProcL1 (P.map (X 0)) hXm n)).aemeasurable
  -- the remainder is negligible
  have hC3 := ((memLp_intSurvivalFn_iff (hXm 0)).mp hK).2
  have hR := remainder_tendstoInMeasure_of_C3 hX' hW hC3
  have hdiff : ∀ n, 0 < n → ∀ ω, Y n ω - (√(n : ℝ))⁻¹ *
      (∑ k ∈ Finset.range n, ξ k ω - n * P[ξ 0]) =
        ∫ u in Ioo 0 1, remainderProc (P.map (X 0)) (fun i => X i ω) n u := by
    intro n hn ω
    simp only [hYdef]
    rw [primL1_iqProcL1_apply hW _ n 1, Set.Icc.coe_one,
      (integral_iqProc hW (fun i => X i ω) hn).2.2, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, hmeanξ]
    simp only [hξdef, hFdef]
    ring
  have hsmall : TendstoInMeasure P (Y - fun (n : ℕ) ω =>
      (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, ξ k ω - n * P[ξ 0])) atTop 0 := by
    rw [tendstoInMeasure_iff_norm] at hR ⊢
    intro ε hε
    refine (hR ε hε).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    congr 1
    ext ω
    simp only [mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply, sub_zero]
    rw [hdiff n hn ω]
  exact tendstoInDistribution_of_tendstoInMeasure_sub Y id hclt hsmall hYm

/-- **Endpoint limit with nondegeneracy**: for an i.i.d. sample with `E K(X₁)² < ∞`, if `X₁` is not
almost surely constant, then (W) holds, `v = Var K(X₁) > 0`, `U_n(1) ⇝ N(0, v)`, and the limit is
not a Dirac mass. -/
theorem endpoint_limit_nondegenerate (hX : IIDSample μ P X)
    (hK : MemLp (fun ω => intSurvivalFn (cdf μ) (X 0 ω)) 2 P)
    (hnc : ¬ ∃ c : ℝ, X 0 =ᵐ[P] fun _ => c) :
    CondW μ ∧ 0 < Var[fun ω => intSurvivalFn (cdf μ) (X 0 ω); P] ∧
      TendstoInDistribution (fun n ω => primL1 (iqProcL1 μ (fun i => X i ω) n) 1) atTop id
        (fun _ => P) (gaussianReal 0 (Var[fun ω => intSurvivalFn (cdf μ) (X 0 ω); P]).toNNReal) ∧
      ∀ c : ℝ, gaussianReal 0 (Var[fun ω => intSurvivalFn (cdf μ) (X 0 ω); P]).toNNReal ≠
        Measure.dirac c := by
  obtain ⟨hW, hlim⟩ := endpoint_limit hX hK
  obtain ⟨hXm, -, -, rfl⟩ := hX
  exact ⟨hW, (variance_intSurvivalFn_pos_iff (hXm 0) hK).mpr hnc, hlim,
    gaussianReal_variance_intSurvivalFn_ne_dirac (hXm 0) hK hnc⟩

end QuantileProcess.IntegratedQuantile
