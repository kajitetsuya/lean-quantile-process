/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.TailsTwoSampleDet
import QuantileProcess.IntegratedQuantile.TailsSignSums
import QuantileProcess.Core.Empirical.Sample
import Mathlib.Probability.Independence.InfinitePi

/-!
# Two samples: random swaps

For an i.i.d. sequence `X` with law `μ`, the sample is `X_0, …, X_{n-1}` and the independent
copy is `X_n, …, X_{2n-1}`.

* `map_reindex_eq`: reindexing an i.i.d. sequence by an injection of `ℕ` does not change the
  joint law of the sequence (both are the infinite product of the common marginal).
* `measureReal_endStat_shift`: the copy's endpoint statistic has the law of the sample's.
* `measureReal_twoSample_ge`: with `D_n` the difference of the two endpoint statistics and
  `V_n = condVar n`, `P(V_n > 2r²)/12 ≤ P(|D_n| > r)`. Exchanging `X_i` and `X_{n+i}` for
  `i ∈ s` does not change the joint law and replaces `D_n = n^{-1/2} ∑ Δ_i` by
  `n^{-1/2} ∑ ε_i Δ_i`, so `P(|D_n| > r)` is the average over the `2ⁿ` sign patterns of
  `P(|n^{-1/2} ∑ ε_i Δ_i| > r)`, and `sign_sum_card` bounds the average below.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} {X : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- Reindexing an i.i.d. sequence by an injection does not change its joint law. -/
theorem map_reindex_eq (hX : IIDSample μ P X) {f : ℕ → ℕ} (hf : Function.Injective f) :
    P.map (fun ω k => X (f k) ω) = P.map (fun ω k => X k ω) := by
  rw [(hX.indep.precomp hf).map_fun_eq_infinitePi_map (fun i => hX.measurable (f i)),
    hX.indep.map_fun_eq_infinitePi_map hX.measurable]
  congr 1
  funext i
  rw [(hX.identDistrib (f i)).map_eq, (hX.identDistrib i).map_eq]

omit [IsProbabilityMeasure P] in
/-- Reindexing an i.i.d. sequence by an injection does not change the law of a measurable
statistic of the sequence. -/
theorem measureReal_reindex_eq (hX : IIDSample μ P X) {f : ℕ → ℕ} (hf : Function.Injective f)
    {Φ : (ℕ → ℝ) → ℝ} (hΦ : Measurable Φ) {S : Set ℝ} (hS : MeasurableSet S) :
    P.real {ω | Φ (fun k => X (f k) ω) ∈ S} = P.real {ω | Φ (fun k => X k ω) ∈ S} := by
  have hmeas : ∀ g : ℕ → ℕ, Measurable fun ω k => X (g k) ω :=
    fun g => measurable_pi_iff.mpr fun k => hX.measurable (g k)
  calc P.real {ω | Φ (fun k => X (f k) ω) ∈ S}
      = (P.map fun ω k => X (f k) ω).real (Φ ⁻¹' S) :=
        (map_measureReal_apply (hmeas f) (hΦ hS)).symm
    _ = (P.map fun ω k => X k ω).real (Φ ⁻¹' S) := by rw [map_reindex_eq hX hf]
    _ = P.real {ω | Φ (fun k => X k ω) ∈ S} :=
        map_measureReal_apply (measurable_pi_iff.mpr hX.measurable) (hΦ hS)

/-- The endpoint statistic of the copy has the law of that of the sample. -/
theorem measureReal_endStat_shift (hX : IIDSample μ P X) (m : ℝ) (n : ℕ) (c r : ℝ) :
    P.real {ω | r < |endStat (cdf μ) m n (fun i => X (n + i) ω) - c|} =
      P.real {ω | r < |endStat (cdf μ) m n (fun i => X i ω) - c|} := by
  have := hX.isProbabilityMeasure
  have hS : MeasurableSet {y : ℝ | r < |y - c|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_id.sub_const c))
  exact measureReal_reindex_eq hX (f := (n + ·)) (add_right_injective n)
    (measurable_endStat (isCDF_cdf μ) m n) hS

/-- **Random swaps.** `P(V_n > 2r²)/12 ≤ P(|D_n| > r)`. -/
theorem measureReal_twoSample_ge (hX : IIDSample μ P X) (hW : CondW μ) {n : ℕ} (hn : 0 < n)
    (m : ℝ) {r : ℝ} (hr : 0 < r) :
    P.real {ω | 2 * r ^ 2 < condVar n (fun j => X j ω)} / 12 ≤
      P.real {ω | r < |endStat (cdf μ) m n (fun i => X i ω) -
        endStat (cdf μ) m n (fun i => X (n + i) ω)|} := by
  have := hX.isProbabilityMeasure
  set F : ℝ → ℝ := ⇑(cdf μ) with hFdef
  have hF : IsCDF F := isCDF_cdf μ
  have hFl : IntegrableOn F (Iic 0) := integrableOn_cdf_Iic hW.1 0
  set T := (Finset.range n).powerset with hT
  -- the difference of the two endpoint statistics
  set D : (ℕ → ℝ) → ℝ := fun z =>
    endStat F m n z - endStat F m n (fun j => z (n + j)) with hD
  have hDm : Measurable D := (measurable_endStat hF m n).sub
    ((measurable_endStat hF m n).comp (measurable_pi_iff.mpr fun j => measurable_pi_apply (n + j)))
  have hS : MeasurableSet {y : ℝ | r < |y|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  set Δ : Ω → ℕ → ℝ := fun ω i =>
    pairDiff (fun j => X j ω) (fun j => X (n + j) ω) n i with hΔ
  -- swapping `X_i` and `X_{n+i}` for `i ∈ s` flips the signs of `Δ_i` for `i ∈ s`
  have hswap : ∀ s ∈ T, ∀ ω, D (fun k => X (swapPerm n s k) ω) =
      (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (if i ∈ s then -Δ ω i else Δ ω i) := by
    intro s hs ω
    have hs' : s ⊆ Finset.range n := Finset.mem_powerset.mp hs
    have h1 : endStat F m n (fun k => X (swapPerm n s k) ω) =
        endStat F m n (swapFst s (fun j => X j ω) (fun j => X (n + j) ω)) :=
      endStat_congr fun i hi => swapPerm_of_lt hs' hi (fun j => X j ω)
    have h2 : endStat F m n (fun j => X (swapPerm n s (n + j)) ω) =
        endStat F m n (swapSnd s (fun j => X j ω) (fun j => X (n + j) ω)) :=
      endStat_congr fun i hi => swapPerm_add hs' hi (fun j => X j ω)
    show endStat F m n (fun k => X (swapPerm n s k) ω) -
      endStat F m n (fun j => X (swapPerm n s (n + j)) ω) = _
    rw [h1, h2, endStat_sub_endStat hF hFl hW.2 hn m]
    congr 1
    exact Finset.sum_congr rfl fun i _ => pairDiff_swap s _ _ n i
  -- the swapped events
  set E : Finset ℕ → Set Ω := fun s =>
    {ω | r < |D (fun k => X (swapPerm n s k) ω)|} with hEdef
  have hEm : ∀ s, MeasurableSet (E s) := fun s =>
    (hDm.comp (measurable_pi_iff.mpr fun k => hX.measurable (swapPerm n s k))) hS
  have hE : ∀ s ∈ T, P.real (E s) = P.real {ω | r < |D (fun k => X k ω)|} := fun s hs =>
    measureReal_reindex_eq hX (swapPerm_injective (Finset.mem_powerset.mp hs)) hDm hS
  set A : Set Ω := {ω | 2 * r ^ 2 < condVar n (fun j => X j ω)} with hAdef
  have hAm : MeasurableSet A :=
    measurableSet_lt measurable_const
      ((measurable_condVar n).comp (measurable_pi_iff.mpr hX.measurable))
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  -- pointwise bound
  have hpt : ∀ ω,
      (2 : ℝ) ^ n / 12 * A.indicator 1 ω ≤ ∑ s ∈ T, (E s).indicator 1 ω := by
    intro ω
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω, Pi.one_apply, mul_one]
      have hsum : ∑ i ∈ Finset.range n, Δ ω i ^ 2 = n * condVar n (fun j => X j ω) := by
        simp only [condVar, hΔ]
        rw [← mul_assoc, mul_inv_cancel₀ hn'.ne', one_mul]
      have hω' : 2 * r ^ 2 < condVar n (fun j => X j ω) := hω
      have hpos : 0 < ∑ i ∈ Finset.range n, Δ ω i ^ 2 := by
        rw [hsum]; exact mul_pos hn' (lt_trans (by positivity) hω')
      have hcard := sign_sum_card n (Δ ω) hpos
      have hle : (((Finset.range n).powerset.filter fun s =>
          (∑ i ∈ Finset.range n, Δ ω i ^ 2) / 2 <
            (∑ i ∈ Finset.range n, if i ∈ s then -Δ ω i else Δ ω i) ^ 2).card : ℝ) ≤
          ∑ s ∈ T, (E s).indicator 1 ω := by
        rw [Finset.natCast_card_filter]
        refine Finset.sum_le_sum fun s hs => ?_
        split_ifs with hp
        · have hmem : ω ∈ E s := by
            show r < |D (fun k => X (swapPerm n s k) ω)|
            rw [hswap s hs ω]
            set Sg := ∑ i ∈ Finset.range n, (if i ∈ s then -Δ ω i else Δ ω i)
            have h3 : (n : ℝ) * r ^ 2 < Sg ^ 2 := by nlinarith
            have h4 : r ^ 2 < ((√(n : ℝ))⁻¹ * Sg) ^ 2 := by
              rw [mul_pow, inv_pow, Real.sq_sqrt hn'.le, lt_inv_mul_iff₀ hn']
              exact h3
            have h5 := sq_lt_sq.mp h4
            rwa [abs_of_pos hr] at h5
          rw [indicator_of_mem hmem, Pi.one_apply]
        · exact indicator_nonneg (fun _ _ => zero_le_one) _
      linarith
    · rw [indicator_of_notMem hω, mul_zero]
      exact Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _
  have hIA : Integrable (A.indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hAm
  have hIE : ∀ s, Integrable ((E s).indicator (1 : Ω → ℝ)) P :=
    fun s => (integrable_const (1 : ℝ)).indicator (hEm s)
  have hint : ∫ ω, (2 : ℝ) ^ n / 12 * A.indicator 1 ω ∂P ≤
      ∫ ω, ∑ s ∈ T, (E s).indicator 1 ω ∂P :=
    integral_mono (hIA.const_mul _) (integrable_finsetSum _ fun s _ => hIE s) hpt
  rw [integral_const_mul, integral_indicator_one hAm,
    integral_finsetSum _ fun s _ => hIE s,
    Finset.sum_congr rfl fun s _ => integral_indicator_one (hEm s),
    Finset.sum_congr rfl hE, Finset.sum_const, hT, Finset.card_powerset, Finset.card_range,
    nsmul_eq_mul] at hint
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  push_cast at hint
  show P.real A / 12 ≤ P.real {ω | r < |D (fun k => X k ω)|}
  have h12 :
      (2 : ℝ) ^ n * (P.real A / 12) ≤ 2 ^ n * P.real {ω | r < |D (fun k => X k ω)|} := by
    linarith
  exact le_of_mul_le_mul_left h12 h2n

end QuantileProcess.IntegratedQuantile
