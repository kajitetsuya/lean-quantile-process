/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.TailsBlockLaw
import QuantileProcess.IntegratedQuantile.TailsDyadic
import QuantileProcess.Core.Weak.TightSequence
import QuantileProcess.Core.Weak.Tight
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Dyadic blocks without a limit in `A(0, 1)`

Let `W_n` be the integrated quantile process of an i.i.d. sample with law `μ`, as a random
element of `L¹(0, 1)`, and `U_n = ∫_0^· W_n` its primitive in `C([0, 1])`. The summability
argument for Gaussian increments (`summable_of_isTightMeasureSet`) uses a limit `ν` of `U_n`
only through the laws of finitely many increments `g(b_{k+1}) - g(b_k)`. This file removes the
limit:

* `exists_subseq_tendstoInDistribution_of_isTightMeasureSet`: a tight sequence of random
  elements of a separable metric space has a subsequence converging in distribution
  (Prokhorov's theorem and the metrizability of the topology of convergence in distribution).
* `tendstoInDistribution_increment`: if `E[K(X₁)²] < ∞`, then for `0 ≤ a ≤ c < 1`,
  `U_n(c) - U_n(a) ⇝ N(0, Var g_{a,c}(X₁))`, with `g_{a,c}` the block function (the central
  limit theorem for the block variables, the remainder bound under (R3) and Slutsky's lemma).
* `summable_of_isTightMeasureSet_of_increment`: the summability argument with the increment
  laws given as one-dimensional limits along the whole sequence. Along a subsequence on which
  `U_n` converges to some `ν`, the increments of `ν` have the given Gaussian laws, and
  `summable_of_isTightMeasureSet` applies to the subsequence.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

/-- Convergence in distribution passes to subsequences. -/
theorem tendstoInDistribution_comp_strictMono {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Y : ℕ → Ω → E} {Z : Ω' → E}
    (h : TendstoInDistribution Y atTop Z (fun _ => P) P') {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    TendstoInDistribution (fun n => Y (φ n)) atTop Z (fun _ => P) P' :=
  ⟨fun n => h.forall_aemeasurable (φ n), h.aemeasurable_limit,
    h.tendsto.comp hφ.tendsto_atTop⟩

/-- **Prokhorov's theorem, sequential form.** A sequence of random elements of a separable
metric space whose laws form a tight set has a subsequence converging in distribution. -/
theorem exists_subseq_tendstoInDistribution_of_isTightMeasureSet {E : Type*} [MetricSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → E}
    (hY : ∀ n, Measurable (Y n)) (h : IsTightMeasureSet (range fun n => P.map (Y n))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ν : Measure E, ∃ _ : IsProbabilityMeasure ν,
      TendstoInDistribution (fun n => Y (φ n)) atTop id (fun _ => P) ν := by
  set ρ : ℕ → ProbabilityMeasure E := fun n => ⟨P.map (Y n), inferInstance⟩ with hρ
  have hT : IsTightMeasureSet {((μ : ProbabilityMeasure E) : Measure E) | μ ∈ range ρ} := by
    refine h.subset ?_
    rintro _ ⟨μ, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  obtain ⟨μ, -, φ, hφ, hlim⟩ :=
    (isCompact_closure_of_isTightMeasureSet hT).tendsto_subseq
      (fun n => subset_closure (mem_range_self n))
  refine ⟨φ, hφ, μ, inferInstance, fun n => (hY (φ n)).aemeasurable, aemeasurable_id, ?_⟩
  have hμ : (⟨(μ : Measure E).map id, inferInstance⟩ : ProbabilityMeasure E) = μ := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_id
  rw [hμ]
  exact hlim

/-- **Summability of Gaussian increments without a limit.** Let `Y_n` be random elements of
`L¹(0, 1)` whose laws form a tight set, and `b_0 ≤ b_1 ≤ ⋯` points of `[0, 1]` such that each
increment `U_n(b_{k+1}) - U_n(b_k)` of `U_n = primL1 Y_n` converges in distribution to
`N(0, s_k²)`, `s_k ≥ 0`. Then `∑_k s_k < ∞`. -/
theorem summable_of_isTightMeasureSet_of_increment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → Lp ℝ 1 unifP}
    (hY : ∀ n, Measurable (Y n)) (htight : IsTightMeasureSet (range fun n => P.map (Y n)))
    {b : ℕ → unitInterval} (hb : Monotone b) {s : ℕ → ℝ} (hs : ∀ k, 0 ≤ s k)
    (hinc : ∀ k, TendstoInDistribution
      (fun n ω => primL1 (Y n ω) (b (k + 1)) - primL1 (Y n ω) (b k)) atTop id (fun _ => P)
      (gaussianReal 0 (s k ^ 2).toNNReal)) :
    Summable s := by
  have hUm : ∀ n, Measurable (fun ω => primL1 (Y n ω)) := fun n =>
    primL1.continuous.measurable.comp (hY n)
  obtain ⟨φ, hφ, ν, hν, hU⟩ :=
    exists_subseq_tendstoInDistribution_of_isTightMeasureSet hUm
      (IsTightMeasureSet.range_map_comp hY htight primL1.continuous)
  refine summable_of_isTightMeasureSet (Y := fun n => Y (φ n)) (fun n => hY (φ n))
    (IsTightMeasureSet.range_map_comp_subseq htight φ) hU hb hs fun k => ?_
  have hD : Continuous fun g : C(unitInterval, ℝ) => g (b (k + 1)) - g (b k) :=
    (continuous_eval_const _).sub (continuous_eval_const _)
  have h1 := hU.continuous_comp hD
  have h2 := tendstoInDistribution_comp_strictMono (hinc k) hφ
  have e := tendsto_nhds_unique h1.tendsto h2.tendsto
  have e' := congrArg Subtype.val e
  simpa [Measure.map_id] using e'

section Law

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

end Law

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} {X : ℕ → Ω → ℝ}

/-- **The limit law of an increment.** For an i.i.d. sample with law `μ` and `E[K(X₁)²] < ∞`,
for `0 ≤ a ≤ c < 1`, `U_n(c) - U_n(a) ⇝ N(0, Var g_{a,c}(X₁))`, where `U_n = ∫_0^· W_n`. -/
theorem tendstoInDistribution_increment (hX : IIDSample μ P X)
    (hK : MemLp (fun ω => intSurvivalFn (cdf μ) (X 0 ω)) 2 P)
    {a c : unitInterval} (hac : a ≤ c) (hc : (c : ℝ) < 1) :
    TendstoInDistribution
      (fun n ω => primL1 (iqProcL1 μ (fun i => X i ω) n) c -
        primL1 (iqProcL1 μ (fun i => X i ω) n) a)
      atTop id (fun _ => P)
      (gaussianReal 0 (Var[fun ω => blockFun (cdf μ) a c (X 0 ω); P]).toNNReal) := by
  classical
  obtain ⟨hXm, hind, hid, hmap⟩ := hX
  subst hmap
  have hX : IIDSample (P.map (X 0)) P X := ⟨hXm, hind, hid, rfl⟩
  set μ := P.map (X 0) with hμdef
  set F := cdf μ with hFdef
  have hF : IsCDF F := isCDF_cdf μ
  have hac' : (a : ℝ) ≤ c := hac
  have hW : CondW μ := condW_of_memLp_intSurvivalFn (hXm 0) hK
  -- the block variables `ξ_i = g_{a,c}(X_i)`
  have hgm : Measurable (blockFun F a c) :=
    (continuous_blockFun hF a.2.1 hac' c.2.2).measurable
  set ξ : ℕ → Ω → ℝ := fun i ω => blockFun F a c (X i ω) with hξdef
  have hξind : iIndepFun ξ P := hind.comp (fun _ => blockFun F a c) fun _ => hgm
  have hξid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P := fun i => (hid i).comp hgm
  have hξ2 : MemLp (ξ 0) 2 P := by
    refine (hK.const_mul 2).of_le (hgm.comp (hXm 0)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_two]
    exact abs_blockFun_le hF a.2.1 hac' c.2.2 _
  have hmeanξ : P[ξ 0] = ∫ y, blockFun F a c y ∂μ :=
    (integral_map (hXm 0).aemeasurable hgm.aestronglyMeasurable).symm
  set γ := gaussianReal 0 Var[ξ 0; P].toNNReal with hγdef
  -- the central limit theorem for the linear increment
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub (P' := γ) (Y := id) HasLaw.id hξ2
    hξind hξid
  -- the increment of `U_n`
  set φ : C(unitInterval, ℝ) → ℝ := fun g => g c - g a with hφdef
  have hφ : Continuous φ := (continuous_eval_const c).sub (continuous_eval_const a)
  set Y : ℕ → Ω → ℝ := fun n ω => φ (primL1 (iqProcL1 μ (fun i => X i ω) n)) with hYdef
  have hYm : ∀ n, AEMeasurable (Y n) P := fun n =>
    (hφ.measurable.comp (measurable_primL1_iqProcL1 μ hXm n)).aemeasurable
  -- the remainder is small
  have hcond := (memLp_intSurvivalFn_iff (hXm 0)).mp hK
  have h3 := tendstoInMeasure_iqProcL1_sub_linL1_of_C3 hX hW hcond.2
  have hsmall : TendstoInMeasure P (Y - fun (n : ℕ) ω =>
      (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, ξ k ω - n * P[ξ 0])) atTop 0 := by
    rw [tendstoInMeasure_iff_norm] at h3 ⊢
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h3 (ε / 2) (half_pos hε)) (fun n => bot_le) (fun n => measure_mono fun ω hω => ?_)
    simp only [mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply, sub_zero] at hω ⊢
    have hlin := primL1_linL1_sub hW (fun i => X i ω) n hac hc
    set D := iqProcL1 μ (fun i => X i ω) n - linL1 μ (fun i => X i ω) n
    have hD : Y n ω - (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, ξ k ω - n * P[ξ 0]) =
        primL1 D c - primL1 D a := by
      simp only [hYdef, hφdef, hξdef, D, map_sub, ContinuousMap.sub_apply]
      rw [hmeanξ, ← hlin]
      ring
    rw [hD] at hω
    have h1 : ‖primL1 D c‖ ≤ ‖D‖ := (ContinuousMap.norm_coe_le_norm _ c).trans
      (norm_primL1_apply_le D)
    have h2 : ‖primL1 D a‖ ≤ ‖D‖ := (ContinuousMap.norm_coe_le_norm _ a).trans
      (norm_primL1_apply_le D)
    have h4 := norm_sub_le (primL1 D c) (primL1 D a)
    linarith
  -- Slutsky's lemma
  exact tendstoInDistribution_of_tendstoInMeasure_sub Y id hclt hsmall hYm

end QuantileProcess.IntegratedQuantile
