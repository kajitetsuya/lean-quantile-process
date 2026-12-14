/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.Core.Weak.Tight
import QuantileProcess.Core.CLT.SecondMoment
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Tightness of sequences of random elements

A sequence of random elements `Y n : Ω → E` is tight when the set of its laws
`range fun n => P.map (Y n)` is tight (`IsTightMeasureSet`). For measurable `Y n` and a finite
measure `P` this is the statement that for every `ε > 0` one compact `K` has `P(Y n ∉ K) ≤ ε`
for all `n` (`isTightMeasureSet_range_map_iff`).

* `isTightMeasureSet_range_map_of_tendstoInDistribution`: a sequence converging in distribution
  in a complete separable metric space is tight (from
  `EmpiricalProcess.isTightMeasureSet_range_of_weakConv` of the separate empirical-process
  package `EmpiricalProcess`, `Statistics/ConvolutionProof.lean`; the converse part of
  Prohorov's theorem);
* `IsTightMeasureSet.range_map_comp`: tightness is preserved by continuous maps;
* `IsTightMeasureSet.range_map_comp_subseq`: and by passing to a subsequence;
* `exists_norm_le_of_isTightMeasureSet`: tight sequences in a normed space are bounded in
  probability.
-/

namespace QuantileProcess.Core

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- For measurable random elements and a finite measure, tightness of the laws is uniform
tightness: for every `ε > 0` one compact `K` has `P(Y n ∉ K) ≤ ε` for all `n`. -/
theorem isTightMeasureSet_range_map_iff {E : Type*} [TopologicalSpace E] [T2Space E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [IsFiniteMeasure P] {Y : ℕ → Ω → E}
    (hY : ∀ n, Measurable (Y n)) :
    IsTightMeasureSet (range fun n => P.map (Y n)) ↔
      ∀ ε > 0, ∃ K : Set E, IsCompact K ∧ ∀ n, P.real {ω | Y n ω ∉ K} ≤ ε := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  constructor
  · intro h ε hε
    obtain ⟨K, hK, hKμ⟩ := h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
    refine ⟨K, hK, fun n => ?_⟩
    have h1 := hKμ (P.map (Y n)) ⟨n, rfl⟩
    rw [Measure.map_apply (hY n) hK.isClosed.isOpen_compl.measurableSet] at h1
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal hε.le h1
  · intro h ε hε
    rcases eq_or_ne ε ⊤ with rfl | hεt
    · exact ⟨∅, isCompact_empty, fun _ _ => le_top⟩
    obtain ⟨K, hK, hKY⟩ := h ε.toReal (ENNReal.toReal_pos hε.ne' hεt)
    refine ⟨K, hK, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [Measure.map_apply (hY n) hK.isClosed.isOpen_compl.measurableSet]
    have h1 := hKY n
    rw [measureReal_def] at h1
    rw [← ENNReal.ofReal_toReal hεt, ← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal h1

/-- A sequence converging in distribution in a complete separable metric space is tight:
`EmpiricalProcess.isTightMeasureSet_range_of_weakConv`, through
`EmpiricalProcess.weakConv_iff_tendstoInDistribution` applied to the limit law. -/
theorem isTightMeasureSet_range_map_of_tendstoInDistribution {E : Type*} [MetricSpace E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Y : ℕ → Ω → E} {Z : Ω' → E} (hY : ∀ n, Measurable (Y n))
    (h : TendstoInDistribution Y atTop Z (fun _ => P) P') :
    IsTightMeasureSet (range fun n => P.map (Y n)) := by
  have hw := (EmpiricalProcess.weakConv_iff_tendstoInDistribution (μ := fun _ : ℕ => P) hY
    (μ' := P'.map Z) measurable_id).2 (tendstoInDistribution_map_id h)
  rw [Measure.map_id] at hw
  exact EmpiricalProcess.isTightMeasureSet_range_of_weakConv hY hw

/-- Tightness is preserved by continuous maps. -/
theorem IsTightMeasureSet.range_map_comp {E E' : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [TopologicalSpace E'] [MeasurableSpace E'] [BorelSpace E']
    [T2Space E'] {Y : ℕ → Ω → E} (hY : ∀ n, Measurable (Y n))
    (h : IsTightMeasureSet (range fun n => P.map (Y n))) {f : E → E'} (hf : Continuous f) :
    IsTightMeasureSet (range fun n => P.map (fun ω => f (Y n ω))) := by
  refine (h.map hf).subset ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨P.map (Y n), ⟨n, rfl⟩, Measure.map_map hf.measurable (hY n)⟩

/-- Tightness passes to subsequences. -/
theorem IsTightMeasureSet.range_map_comp_subseq {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] {Y : ℕ → Ω → E}
    (h : IsTightMeasureSet (range fun n => P.map (Y n))) (φ : ℕ → ℕ) :
    IsTightMeasureSet (range fun n => P.map (Y (φ n))) :=
  h.subset fun _ ⟨n, hn⟩ => ⟨φ n, hn⟩

/-- Tight sequences in a normed space are bounded in probability. -/
theorem exists_norm_le_of_isTightMeasureSet {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [IsFiniteMeasure P] {Y : ℕ → Ω → E}
    (hY : ∀ n, Measurable (Y n)) (h : IsTightMeasureSet (range fun n => P.map (Y n)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ n, P.real {ω | R < ‖Y n ω‖} ≤ ε := by
  obtain ⟨K, hK, hKY⟩ := (isTightMeasureSet_range_map_iff hY).mp h ε hε
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  refine ⟨R, fun n => (measureReal_mono (fun ω hω => ?_)).trans (hKY n)⟩
  intro hmem
  exact (not_lt.mpr (hR _ hmem)) hω

/-- A single real random variable is bounded in probability. -/
theorem exists_measureReal_abs_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {S : Ω → ℝ} (hS : Measurable S) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, P.real {ω | M < |S ω|} ≤ ε := by
  set s : ℕ → Set Ω := fun k => {ω | (k : ℝ) < |S ω|} with hsdef
  have hsm : ∀ k, MeasurableSet (s k) := fun k =>
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hS)
  have hanti : Antitone s := fun k l hkl ω hω =>
    show (k : ℝ) < |S ω| from
      lt_of_le_of_lt (by exact_mod_cast hkl) (show (l : ℝ) < |S ω| from hω)
  have hinter : (⋂ k, s k) = ∅ := by
    ext ω
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨k, hk⟩ := exists_nat_ge |S ω|
    exact ⟨k, not_lt.mpr hk⟩
  have ht := tendsto_measure_iInter_atTop (μ := P) (fun k => (hsm k).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hinter, measure_empty] at ht
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
  refine ⟨k, ?_⟩
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal hε.le hk.le

/-- Real random variables bounded in probability uniformly in `n` have a tight set of laws. -/
theorem isTightMeasureSet_range_map_of_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {S : ℕ → Ω → ℝ} (hS : ∀ n, Measurable (S n))
    (h : ∀ ε > 0, ∃ M : ℝ, ∀ n, P.real {ω | M < |S n ω|} ≤ ε) :
    IsTightMeasureSet (range fun n => P.map (S n)) := by
  refine (isTightMeasureSet_range_map_iff hS).mpr fun ε hε => ?_
  obtain ⟨M, hM⟩ := h ε hε
  refine ⟨Icc (-M) M, isCompact_Icc, fun n => (measureReal_mono fun ω hω => ?_).trans (hM n)⟩
  by_contra hc
  exact hω (abs_le.mp (not_lt.mp hc))

/-! ### Tightness of real sequences -/

section Tight

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

private theorem bound_mul {a b : ℕ → Ω → ℝ}
    (ha : ∀ ε > 0, ∃ M : ℝ, ∀ n, P.real {ω | M < |a n ω|} ≤ ε)
    (hb : ∀ ε > 0, ∃ M : ℝ, ∀ n, P.real {ω | M < |b n ω|} ≤ ε) :
    ∀ ε > 0, ∃ M : ℝ, ∀ n, P.real {ω | M < |a n ω * b n ω|} ≤ ε := by
  intro ε hε
  obtain ⟨M₁, h₁⟩ := ha (ε / 2) (by positivity)
  obtain ⟨M₂, h₂⟩ := hb (ε / 2) (by positivity)
  refine ⟨max M₁ 0 * max M₂ 0, fun n => ?_⟩
  have hsub : {ω | max M₁ 0 * max M₂ 0 < |a n ω * b n ω|} ⊆
      {ω | M₁ < |a n ω|} ∪ {ω | M₂ < |b n ω|} := by
    intro ω hω
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hc hω
    rw [abs_mul] at hω
    have := mul_le_mul (hc.1.trans (le_max_left M₁ 0)) (hc.2.trans (le_max_left M₂ 0))
      (abs_nonneg _) (le_max_right _ _)
    linarith
  calc _ ≤ P.real ({ω | M₁ < |a n ω|} ∪ {ω | M₂ < |b n ω|}) := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (h₁ n) (h₂ n)
    _ = ε := by ring

private theorem bound_sub {a b : ℕ → Ω → ℝ}
    (ha : ∀ ε > 0, ∃ M : ℝ, ∀ n, P.real {ω | M < |a n ω|} ≤ ε)
    (hb : ∀ ε > 0, ∃ M : ℝ, ∀ n, P.real {ω | M < |b n ω|} ≤ ε) :
    ∀ ε > 0, ∃ M : ℝ, ∀ n, P.real {ω | M < |a n ω - b n ω|} ≤ ε := by
  intro ε hε
  obtain ⟨M₁, h₁⟩ := ha (ε / 2) (by positivity)
  obtain ⟨M₂, h₂⟩ := hb (ε / 2) (by positivity)
  refine ⟨M₁ + M₂, fun n => ?_⟩
  have hsub : {ω | M₁ + M₂ < |a n ω - b n ω|} ⊆ {ω | M₁ < |a n ω|} ∪ {ω | M₂ < |b n ω|} := by
    intro ω hω
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hc hω
    linarith [abs_sub (a n ω) (b n ω)]
  calc _ ≤ P.real ({ω | M₁ < |a n ω|} ∪ {ω | M₂ < |b n ω|}) := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (h₁ n) (h₂ n)
    _ = ε := by ring

private theorem bound_of_const_mul {a : ℕ → Ω → ℝ} {c : ℝ} (hc : c ≠ 0)
    (h : ∀ ε > 0, ∃ M : ℝ, ∀ n, P.real {ω | M < |c * a n ω|} ≤ ε) :
    ∀ ε > 0, ∃ M : ℝ, ∀ n, P.real {ω | M < |a n ω|} ≤ ε := by
  intro ε hε
  obtain ⟨M, hM⟩ := h ε hε
  have hc' : 0 < |c| := abs_pos.mpr hc
  refine ⟨M / |c|, fun n => (measureReal_mono fun ω hω => ?_).trans (hM n)⟩
  simp only [mem_ofPred_eq, abs_mul] at hω ⊢
  rw [div_lt_iff₀ hc'] at hω
  linarith

/-- Products of tight real sequences are tight. -/
theorem isTightMeasureSet_range_map_mul {a b : ℕ → Ω → ℝ} (ham : ∀ n, Measurable (a n))
    (hbm : ∀ n, Measurable (b n)) (ha : IsTightMeasureSet (range fun n => P.map (a n)))
    (hb : IsTightMeasureSet (range fun n => P.map (b n))) :
    IsTightMeasureSet (range fun n => P.map fun ω => a n ω * b n ω) :=
  isTightMeasureSet_range_map_of_bound (fun n => (ham n).mul (hbm n))
    (bound_mul (exists_bound_of_isTightMeasureSet ham ha)
      (exists_bound_of_isTightMeasureSet hbm hb))

/-- Differences of tight real sequences are tight. -/
theorem isTightMeasureSet_range_map_sub {a b : ℕ → Ω → ℝ} (ham : ∀ n, Measurable (a n))
    (hbm : ∀ n, Measurable (b n)) (ha : IsTightMeasureSet (range fun n => P.map (a n)))
    (hb : IsTightMeasureSet (range fun n => P.map (b n))) :
    IsTightMeasureSet (range fun n => P.map fun ω => a n ω - b n ω) :=
  isTightMeasureSet_range_map_of_bound (fun n => (ham n).sub (hbm n))
    (bound_sub (exists_bound_of_isTightMeasureSet ham ha)
      (exists_bound_of_isTightMeasureSet hbm hb))

/-- If `c · a_n` is tight for some `c ≠ 0`, then `a_n` is tight. -/
theorem isTightMeasureSet_range_map_of_const_mul {a : ℕ → Ω → ℝ} (ham : ∀ n, Measurable (a n))
    {c : ℝ} (hc : c ≠ 0) (h : IsTightMeasureSet (range fun n => P.map fun ω => c * a n ω)) :
    IsTightMeasureSet (range fun n => P.map (a n)) :=
  isTightMeasureSet_range_map_of_bound ham (bound_of_const_mul hc
    (exists_bound_of_isTightMeasureSet (fun n => (ham n).const_mul c) h))

omit [IsFiniteMeasure P] in
/-- Tightness passes along almost sure equality of each term. -/
theorem isTightMeasureSet_range_map_congr_ae {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {f g : ℕ → Ω → E} (hf : IsTightMeasureSet (range fun n => P.map (f n)))
    (h : ∀ n, f n =ᵐ[P] g n) : IsTightMeasureSet (range fun n => P.map (g n)) := by
  have e : (fun n => P.map (g n)) = fun n => P.map (f n) :=
    funext fun n => (Measure.map_congr (h n)).symm
  rw [e]
  exact hf

end Tight

/-! ### Tightness of laws of random elements -/

/-- If the laws of measurable random elements `Y n` form a tight family, then for every `ε > 0`
one compact set `K` satisfies `P(Y n ∉ K) ≤ ε` for all `n`. -/
theorem exists_isCompact_of_isTightMeasureSet {E : Type*} [TopologicalSpace E] [T2Space E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → E} (hY : ∀ n, Measurable (Y n))
    (htight : IsTightMeasureSet (range fun n => P.map (Y n))) :
    ∀ ε > 0, ∃ K : Set E, IsCompact K ∧ ∀ n, P.real {ω | Y n ω ∉ K} ≤ ε := by
  intro ε hε
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight
  obtain ⟨K, hK, hKμ⟩ := htight (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  refine ⟨K, hK, fun n => ?_⟩
  have h1 := hKμ (P.map (Y n)) ⟨n, rfl⟩
  rw [Measure.map_apply (hY n) hK.isClosed.isOpen_compl.measurableSet] at h1
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal hε.le h1

/-! ### Equicontinuity of compact sets -/

/-- A compact subset of `C([0, 1])` is uniformly equicontinuous. -/
theorem equicontinuous_of_isCompact {K : Set C(unitInterval, ℝ)} (hK : IsCompact K) {η : ℝ}
    (hη : 0 < η) :
    ∃ δ > 0, ∀ f ∈ K, ∀ s t : unitInterval, dist s t < δ → dist (f s) (f t) < η := by
  have hc : ContinuousOn (fun p : C(unitInterval, ℝ) × unitInterval => p.1 p.2) (K ×ˢ univ) :=
    continuous_eval.continuousOn
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp
    ((hK.prod isCompact_univ).uniformContinuousOn_of_continuous hc) η hη
  refine ⟨δ, hδ, fun f hf s t hst => h (f, s) ⟨hf, mem_univ _⟩ (f, t) ⟨hf, mem_univ _⟩ ?_⟩
  rw [Prod.dist_eq, dist_self]
  exact max_lt hδ hst

/-! ### Portmanteau for closed sets containing every term -/

section Portmanteau

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [TopologicalSpace.PseudoMetrizableSpace E]

/-- If `Y_n ⇝ ν` and every `Y_n` takes values in a closed set `C`, then `ν` is concentrated on
`C`. -/
theorem ae_mem_of_tendstoInDistribution_of_forall_mem {Y : ℕ → Ω → E} {ν : Measure E}
    [IsProbabilityMeasure ν] (hY : TendstoInDistribution Y atTop id (fun _ => P) ν) {C : Set E}
    (hC : IsClosed C) (hmem : ∀ n ω, Y n ω ∈ C) : ∀ᵐ g ∂ν, g ∈ C := by
  have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hY.tendsto hC
  have hn : ∀ n, (P.map (Y n)) C = 1 := fun n => by
    rw [Measure.map_apply_of_aemeasurable (hY.forall_aemeasurable n) hC.measurableSet]
    have : Y n ⁻¹' C = univ := eq_univ_of_forall fun ω => hmem n ω
    rw [this, measure_univ]
  simp only [ProbabilityMeasure.coe_mk, hn, limsup_const, Measure.map_id] at h
  have h1 : ν C = 1 := le_antisymm prob_le_one h
  exact ae_iff.mpr ((prob_compl_eq_zero_iff hC.measurableSet).mpr h1)

end Portmanteau

/-- Convergence in distribution to `ν₁ = ν₂`. -/
theorem tendstoInDistribution_congr_measure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {Y : ℕ → Ω → E} {ν₁ ν₂ : Measure E} [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] (h : TendstoInDistribution Y atTop id (fun _ => P) ν₁)
    (e : ν₁ = ν₂) : TendstoInDistribution Y atTop id (fun _ => P) ν₂ := by
  subst e
  exact h

end QuantileProcess.Core
