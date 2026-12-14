/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import EmpiricalProcess.Statistics.ConvolutionProof

/-!
# Tightness and Prokhorov's theorem

The package uses one tightness notion, mathlib's `IsTightMeasureSet`.

* `isTightMeasureSet_range_of_tendsto`: a convergent sequence of laws on a Polish space is tight
  (Billingsley 1999, Thm 5.2; here from mathlib's converse Prokhorov theorem).
* `exists_isCompact_of_tendstoInDistribution`: the same for random elements converging in
  distribution, from `EmpiricalProcess.isTightMeasureSet_range_of_weakConv` of the separate
  empirical-process package `EmpiricalProcess` (`Statistics/ConvolutionProof.lean`).
* `isTightMeasureSet_of_approx`: tightness from compact sets whose `δ`-neighbourhoods carry
  mass `1 - ε` uniformly.
* `exists_tendsto_of_tight_of_dual`: a tight sequence of laws on a separable Banach space whose
  one-dimensional projections converge converges (Prokhorov, and uniqueness of laws with given
  characteristic functionals).
* `tendstoInDistribution_id_of`, `tendstoInDistribution_map_id`: replace a limit variable by its
  law.
-/

namespace QuantileProcess.Core

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal


/-- If for every `δ, ε > 0` some compact set has `δ`-neighbourhood of mass at least `1 - ε` under
every `ρ n`, then the sequence `ρ` is uniformly tight. -/
theorem isTightMeasureSet_of_approx {E : Type*} [MetricSpace E] [CompleteSpace E] [MeasurableSpace E]
    (ρ : ℕ → Measure E)
    (h : ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ K : Set E, IsCompact K ∧ ∀ n, ρ n (Metric.cthickening δ K)ᶜ ≤ ε) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set E, IsCompact K ∧ ∀ n, ρ n Kᶜ ≤ ε := by
  intro ε hε
  obtain ⟨ε', hε'pos, hε'sum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  choose K hK hKρ using fun j : ℕ =>
    h (1 / ((j : ℝ) + 1)) (by positivity) (ε' j) (hε'pos j)
  set L := ⋂ j : ℕ, Metric.cthickening (1 / ((j : ℝ) + 1)) (K j) with hL
  refine ⟨L, ?_, fun n => ?_⟩
  · refine TotallyBounded.isCompact_of_isClosed ?_
      (isClosed_iInter fun j => Metric.isClosed_cthickening)
    rw [Metric.totallyBounded_iff]
    intro r hr
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hr)
    obtain ⟨t, -, htf, hts⟩ := (hK j).finite_cover_balls (half_pos hr)
    refine ⟨t, htf, fun x hx => ?_⟩
    have hx' : x ∈ Metric.cthickening (1 / ((j : ℝ) + 1)) (K j) := mem_iInter.1 hx j
    have hx'' := Metric.cthickening_subset_thickening' (half_pos hr) hj (K j) hx'
    obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.1 hx''
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hts hy)
    refine mem_iUnion₂.2 ⟨z, hz, ?_⟩
    rw [Metric.mem_ball] at hyz ⊢
    calc dist x z ≤ dist x y + dist y z := dist_triangle _ _ _
      _ < r / 2 + r / 2 := add_lt_add hxy hyz
      _ = r := add_halves r
  · calc ρ n Lᶜ = ρ n (⋃ j : ℕ, (Metric.cthickening (1 / ((j : ℝ) + 1)) (K j))ᶜ) := by
          rw [hL, compl_iInter]
      _ ≤ ∑' j : ℕ, ρ n (Metric.cthickening (1 / ((j : ℝ) + 1)) (K j))ᶜ := measure_iUnion_le _
      _ ≤ ∑' j, (ε' j : ℝ≥0∞) := ENNReal.tsum_le_tsum fun j => hKρ j n
      _ ≤ ε := hε'sum.le

/-- A tight sequence of laws whose one-dimensional projections converge converges. -/
theorem exists_tendsto_of_tight_of_dual {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] (ρ : ℕ → ProbabilityMeasure E)
    (hT : IsTightMeasureSet {((ν : ProbabilityMeasure E) : Measure E) | ν ∈ range ρ})
    (γ : StrongDual ℝ E → ProbabilityMeasure ℝ)
    (hγ : ∀ L : StrongDual ℝ E, Tendsto (fun n => (ρ n).map L) atTop (𝓝 (γ L))) :
    ∃ μ₀ : ProbabilityMeasure E, Tendsto ρ atTop (𝓝 μ₀) ∧
      ∀ L : StrongDual ℝ E, μ₀.map L = γ L := by
  have hK := isCompact_closure_of_isTightMeasureSet hT
  have hmem : ∀ᶠ n in atTop, ρ n ∈ closure (range ρ) :=
    Eventually.of_forall fun n => subset_closure (mem_range_self n)
  have hcl : ∀ μ, MapClusterPt μ atTop ρ → ∀ L : StrongDual ℝ E, μ.map L = γ L := by
    intro μ hμ L
    have h1 : MapClusterPt (μ.map L) atTop ((fun ν : ProbabilityMeasure E => ν.map L) ∘ ρ) :=
      hμ.continuousAt_comp (ProbabilityMeasure.continuous_map L.continuous).continuousAt
    exact eq_of_nhds_neBot (h1.neBot.mono (inf_le_inf_left _ (hγ L)))
  obtain ⟨μ₀, -, hμ₀⟩ := hK.exists_mapClusterPt (f := atTop) (u := ρ) (le_principal_iff.2 hmem)
  refine ⟨μ₀, hK.tendsto_nhds_of_unique_mapClusterPt hmem fun μ _ hμ => ?_, hcl μ₀ hμ₀⟩
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one]
  have h1 := congrArg Subtype.val (hcl μ hμ L)
  have h2 := congrArg Subtype.val (hcl μ₀ hμ₀ L)
  have h1' : (μ : Measure E).map L = γ L := h1
  have h2' : (μ₀ : Measure E).map L = γ L := h2
  change charFun ((μ : Measure E).map L) 1 = charFun ((μ₀ : Measure E).map L) 1
  rw [h1', h2']

/-- Replace a limit variable by its law. -/
theorem tendstoInDistribution_id_of {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X : ℕ → Ω → E} {Z : Ω' → E} {ν : Measure E} [IsProbabilityMeasure ν] (hν : μ'.map Z = ν)
    (h : TendstoInDistribution X atTop Z (fun _ => P) μ') :
    TendstoInDistribution X atTop id (fun _ => P) ν := by
  refine ⟨h.forall_aemeasurable, aemeasurable_id, ?_⟩
  have e : (⟨ν.map id, inferInstance⟩ : ProbabilityMeasure E) = ⟨μ'.map Z, inferInstance⟩ :=
    Subtype.ext (by simp [hν])
  rw [e]
  exact h.tendsto

/-- A convergent sequence of laws is tight. -/
theorem isTightMeasureSet_range_of_tendsto {E : Type*} [MetricSpace E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {u : ℕ → ProbabilityMeasure E}
    {μ : ProbabilityMeasure E} (h : Tendsto u atTop (𝓝 μ)) :
    IsTightMeasureSet {((ν : ProbabilityMeasure E) : Measure E) | ν ∈ range u} := by
  have hS : IsCompact (insert μ (range u)) := h.isCompact_insert_range
  have := isTightMeasureSet_of_isCompact_closure (hS.isClosed.closure_eq ▸ hS)
  refine this.subset ?_
  rintro _ ⟨ν, hν, rfl⟩
  exact ⟨ν, mem_insert_of_mem _ hν, rfl⟩

/-- Convergence in distribution to a random element `Z` is convergence to `id` under its law. -/
theorem tendstoInDistribution_map_id {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : ℕ → Ω → E} {Z : Ω' → E}
    (h : TendstoInDistribution Y atTop Z (fun _ => P) P') :
    TendstoInDistribution Y atTop id (fun _ => P) (P'.map Z) where
  forall_aemeasurable := h.forall_aemeasurable
  aemeasurable_limit := measurable_id.aemeasurable
  tendsto := by
    have e : (⟨(P'.map Z).map id, inferInstance⟩ : ProbabilityMeasure E) =
        ⟨P'.map Z, inferInstance⟩ := Subtype.ext (Measure.map_id)
    rw [e]
    exact h.tendsto

/-- A sequence of measurable random elements converging in distribution is uniformly tight:
`EmpiricalProcess.isTightMeasureSet_range_of_weakConv` (van der Vaart and Wellner 2023, converse
part of Prohorov's theorem), through `EmpiricalProcess.weakConv_iff_tendstoInDistribution`
applied to the limit law. -/
theorem exists_isCompact_of_tendstoInDistribution {E : Type*} [MetricSpace E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y : ℕ → Ω → E}
    {Z : Ω' → E} (hY : ∀ n, Measurable (Y n))
    (h : TendstoInDistribution Y atTop Z (fun _ => P) P') :
    ∀ ε > 0, ∃ K : Set E, IsCompact K ∧ ∀ n, P.real {ω | Y n ω ∉ K} ≤ ε := by
  intro ε hε
  have hw := (EmpiricalProcess.weakConv_iff_tendstoInDistribution (μ := fun _ : ℕ => P) hY
    (μ' := P'.map Z) measurable_id).2 (tendstoInDistribution_map_id h)
  rw [Measure.map_id] at hw
  have htight := EmpiricalProcess.isTightMeasureSet_range_of_weakConv hY hw
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight
  obtain ⟨K, hK, hKμ⟩ := htight (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  refine ⟨K, hK, fun n => ?_⟩
  have h1 := hKμ (P.map (Y n)) ⟨n, rfl⟩
  rw [Measure.map_apply (hY n) hK.isClosed.isOpen_compl.measurableSet] at h1
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal hε.le h1

/-- A sequence converging in distribution converges along any sequence of indices tending to
infinity. -/
theorem tendstoInDistribution_comp_atTop {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → E} {Z : Ω' → E} (h : TendstoInDistribution X atTop Z (fun _ => P) P')
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    TendstoInDistribution (fun n => X (m n)) atTop Z (fun _ => P) P' :=
  ⟨fun n => h.forall_aemeasurable (m n), h.aemeasurable_limit, h.tendsto.comp hm⟩

end QuantileProcess.Core
