/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Index shifts and measurability through a Lipschitz factorization

* `TendstoInDistribution.of_shift`, `TendstoInMeasure.of_shift`: convergence of `n ↦ X (n + 1)`
  gives convergence of `X` (the first term only needs to be measurable).
* `measurable_of_edist_le`: if `edist (f ω) (f ω') ≤ edist (g ω) (g ω')` and `g` is measurable,
  then `f` is measurable (`f` factors through the range of `g` by a `1`-Lipschitz map).
-/

namespace QuantileProcess.Core

open Set Filter Topology MeasureTheory ProbabilityTheory

theorem TendstoInDistribution.of_shift {Ω E Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ν : Measure Ω'} [IsProbabilityMeasure ν] {X : ℕ → Ω → E}
    {Z : Ω' → E} (h0 : AEMeasurable (X 0) μ)
    (h : TendstoInDistribution (fun n => X (n + 1)) atTop Z (fun _ => μ) ν) :
    TendstoInDistribution X atTop Z (fun _ => μ) ν where
  forall_aemeasurable n := by
    cases n with
    | zero => exact h0
    | succ n => exact h.forall_aemeasurable n
  aemeasurable_limit := h.aemeasurable_limit
  tendsto := (tendsto_add_atTop_iff_nat 1).mp h.tendsto

theorem TendstoInMeasure.of_shift {Ω E : Type*} [MeasurableSpace Ω] [EDist E] {μ : Measure Ω}
    {X : ℕ → Ω → E} {g : Ω → E} (h : TendstoInMeasure μ (fun n => X (n + 1)) atTop g) :
    TendstoInMeasure μ X atTop g := fun ε hε =>
  (tendsto_add_atTop_iff_nat 1).mp (h ε hε)

theorem TendstoInMeasure.shift {Ω E : Type*} [MeasurableSpace Ω] [EDist E] {μ : Measure Ω}
    {X : ℕ → Ω → E} {g : Ω → E} (h : TendstoInMeasure μ X atTop g) :
    TendstoInMeasure μ (fun n => X (n + 1)) atTop g := fun ε hε =>
  (tendsto_add_atTop_iff_nat 1).mpr (h ε hε)

theorem TendstoInDistribution.shift {Ω E Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ν : Measure Ω'} [IsProbabilityMeasure ν] {X : ℕ → Ω → E}
    {Z : Ω' → E} (h : TendstoInDistribution X atTop Z (fun _ => μ) ν) :
    TendstoInDistribution (fun n => X (n + 1)) atTop Z (fun _ => μ) ν where
  forall_aemeasurable n := h.forall_aemeasurable (n + 1)
  aemeasurable_limit := h.aemeasurable_limit
  tendsto := (tendsto_add_atTop_iff_nat 1).mpr h.tendsto

/-- A map that is `1`-Lipschitz relative to a measurable map is measurable. -/
theorem measurable_of_edist_le {Ω Y Z : Type*} [MeasurableSpace Ω] [EMetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [EMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {f : Ω → Y} {g : Ω → Z} (hg : Measurable g)
    (h : ∀ ω ω', edist (f ω) (f ω') ≤ edist (g ω) (g ω')) : Measurable f := by
  classical
  set k : range g → Y := fun z => f (Classical.choose z.2) with hk
  have hkf : ∀ ω, k ⟨g ω, mem_range_self ω⟩ = f ω := by
    intro ω
    have hc : g (Classical.choose (mem_range_self (f := g) ω)) = g ω :=
      Classical.choose_spec (mem_range_self (f := g) ω)
    have := h (Classical.choose (mem_range_self (f := g) ω)) ω
    rw [hc, edist_self, nonpos_iff_eq_zero, edist_eq_zero] at this
    exact this
  have hkc : Continuous k := by
    refine (LipschitzWith.of_edist_le fun z z' => ?_).continuous
    rcases z with ⟨_, ω, rfl⟩
    rcases z' with ⟨_, ω', rfl⟩
    calc edist (k ⟨g ω, _⟩) (k ⟨g ω', _⟩) = edist (f ω) (f ω') := by
          congr 1 <;> exact hkf _
      _ ≤ edist (g ω) (g ω') := h ω ω'
      _ = _ := rfl
  have : f = k ∘ fun ω => ⟨g ω, mem_range_self ω⟩ := funext fun ω => (hkf ω).symm
  rw [this]
  exact hkc.measurable.comp (hg.subtype_mk)

end QuantileProcess.Core
