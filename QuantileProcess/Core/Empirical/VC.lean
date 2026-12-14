/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.Core.Empirical.Sample
import QuantileProcess.Core.Spaces.Defs
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Moments.Covariance
import EmpiricalProcess.VC.Subgraph

/-!
# VC classes and empirical processes indexed by functions: definitions

* `Shatters`, `IsVCClass`; `subgraph g = {s ≤ g(u)}` (van de Geer's convention) and
  `subgraphLT g = {s < g(u)}` (van der Vaart–Wellner's), `IsVCSubgraph`;
  `isVCClass_subgraphLT`: VC subgraphs give VC strict subgraphs.
* Bridges to the empirical-process package `EmpiricalProcess` (`EmpiricalProcess/VC/Basic.lean`,
  `EmpiricalProcess/VC/Subgraph.lean`): `Shatters` is `EmpiricalProcess.Shatters`;
  `isVCClass_iff_empiricalProcess` turns the form "for some `n`, no `n`-point set is shattered"
  into `EmpiricalProcess.IsVCClass` (bounded cardinality of shattered sets) by
  `EmpiricalProcess.isVCClass_iff_exists_not_shatters`; `subgraph` is
  `EmpiricalProcess.closedSubgraph` and `subgraphLT` is `EmpiricalProcess.subgraph`. The
  equivalence of the two subgraph conventions is `EmpiricalProcess.isVCSubgraph_iff_closedSubgraph`
  (van der Vaart and Wellner 2023, Problem 2.6.10, p. 219).
* `piecewiseLinearClass`: `{u ↦ (a + b u) 1{u ≤ c} + (d + e u) 1{u > c}}`.
* `classEmpProc P X n f = 𝔾_n f = n^{-1/2} ∑_{i<n} (f(X_i) - E f(X₀))`.
* `DonskerVCContinuous`: the Donsker theorem for a VC-subgraph class indexed continuously by
  `EReal`, in `C(EReal, ℝ)`. It is derived from the literature Prop
  `External.DonskerVCEquicontinuous` as `donskerVCContinuous_of_equicontinuous`
  (`Core/Empirical/DonskerContinuous.lean`).
-/

namespace QuantileProcess.Core

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- `C` shatters the finite set `S` if every subset of `S` is cut out by some member of `C`. -/
def Shatters {α : Type*} (C : Set (Set α)) (S : Finset α) : Prop :=
  ∀ T ⊆ S, ∃ c ∈ C, (S : Set α) ∩ c = T

/-- `C` is a VC class: for some `n`, no set of `n` points is shattered. -/
def IsVCClass {α : Type*} (C : Set (Set α)) : Prop :=
  ∃ n : ℕ, ∀ S : Finset α, S.card = n → ¬ Shatters C S

/-- The subgraph `{(u, s) : s ≤ g(u)}`, the convention of van de Geer (2006), Def. 4.4.1. -/
def subgraph (g : ℝ → ℝ) : Set (ℝ × ℝ) := {p | p.2 ≤ g p.1}

/-- A class of functions is VC-subgraph if its subgraphs form a VC class. -/
def IsVCSubgraph (𝒢 : Set (ℝ → ℝ)) : Prop := IsVCClass (subgraph '' 𝒢)

/-- The shattering relation is that of `EmpiricalProcess`. -/
theorem shatters_iff_empiricalProcess {α : Type*} {C : Set (Set α)} {S : Finset α} :
    Shatters C S ↔ EmpiricalProcess.Shatters C S :=
  Iff.rfl

/-- The form "for some `n`, no `n`-point set is shattered" of a VC class is the
bounded-cardinality form `EmpiricalProcess.IsVCClass`
(`EmpiricalProcess.isVCClass_iff_exists_not_shatters`). -/
theorem isVCClass_iff_empiricalProcess {α : Type*} {C : Set (Set α)} :
    IsVCClass C ↔ EmpiricalProcess.IsVCClass C :=
  EmpiricalProcess.isVCClass_iff_exists_not_shatters.symm

/-- `subgraph g = {s ≤ g(u)}` is `EmpiricalProcess.closedSubgraph g`. -/
theorem subgraph_eq_closedSubgraph (g : ℝ → ℝ) :
    subgraph g = EmpiricalProcess.closedSubgraph g :=
  rfl

theorem IsVCSubgraph.mono {𝒢 𝒢' : Set (ℝ → ℝ)} (h : IsVCSubgraph 𝒢) (h' : 𝒢' ⊆ 𝒢) :
    IsVCSubgraph 𝒢' :=
  isVCClass_iff_empiricalProcess.2
    ((isVCClass_iff_empiricalProcess.1 h).mono (Set.image_mono h'))

/-- The class `{u ↦ (a + b u) 1{u ≤ c} + (d + e u) 1{u > c}}`. -/
def piecewiseLinearClass : Set (ℝ → ℝ) :=
  {g | ∃ a b c d e : ℝ, g = fun u => if u ≤ c then a + b * u else d + e * u}

/-- The strict subgraph `{(u, s) : s < g(u)}`, the convention of van der Vaart and Wellner
(2023), §2.6.2, p. 206. -/
def subgraphLT (g : ℝ → ℝ) : Set (ℝ × ℝ) := {p | p.2 < g p.1}

/-- `subgraphLT g = {s < g(u)}` is `EmpiricalProcess.subgraph g`. -/
theorem subgraphLT_eq_subgraph (g : ℝ → ℝ) : subgraphLT g = EmpiricalProcess.subgraph g :=
  rfl

/-- A class that is VC-subgraph for the subgraphs `{s ≤ g(u)}` has VC strict subgraphs
(`EmpiricalProcess.isVCSubgraph_iff_closedSubgraph`: open and closed subgraphs have the same
VC-dimension, van der Vaart and Wellner 2023, Problem 2.6.10, p. 219). -/
theorem isVCClass_subgraphLT {𝒢 : Set (ℝ → ℝ)} (h : IsVCSubgraph 𝒢) :
    IsVCClass (subgraphLT '' 𝒢) :=
  isVCClass_iff_empiricalProcess.2
    (EmpiricalProcess.isVCSubgraph_iff_closedSubgraph.2 (isVCClass_iff_empiricalProcess.1 h))

/-- The empirical process `𝔾_n f = n^{-1/2} ∑_{i<n} (f(X_i) - E f(X₀))`. -/
noncomputable def classEmpProc {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (n : ℕ) (f : ℝ → ℝ) (ω : Ω) : ℝ :=
  (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (f (X i ω) - ∫ ω', f (X 0 ω') ∂P)

/-- **Donsker theorem for VC-subgraph classes, in the separable continuous-index form.**

Let `h : EReal → ℝ → ℝ` be continuous in the index for each `u`, measurable in `u` for each
index, with `{h_t}` VC-subgraph and with a measurable envelope `E` such that `E(X₁) ∈ L²`. For
i.i.d. `X_i` and any `C(EReal, ℝ)`-valued `Y_n` with
`Y_n(t) = n^{-1/2} ∑_{i<n} (h_t(X_i) - E h_t(X₁))`, there is a centered Gaussian measure `ν` on
`C(EReal, ℝ)` with `∫ f(s) f(t) dν = Cov(h_s(X₁), h_t(X₁))` such that `Y_n → ν` in
distribution.

This statement is derived, as `donskerVCContinuous_of_equicontinuous`
(`Core/Empirical/DonskerContinuous.lean`), from `DonskerVCEquicontinuous`, which is its only
literature content: asymptotic equicontinuity (2.1.8) of a pointwise separable VC-subgraph class
with square-integrable envelope (van der Vaart and Wellner 2023, Thm 2.6.8, p. 207, with Cor.
2.3.12, p. 178). Everything else listed below is proved there: the measurability and `L²`-continuity
steps, pointwise separability, tightness in `C(EReal, ℝ)` (which replaces the passage through `ℓ^∞`
and Thm 1.3.10), and the identification of the limit as a centered Gaussian measure with the given
covariance (through the scalar central limit theorem for every continuous linear functional and
Prokhorov's theorem). The breakdown below records the original argument.

* Literature:
  * van de Geer (2006), Thm 6.5.4.1, p. 30: a VC-subgraph class with a square-integrable
    envelope is `P`-Donsker.
  * van der Vaart and Wellner (2023), Ex. 1.5.10, p. 39, and §2.1.2, pp. 138–139: the limit has
    a version with uniformly `ρ_P`-continuous paths.
  * van der Vaart and Wellner (2023), Thm 1.3.10, p. 22: transfer of convergence to the closed
    subspace `C(EReal, ℝ)` of `ℓ^∞(EReal)`.
* Steps of the original proof of the empirical-process CLT in `A`:
  * pointwise measurability of the class, through continuity in the index and a countable
    dense subset of `EReal` (van de Geer sets measurability aside);
  * `L²(P)`-continuity of `t ↦ h_t` by dominated convergence, which makes the limit paths
    continuous;
  * the covariance of the limit, from its finite-dimensional laws.
* Standard facts:
  * for Borel measurable maps into the separable space `C(EReal, ℝ)`, convergence in the sense
    of Hoffmann-Jørgensen is ordinary convergence in distribution;
  * a centered Gaussian process with continuous paths on `EReal` induces a Gaussian measure on
    `C(EReal, ℝ)` in the Banach-space sense of `IsGaussian`: every continuous linear functional,
    a signed measure on `EReal`, has a Gaussian law, as a limit of finite combinations of
    evaluations. -/
def DonskerVCContinuous : Prop :=
  ∀ h : EReal → ℝ → ℝ, (∀ u, Continuous fun t => h t u) → (∀ t, Measurable (h t)) →
    IsVCSubgraph (range h) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (μ : Measure ℝ) (X : ℕ → Ω → ℝ), IIDSample μ P X →
      (∃ E : ℝ → ℝ, Measurable E ∧ (∀ t u, |h t u| ≤ E u) ∧ MemLp (fun ω => E (X 0 ω)) 2 P) →
      ∀ Y : ℕ → Ω → C(EReal, ℝ),
        (∀ n ω t, Y n ω t =
          (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (h t (X i ω) - ∫ ω', h t (X 0 ω') ∂P)) →
        ∃ ν : Measure C(EReal, ℝ), ∃ _ : IsGaussian ν,
          (∀ t, ∫ f, f t ∂ν = 0) ∧
          (∀ s t, ∫ f, f s * f t ∂ν = cov[fun ω => h s (X 0 ω), fun ω => h t (X 0 ω); P]) ∧
          TendstoInDistribution Y atTop id (fun _ => P) ν

end QuantileProcess.Core
