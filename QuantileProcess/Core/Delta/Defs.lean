/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.Core.Weak.DBL
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Hadamard differentiability and the delta methods: statements

* `HadamardDiffAt ι φ s₀ φ'`: Hadamard differentiability of a map defined on a set
  parametrized by `ι : S → 𝔻`, tangentially to the whole space.
* `UniformHadamardDiffAt`: differentiability along moving base points (vdV–W (3.10.12)).
* `FunctionalDeltaMethod`, `CondDeltaMethodAS`: the statements of the functional delta method
  and the almost-sure conditional delta method. Both are proved
  (`Core/Delta/FunctionalDelta.lean`, `Core/Delta/ConditionalDelta.lean`).
-/

namespace QuantileProcess.Core

open Set Filter Topology MeasureTheory ProbabilityTheory

/-- `φ : S → 𝔼`, defined on the set `ι '' S ⊆ 𝔻`, is Hadamard differentiable at `s₀` tangentially
to `𝔻` with derivative `φ'`: for `t_n > 0`, `t_n → 0`, `h_n → h` and `s_n ∈ S` with
`ι s_n = ι s₀ + t_n h_n`, `(φ(s_n) - φ(s₀)) / t_n → φ'(h)`. -/
def HadamardDiffAt {S 𝔻 𝔼 : Type*} [NormedAddCommGroup 𝔻] [NormedSpace ℝ 𝔻]
    [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼] (ι : S → 𝔻) (φ : S → 𝔼) (s₀ : S)
    (φ' : 𝔻 →L[ℝ] 𝔼) : Prop :=
  ∀ (t : ℕ → ℝ) (h : ℕ → 𝔻) (hlim : 𝔻) (s : ℕ → S), (∀ n, 0 < t n) →
    Tendsto t atTop (𝓝 0) → Tendsto h atTop (𝓝 hlim) → (∀ n, ι (s n) = ι s₀ + t n • h n) →
    Tendsto (fun n => (t n)⁻¹ • (φ (s n) - φ s₀)) atTop (𝓝 (φ' hlim))

/-- **Functional delta method** (van der Vaart and Wellner 2023, *Weak Convergence and Empirical
Processes*, 2nd ed., Thm 3.10.4, p. 520), tangentially to the whole space, for second-countable
normed spaces with Borel σ-algebras and Borel measurable estimators (the cited theorem needs only
metrizable topological vector spaces). Specializations relative to the source, both harmless:
one probability space for every `n` (the source allows `Ω_n`), and all types in `Type`.

Let `φ` be defined on `D_φ = ι '' S` (with `ι` injective, so `φ` is a function on `D_φ`) and
Hadamard differentiable at `θ = ι s₀` tangentially to `𝔻`, with continuous linear derivative
`φ'`. If `r_n > 0`, `r_n → ∞`, `T_n` takes values in `S`, and `r_n (ι T_n - θ) → Z` in
distribution, then `r_n (φ(T_n) - φ(s₀)) → φ'(Z)` in distribution.

This combines the cited theorem with one standard fact: for Borel measurable maps into a
separable metric space, weak convergence in the sense of Hoffmann-Jørgensen is ordinary
convergence in distribution. The theorem allows real `t_n → 0`; Hadamard differentiability
is required here only along `t_n > 0`, which is all its proof uses when `r_n > 0`.

The statement is proved as `functionalDeltaMethod` (`Core/Delta/FunctionalDelta.lean`), from
`EmpiricalProcess.HadamardDirDiff.deltaMethod'`. -/
def FunctionalDeltaMethod : Prop :=
  ∀ {S 𝔻 𝔼 : Type} [NormedAddCommGroup 𝔻] [NormedSpace ℝ 𝔻] [MeasurableSpace 𝔻] [BorelSpace 𝔻]
    [SecondCountableTopology 𝔻] [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼] [MeasurableSpace 𝔼]
    [BorelSpace 𝔼] [SecondCountableTopology 𝔼] (ι : S → 𝔻) (φ : S → 𝔼) (s₀ : S)
    (φ' : 𝔻 →L[ℝ] 𝔼), Function.Injective ι → HadamardDiffAt ι φ s₀ φ' →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (T : ℕ → Ω → S) (r : ℕ → ℝ), (∀ n, 0 < r n) → Tendsto r atTop atTop →
      (∀ n, Measurable fun ω => ι (T n ω)) → (∀ n, Measurable fun ω => φ (T n ω)) →
      ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (Z : Ω' → 𝔻),
        TendstoInDistribution (fun n ω => r n • (ι (T n ω) - ι s₀)) atTop Z (fun _ => P) P' →
        TendstoInDistribution (fun n ω => r n • (φ (T n ω) - φ s₀)) atTop (φ' ∘ Z)
          (fun _ => P) P'

/-- Differentiability along moving base points, display (3.10.12) of van der Vaart and Wellner
(2023), tangentially to the whole space, for a map `φ` on a set parametrized by `ι : S → 𝔻`: for
`t_n > 0`, `t_n → 0`, base points `b_n` with `ι b_n → ι s₀`, `h_n → h`, and `s_n` with
`ι s_n = ι b_n + t_n h_n`, `(φ(s_n) - φ(b_n)) / t_n → φ'(h)`. (The display asks this along
`t_n ↓ 0`; requiring it along every `t_n > 0`, `t_n → 0` asks more of `φ`.) -/
def UniformHadamardDiffAt {S 𝔻 𝔼 : Type*} [NormedAddCommGroup 𝔻] [NormedSpace ℝ 𝔻]
    [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼] (ι : S → 𝔻) (φ : S → 𝔼) (s₀ : S)
    (φ' : 𝔻 →L[ℝ] 𝔼) : Prop :=
  ∀ (t : ℕ → ℝ) (h : ℕ → 𝔻) (hlim : 𝔻) (b s : ℕ → S), (∀ n, 0 < t n) →
    Tendsto t atTop (𝓝 0) → Tendsto (fun n => ι (b n)) atTop (𝓝 (ι s₀)) →
    Tendsto h atTop (𝓝 hlim) → (∀ n, ι (s n) = ι (b n) + t n • h n) →
    Tendsto (fun n => (t n)⁻¹ • (φ (s n) - φ (b n))) atTop (𝓝 (φ' hlim))

/-- **Conditional delta method almost surely** (van der Vaart and Wellner 2023, Thm 3.10.13,
p. 524), tangentially to the whole space, for a separable Banach space `𝔻` and a
second-countable normed space `𝔼` with Borel σ-algebras, and for conditional laws that are
uniform finite mixtures given the data.

Let `φ` be defined on `D_φ = ι '' S` (`ι` injective) and satisfy (3.10.12) at `ι s₀`
(`UniformHadamardDiffAt`).
Let `T_n` (the estimator) and `T̂_n(·, w)` (its bootstrap version, `w ∈ W_n`) take values in `S`.
If `√n (ι T_n - ι s₀)` converges in distribution to `ν`, `ι T_n → ι s₀` almost surely, and the
conditional laws of `√n (ι T̂_n - ι T_n)` converge to `ν` in `d_BL` almost surely (display
(3.10.9)), then the conditional laws of `√n (φ(T̂_n) - φ(T_n))` converge to `ν ∘ φ'⁻¹` in `d_BL`
almost surely (display (3.10.10)).

Standard facts added: the conditional expectations of finite mixtures are measurable, so the
outer and inner versions in (3.10.9)–(3.10.10) coincide and the second lines of those displays
hold trivially; in a separable Banach space every Borel probability measure is tight; and `∀ᵐ` is
convergence outside a null set, which is the outer almost-sure statement of the source.

This statement is proved as `condDeltaMethodAS` (`Core/Delta/ConditionalDelta.lean`),
from `EmpiricalProcess.UniformHadamardDirDiff.conditionalDeltaMethod_ae_of_continuous`. -/
def CondDeltaMethodAS : Prop :=
  ∀ {S 𝔻 𝔼 : Type} [NormedAddCommGroup 𝔻] [NormedSpace ℝ 𝔻] [MeasurableSpace 𝔻] [BorelSpace 𝔻]
    [CompleteSpace 𝔻] [SecondCountableTopology 𝔻] [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼] [MeasurableSpace 𝔼]
    [BorelSpace 𝔼] [SecondCountableTopology 𝔼] (ι : S → 𝔻) (φ : S → 𝔼) (s₀ : S)
    (φ' : 𝔻 →L[ℝ] 𝔼), Function.Injective ι → UniformHadamardDiffAt ι φ s₀ φ' →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : ℕ → Type) [∀ n, Fintype (W n)] [∀ n, Nonempty (W n)]
      (T : ℕ → Ω → S) (Tb : ∀ n, Ω → W n → S),
      (∀ n, Measurable fun ω => ι (T n ω)) → (∀ n w, Measurable fun ω => ι (Tb n ω w)) →
      (∀ n w, Measurable fun ω => φ (Tb n ω w)) → (∀ n, Measurable fun ω => φ (T n ω)) →
      ∀ (ν : Measure 𝔻) [IsProbabilityMeasure ν],
        TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (ι (T n ω) - ι s₀)) atTop id
          (fun _ => P) ν →
        (∀ᵐ ω ∂P, Tendsto (fun n => ι (T n ω)) atTop (𝓝 (ι s₀))) →
        (∀ᵐ ω ∂P, Tendsto (fun (n : ℕ) => dBL (unifLaw fun w =>
          √(n : ℝ) • (ι (Tb n ω w) - ι (T n ω))) ν) atTop (𝓝 0)) →
        ∀ᵐ ω ∂P, Tendsto (fun (n : ℕ) => dBL (unifLaw fun w =>
          √(n : ℝ) • (φ (Tb n ω w) - φ (T n ω))) (ν.map φ')) atTop (𝓝 0)

end QuantileProcess.Core
