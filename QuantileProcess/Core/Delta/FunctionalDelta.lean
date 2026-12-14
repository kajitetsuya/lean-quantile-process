/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.Core.Delta.Defs
import EmpiricalProcess.Statistics.DeltaMethod

/-!
# Proof of the functional delta method

* `functionalDeltaMethod`: a proof of `FunctionalDeltaMethod`, the functional delta method
  (van der Vaart and Wellner 2023, *Weak Convergence and Empirical Processes*, 2nd ed.,
  Thm 3.10.4, p. 520) tangentially to the whole space.
* `deltaSet`, `deltaClosure`: the sets `B_m` and `A_k = closure (⋃_{m ≥ k} B_m)` of the extended
  continuous mapping argument, used by the tangential version (`Core/Delta/Tangential.lean`).

The proof comes from the separate empirical-process package `EmpiricalProcess`:
`EmpiricalProcess.HadamardDirDiff.deltaMethod'` is Thm 3.10.4 for a Hadamard directionally
differentiable map (increments `t_n > 0` only) on a domain `D_φ ⊆ 𝔻`. The bridging steps are:

* `φ` on `S` becomes the map `x ↦ φ(ι⁻¹ x)` on `D_φ = range ι` (`ι` injective), and
  `HadamardDiffAt ι φ s₀ φ'` is `EmpiricalProcess.HadamardDirDiff` of that map at `ι s₀`
  tangentially to `D₀ = 𝔻`;
* the limit is taken in law form, `X₀ = id` under `P' ∘ Z⁻¹`, which is separable because `𝔻` is
  second countable;
* for measurable maps the package's weak convergence `WeakConv` is Mathlib's
  `TendstoInDistribution` (`EmpiricalProcess.weakConv_iff_tendstoInDistribution`), and
  `(P' ∘ Z⁻¹) ∘ φ'⁻¹ = P' ∘ (φ' ∘ Z)⁻¹`.
-/

namespace QuantileProcess.Core

open Set Filter Topology MeasureTheory ProbabilityTheory

section

variable {S 𝔻 𝔼 : Type*} [NormedAddCommGroup 𝔻] [NormedSpace ℝ 𝔻]
  [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼]

/-- The set of `h` for which some `s` satisfies `ι s = ι s₀ + r⁻¹ h` and
`r (φ(s) - φ(s₀)) ∈ F`. -/
def deltaSet (ι : S → 𝔻) (φ : S → 𝔼) (s₀ : S) (r : ℝ) (F : Set 𝔼) : Set 𝔻 :=
  {h | ∃ s, ι s = ι s₀ + r⁻¹ • h ∧ r • (φ s - φ s₀) ∈ F}

/-- The closed sets `A_k = closure (⋃_{m ≥ k} B_m)`. -/
def deltaClosure (ι : S → 𝔻) (φ : S → 𝔼) (s₀ : S) (r : ℕ → ℝ) (F : Set 𝔼) (k : ℕ) :
    Set 𝔻 :=
  closure (⋃ m ≥ k, deltaSet ι φ s₀ (r m) F)

theorem deltaClosure_antitone (ι : S → 𝔻) (φ : S → 𝔼) (s₀ : S) (r : ℕ → ℝ) (F : Set 𝔼) :
    Antitone (deltaClosure ι φ s₀ r F) := fun _ _ hk =>
  closure_mono (biUnion_mono (fun _ hm => le_trans hk hm) fun _ _ => Subset.rfl)

end

/-- **Functional delta method** (van der Vaart and Wellner 2023, Thm 3.10.4, p. 520), from
`EmpiricalProcess.HadamardDirDiff.deltaMethod'` with `D_φ = range ι` and `D₀ = 𝔻`. -/
theorem functionalDeltaMethod : FunctionalDeltaMethod := by
  intro S 𝔻 𝔼 _ _ _ _ _ _ _ _ _ _ ι φ s₀ φ' hι hφ Ω _ P _ T r hr hr_lim hιT hφT Ω' _ P' _ Z
    hZ
  classical
  have : Nonempty S := ⟨s₀⟩
  set φt : 𝔻 → 𝔼 := fun x => φ (Function.invFun ι x) with hφt_def
  have hφt : ∀ s, φt (ι s) = φ s := fun s => congrArg φ (Function.leftInverse_invFun hι s)
  have hD : EmpiricalProcess.HadamardDirDiff φt (range ι) (ι s₀) univ φ' := by
    refine ⟨φ'.continuous.continuousOn, fun t h h₀ _ ht0 ht hh hdom => ?_⟩
    choose s hs using hdom
    refine (hφ t h h₀ s ht0 ht hh fun n => hs n).congr fun n => ?_
    rw [← hs n, hφt, hφt]
  have hZm : AEMeasurable Z P' := hZ.aemeasurable_limit
  have hφZ : AEMeasurable (φ' ∘ Z) P' := φ'.continuous.measurable.comp_aemeasurable hZm
  have hXm : ∀ n, Measurable fun ω => r n • (ι (T n ω) - ι s₀) := fun n =>
    ((hιT n).sub measurable_const).const_smul (r n)
  have hYm : ∀ n, Measurable fun ω => r n • (φ (T n ω) - φ s₀) := fun n =>
    ((hφT n).sub measurable_const).const_smul (r n)
  have hconv : EmpiricalProcess.WeakConv (fun _ : ℕ => P)
      (fun n ω => r n • (ι (T n ω) - ι s₀)) atTop ((P'.map Z).map id) := by
    refine (EmpiricalProcess.weakConv_iff_tendstoInDistribution hXm measurable_id).2
      ⟨hZ.forall_aemeasurable, aemeasurable_id, ?_⟩
    convert hZ.tendsto using 3
    exact congrArg _ (Subtype.ext Measure.map_id)
  have hsep : ∃ K : Set 𝔻, TopologicalSpace.IsSeparable K ∧ (P'.map Z) (id ⁻¹' Kᶜ) = 0 :=
    ⟨univ, TopologicalSpace.isSeparable_univ_iff.2 inferInstance, by simp⟩
  have h := (hD.deltaMethod' (μ := fun _ : ℕ => P) hr_lim
    (Eventually.of_forall fun n ω => mem_range_self (T n ω)) measurable_id
    (fun _ => mem_univ _) hsep hconv).1
  simp only [hφt, id] at h
  rw [AEMeasurable.map_map_of_aemeasurable φ'.continuous.aemeasurable hZm] at h
  have h' := (EmpiricalProcess.weakConv_iff_tendstoInDistribution (μ' := P'.map (φ' ∘ Z))
    hYm measurable_id).1 (by rwa [Measure.map_id])
  refine ⟨h'.forall_aemeasurable, hφZ, ?_⟩
  convert h'.tendsto using 3
  exact congrArg _ (Subtype.ext Measure.map_id.symm)

end QuantileProcess.Core
