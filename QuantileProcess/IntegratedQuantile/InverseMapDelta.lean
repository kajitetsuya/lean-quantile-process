/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.InverseMap
import QuantileProcess.Core.Delta.Defs
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# The inverse map in delta-method form

The Hadamard differentiability of the inverse map restated in the form `HadamardDiffAt` used by
the functional delta method:

* `AdmissibleCDF F`: the domain `𝔻¹_F` of integrable cdfs `G` with `G = 0` below `α_F` and
  `G = 1` from `β_F` on;
* `primEmb F`: the embedding `G ↦ JG̃` of `𝔻¹_F` into `C(EReal, ℝ)`, which is injective;
* `invMap F`: the inverse map `G ↦ J_u G⁻¹ ∈ C([0, 1])` on `𝔻¹_F`;
* `hadamardDiffAt_inverse`: `invMap F` is Hadamard differentiable at `F`, tangentially to the
  whole space, with derivative `invDeriv F`.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory QuantileProcess.Core

variable {F G : ℝ → ℝ}

/-- `F ∈ 𝔻¹_F`. -/
theorem _root_.QuantileProcess.Core.IsIntegrableCDF.isAdmissibleCDF_self
    (hF : IsIntegrableCDF F) : IsAdmissibleCDF F F := by
  refine ⟨hF, fun y hy => hF.1.eq_zero_of_lt_lowerEnd hy, fun y hy => ?_⟩
  by_contra h
  have hz : ∀ z ∈ Ioi y, F z = 1 := fun z hz => by
    by_contra h'
    have hmem : (z : EReal) ≤ upperEnd F :=
      le_sSup (mem_image_of_mem _ (show z ∈ {x : ℝ | F x < 1} from
        lt_of_le_of_ne (hF.1.le_one z) h'))
    exact absurd (EReal.coe_le_coe_iff.mp (hmem.trans hy)) (not_le.mpr hz)
  have hc : Tendsto F (𝓝[>] y) (𝓝 (F y)) := (hF.1.rightCts y).mono Ioi_subset_Ici_self
  exact h (tendsto_nhds_unique hc (tendsto_const_nhds.congr'
    (eventually_nhdsWithin_of_forall fun z hz' => (hz z hz').symm)))

/-- The domain `𝔻¹_F` of the inverse map at `F`. -/
abbrev AdmissibleCDF (F : ℝ → ℝ) : Type := {G : ℝ → ℝ // IsAdmissibleCDF F G}

/-- The embedding `G ↦ JG̃` of `𝔻¹_F` into `C(EReal, ℝ)`. -/
noncomputable def primEmb (F : ℝ → ℝ) (G : AdmissibleCDF F) : C(EReal, ℝ) := prim G.1

theorem primEmb_injective (F : ℝ → ℝ) : Function.Injective (primEmb F) := fun G₁ G₂ h =>
  Subtype.ext (eq_of_prim_eq G₁.2.1 G₂.2.1 h)

open Classical in
/-- `J_u G⁻¹ ∈ C([0, 1])`, defined when `u ↦ ∫_0^u G⁻¹` is continuous on `[0, 1]` (in
particular for `G ∈ 𝔻¹`, `intQuantileFnC_apply`), and `0` otherwise. -/
noncomputable def intQuantileFnC (G : ℝ → ℝ) : C(unitInterval, ℝ) :=
  if h : ContinuousOn (intQuantileFn G) (Icc 0 1) then
    ⟨fun u => intQuantileFn G u, h.domRestrict⟩
  else 0

theorem intQuantileFnC_apply (hG : IsIntegrableCDF G) (u : unitInterval) :
    intQuantileFnC G u = intQuantileFn G u := by
  rw [intQuantileFnC, dite_eq_left (continuousOn_intQuantileFn hG)]
  rfl

/-- The inverse map `G ↦ J_u G⁻¹` on `𝔻¹_F`. -/
noncomputable def invMap (F : ℝ → ℝ) (G : AdmissibleCDF F) : C(unitInterval, ℝ) :=
  intQuantileFnC G.1

/-- **Hadamard differentiability of the inverse map, delta-method form**, with no literature
hypotheses: `G ↦ J_u G⁻¹` is Hadamard differentiable at `F` on `𝔻¹_F ⊆ C(EReal, ℝ)`,
tangentially to the whole space, with derivative `invDeriv F`. -/
theorem hadamardDiffAt_inverse
    (hF : IsIntegrableCDF F) (hQ : ContinuousOn (quantileFn F) (Ioo 0 1)) :
    HadamardDiffAt (primEmb F) (invMap F) ⟨F, hF.isAdmissibleCDF_self⟩ (invDeriv F) := by
  intro t h hlim s ht ht0 hh hs
  have hs' : ∀ n (x : EReal), prim (s n).1 x = prim F x + t n * h n x := fun n x => by
    have := congrArg (fun f : C(EReal, ℝ) => f x) (hs n)
    simpa [primEmb] using this
  have hHs0 : ∀ n, h n ⊥ = 0 := fun n => by
    have := hs' n ⊥
    simp only [prim_bot, zero_add] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (ht n).ne'
  have hpert : ∀ n (x : ℝ), intCdf (s n).1 x = intCdf F x + t n * h n x := fun n x => by
    rw [intCdf_eq_prim (s n).2.1, intCdf_eq_prim hF, hs' n x]
    ring
  have hunif := hadamard_inverse hF hQ ht ht0 hh hHs0 (fun n => (s n).2) hpert
  rw [ContinuousMap.tendsto_iff_tendstoUniformly]
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe] at hunif
  have hfun : (fun n (u : unitInterval) =>
      ((t n)⁻¹ • (invMap F (s n) - invMap F ⟨F, hF.isAdmissibleCDF_self⟩)) u) =
      fun n (u : Icc (0 : ℝ) 1) => (intQuantileFn (s n).1 u - intQuantileFn F u) / t n := by
    funext n u
    change (t n)⁻¹ * (intQuantileFnC (s n).1 u - intQuantileFnC F u) = _
    rw [intQuantileFnC_apply (s n).2.1, intQuantileFnC_apply hF]
    ring
  rw [hfun]
  convert hunif using 1
  funext u
  exact invDeriv_apply hF.1 hQ hlim u

end QuantileProcess.IntegratedQuantile
