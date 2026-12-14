/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.UnitInterval

/-!
# The function spaces

* `unifP`: Lebesgue measure on `(0, 1)`, a probability measure.
* `L1Unit = L¹(0, 1)` and `L1Real = L¹(ℝ)`.
* `C0Unit = {H ∈ C([0, 1]) : H 0 = 0}` and `Ce = {H ∈ C(EReal, ℝ) : H ⊥ = 0}`, closed
  subspaces with the uniform norm. The Alexiewicz spaces are represented isometrically by
  primitives: `A(0, 1)` by `C0Unit` through `J₀ h = ∫_0^· h`, and `A` by `Ce` through
  `J h = ∫_{-∞}^· h`.

Every space carries its Borel σ-algebra (the subspaces through `Subtype.borelSpace`).
-/

namespace QuantileProcess.Core

open Set MeasureTheory
open scoped ENNReal

/-- Lebesgue measure on `(0, 1)`. -/
noncomputable abbrev unifP : Measure ℝ := volume.restrict (Ioo 0 1)

instance : IsProbabilityMeasure unifP :=
  ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]; norm_num⟩

/-- `L¹(0, 1)`. -/
noncomputable abbrev L1Unit : Type := Lp ℝ 1 unifP

/-- `L¹(ℝ)`, the space of modified cdfs `G̃` with finite first moment. -/
noncomputable abbrev L1Real : Type := Lp ℝ 1 (volume : Measure ℝ)

/-- `L¹(μ)` on `ℝ` with its Borel σ-algebra. -/
noncomputable instance (μ : Measure ℝ) : MeasurableSpace (Lp ℝ 1 μ) := borel _

instance (μ : Measure ℝ) : BorelSpace (Lp ℝ 1 μ) := ⟨rfl⟩

/-- `C(EReal, ℝ)` with its Borel σ-algebra. -/
noncomputable instance : MeasurableSpace C(EReal, ℝ) := borel _

instance : BorelSpace C(EReal, ℝ) := ⟨rfl⟩

/-- `C([0, 1], ℝ)` with its Borel σ-algebra. -/
noncomputable instance : MeasurableSpace C(unitInterval, ℝ) := borel _

instance : BorelSpace C(unitInterval, ℝ) := ⟨rfl⟩

/-- `C_e = {H ∈ C(EReal, ℝ) : H(-∞) = 0}`, a closed subspace; it represents `A` through `J`. -/
noncomputable def Ce : Submodule ℝ C(EReal, ℝ) :=
  LinearMap.ker (ContinuousMap.evalCLM ℝ (⊥ : EReal) : C(EReal, ℝ) →L[ℝ] ℝ).toLinearMap

theorem mem_Ce {H : C(EReal, ℝ)} : H ∈ Ce ↔ H ⊥ = 0 := by
  simp [Ce]

theorem isClosed_Ce : IsClosed (Ce : Set C(EReal, ℝ)) := by
  have : (Ce : Set C(EReal, ℝ)) = {H | H ⊥ = 0} := Set.ext fun H => mem_Ce
  rw [this]
  exact isClosed_eq (continuous_eval_const _) continuous_const

instance : CompleteSpace Ce := isClosed_Ce.completeSpace_coe

/-- `C_0[0, 1] = {H ∈ C([0, 1]) : H(0) = 0}`, a closed subspace; it represents `A(0, 1)`
through `J₀`. -/
noncomputable def C0Unit : Submodule ℝ C(unitInterval, ℝ) :=
  LinearMap.ker (ContinuousMap.evalCLM ℝ (0 : unitInterval) :
    C(unitInterval, ℝ) →L[ℝ] ℝ).toLinearMap

theorem mem_C0Unit {H : C(unitInterval, ℝ)} : H ∈ C0Unit ↔ H 0 = 0 := by
  simp [C0Unit]

theorem isClosed_C0Unit : IsClosed (C0Unit : Set C(unitInterval, ℝ)) := by
  have : (C0Unit : Set C(unitInterval, ℝ)) = {H | H 0 = 0} := Set.ext fun H => mem_C0Unit
  rw [this]
  exact isClosed_eq (continuous_eval_const _) continuous_const

instance : CompleteSpace C0Unit := isClosed_C0Unit.completeSpace_coe

/-- `1 ≠ ∞` as a `Fact`, so that `L¹` instances (for example second countability) apply. -/
instance fact_one_ne_top : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩

/-! ### The covariance kernel of the Brownian bridge -/

/-- The covariance kernel `s ∧ t - st` of the Brownian bridge. -/
def covKernel (s t : ℝ) : ℝ := min s t - s * t

theorem continuous_covKernel : Continuous fun p : ℝ × ℝ => covKernel p.1 p.2 :=
  (continuous_fst.min continuous_snd).sub (continuous_fst.mul continuous_snd)

theorem abs_covKernel_le (s t : unitInterval) : |covKernel s t| ≤ 1 := by
  have := s.2.1; have := s.2.2; have := t.2.1; have := t.2.2
  have h1 : 0 ≤ (s : ℝ) * t := mul_nonneg s.2.1 t.2.1
  have h2 : (s : ℝ) * t ≤ 1 := by nlinarith [s.2.1, s.2.2, t.2.1, t.2.2]
  have h3 : 0 ≤ min (s : ℝ) t := le_min s.2.1 t.2.1
  have h4 : min (s : ℝ) t ≤ 1 := (min_le_left _ _).trans s.2.2
  rw [covKernel, abs_le]; constructor <;> linarith

end QuantileProcess.Core
