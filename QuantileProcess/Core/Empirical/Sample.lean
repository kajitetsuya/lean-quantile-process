/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# I.i.d. samples

The one sample encoding of the package.

* `IIDSample μ P X`: `X : ℕ → Ω → ℝ` is an i.i.d. sequence on `(Ω, P)` with law `μ`
  (measurable, independent, identically distributed, `P ∘ X₀⁻¹ = μ`).
* `sampleLaw μ n = μ^⊗n` on `Fin n → ℝ`; `IIDSample.map_fin`: the first `n` observations of an
  i.i.d. sequence have law `μ^⊗n`.
* `canonP μ = μ^⊗ℕ` on `ℕ → ℝ`, with the coordinates an i.i.d. sample (`iidSample_canonP`);
  `restrictN n` keeps the first `n` coordinates, and `finSeq` extends a finite sample by `0`.
* `tendstoInDistribution_canon_iff`: convergence in distribution of statistics of finite
  samples is the same under `μ^⊗n` and under the canonical sequence.
-/

namespace QuantileProcess.Core

open Set Filter Topology MeasureTheory ProbabilityTheory

/-- `X` is an i.i.d. sequence on `(Ω, P)` whose common law is `μ`. -/
structure IIDSample {Ω : Type*} [MeasurableSpace Ω] (μ : Measure ℝ) (P : Measure Ω)
    (X : ℕ → Ω → ℝ) : Prop where
  measurable : ∀ i, Measurable (X i)
  indep : iIndepFun X P
  identDistrib : ∀ i, IdentDistrib (X i) (X 0) P P
  map_eq : P.map (X 0) = μ

/-- The law `μ^⊗n` of a sample of size `n`. -/
noncomputable def sampleLaw (μ : Measure ℝ) (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => μ

instance (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (sampleLaw μ n) := by
  unfold sampleLaw
  infer_instance

/-- The sample `x_0, …, x_{n-1}` as a sequence, extended by `0`. -/
def finSeq {n : ℕ} (x : Fin n → ℝ) : ℕ → ℝ := fun i => if h : i < n then x ⟨i, h⟩ else 0

/-- The first `n` coordinates. -/
def restrictN (n : ℕ) (ω : ℕ → ℝ) : Fin n → ℝ := fun i => ω i

theorem measurable_restrictN (n : ℕ) : Measurable (restrictN n) := by
  unfold restrictN
  fun_prop

theorem finSeq_restrictN (n : ℕ) (ω : ℕ → ℝ) {i : ℕ} (hi : i < n) :
    finSeq (restrictN n ω) i = ω i := by
  simp [finSeq, restrictN, hi]

namespace IIDSample

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure ℝ} {P : Measure Ω} {X : ℕ → Ω → ℝ}

theorem map_eq_of (hX : IIDSample μ P X) (i : ℕ) : P.map (X i) = μ := by
  rw [(hX.identDistrib i).map_eq, hX.map_eq]

/-- The first `n` observations have law `μ^⊗n`. -/
theorem map_fin [IsProbabilityMeasure P] (hX : IIDSample μ P X) (n : ℕ) :
    P.map (fun ω (i : Fin n) => X i ω) = sampleLaw μ n := by
  have hind : iIndepFun (fun i : Fin n => X i) P := hX.indep.precomp Fin.val_injective
  rw [(iIndepFun_iff_map_fun_eq_pi_map (μ := P) (f := fun i : Fin n => X i)
    fun i => (hX.measurable i).aemeasurable).mp hind,
    sampleLaw]
  congr 1
  funext i
  exact hX.map_eq_of i

theorem isProbabilityMeasure [IsProbabilityMeasure P] (hX : IIDSample μ P X) :
    IsProbabilityMeasure μ := by
  rw [← hX.map_eq]
  infer_instance

end IIDSample

/-! ### The canonical sequence -/

/-- The product law `μ^⊗ℕ` on `ℕ → ℝ`. -/
noncomputable def canonP (μ : Measure ℝ) [IsProbabilityMeasure μ] : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ => μ

instance (μ : Measure ℝ) [IsProbabilityMeasure μ] : IsProbabilityMeasure (canonP μ) := by
  unfold canonP
  infer_instance

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- The coordinates of the canonical sequence are an i.i.d. sample with law `μ`. -/
theorem iidSample_canonP : IIDSample μ (canonP μ) (fun i ω => ω i) := by
  refine ⟨fun i => measurable_pi_apply i, ?_, fun i => ?_, ?_⟩
  · exact iIndepFun_infinitePi (P := fun _ => μ) (X := fun _ => id) fun _ => measurable_id
  · refine ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable, ?_⟩
    simp only [canonP, Measure.infinitePi_map_eval]
  · exact Measure.infinitePi_map_eval (fun _ => μ) 0

theorem map_restrictN_canonP (n : ℕ) : (canonP μ).map (restrictN n) = sampleLaw μ n :=
  (iidSample_canonP μ).map_fin n

theorem measure_restrictN_preimage (n : ℕ) {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) :
    canonP μ (restrictN n ⁻¹' S) = sampleLaw μ n S := by
  rw [← map_restrictN_canonP μ n, Measure.map_apply (measurable_restrictN n) hS]

/-- Convergence in distribution transfers between the canonical sequence and the samples. -/
theorem tendstoInDistribution_canon_iff {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (Φ : ∀ n, (Fin n → ℝ) → E) (hΦ : ∀ n, Measurable (Φ n))
    (ν : Measure E) [IsProbabilityMeasure ν] :
    TendstoInDistribution (fun n ω => Φ n (restrictN n ω)) atTop id (fun _ => canonP μ) ν ↔
      TendstoInDistribution Φ atTop id (fun n => sampleLaw μ n) ν := by
  have hmap : ∀ n, (canonP μ).map (fun ω => Φ n (restrictN n ω)) = (sampleLaw μ n).map (Φ n) :=
    fun n => by
      rw [← map_restrictN_canonP μ n, Measure.map_map (hΦ n) (measurable_restrictN n)]
      rfl
  constructor
  · intro h
    refine ⟨fun n => (hΦ n).aemeasurable, h.aemeasurable_limit, ?_⟩
    refine h.tendsto.congr fun n => ?_
    exact Subtype.ext (hmap n)
  · intro h
    refine ⟨fun n => ((hΦ n).comp (measurable_restrictN n)).aemeasurable,
      h.aemeasurable_limit, ?_⟩
    refine h.tendsto.congr fun n => ?_
    exact Subtype.ext (hmap n).symm

theorem continuous_finSeq (n : ℕ) : Continuous (finSeq : (Fin n → ℝ) → ℕ → ℝ) := by
  refine continuous_pi fun i => ?_
  by_cases h : i < n
  · simp only [finSeq, dite_eq_left h]
    exact continuous_apply _
  · simp only [finSeq, dite_eq_right h]
    exact continuous_const

/-- Two independent i.i.d. samples. -/
structure TwoSample {Ω : Type*} [MeasurableSpace Ω] (μX μY : Measure ℝ) (P : Measure Ω)
    (X Y : ℕ → Ω → ℝ) : Prop where
  fst : IIDSample μX P X
  snd : IIDSample μY P Y
  indep : IndepFun (fun ω i => X i ω) (fun ω i => Y i ω) P

end QuantileProcess.Core
