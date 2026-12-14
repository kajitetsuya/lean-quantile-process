/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.PPProcess.Defs
import Mathlib.MeasureTheory.Integral.Prod
import QuantileProcess.Core.Spaces.Separable

/-!
# The P–P process is a random element of `L¹(0, 1)`

`measurable_ppProcN`: for measurable samples `X, Y`, `ω ↦ √n (R_n - R)` is Borel measurable
into `L¹(0, 1)`. This is the measurability clause of convergence in distribution.

* `measurable_of_measurable_dist`: a map into a separable metric space is measurable once its
  distances to all points are.
* The distance from the P–P process to a fixed `e ∈ L¹(0, 1)` is `∫ |k(ω, u) - e(u)| du` for a
  jointly measurable `k`. Joint measurability of the empirical quantile `(ω, u) ↦ Q_n(ω)(u)` on
  `(0, 1)` comes from the Galois connection `Q_n(u) ≤ t ↔ u ≤ G_n(t)`.
-/

namespace QuantileProcess.PPProcess

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

/-- A map into a separable pseudometric space with its Borel σ-algebra is measurable once its
distances to all points are measurable. -/
theorem measurable_of_measurable_dist {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E] {f : Ω → E}
    (h : ∀ e, Measurable fun ω => dist (f ω) e) : Measurable f := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense E
  refine measurable_of_isOpen fun U hU => ?_
  have hUeq : U = ⋃ p ∈ {p : E × ℚ | p.1 ∈ D ∧ Metric.ball p.1 p.2 ⊆ U},
      Metric.ball p.1 (p.2 : ℝ) := by
    ext x
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop, Prod.exists]
    constructor
    · intro hx
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
      obtain ⟨e, he, hxe⟩ := Metric.mem_closure_iff.mp (hDd.closure_eq ▸ mem_univ x) (ε / 3)
        (by positivity)
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show ε / 3 < 2 * ε / 3 by linarith)
      refine ⟨e, r, ⟨he, fun z hz => hball ?_⟩, ?_⟩
      · rw [Metric.mem_ball] at hz ⊢
        calc dist z x ≤ dist z e + dist e x := dist_triangle _ _ _
          _ < 2 * ε / 3 + ε / 3 := by rw [dist_comm e x]; linarith
          _ = ε := by ring
      · rw [Metric.mem_ball]; linarith
    · rintro ⟨e, r, ⟨-, hsub⟩, hx⟩
      exact hsub hx
  rw [hUeq, preimage_iUnion₂]
  have hcount : {p : E × ℚ | p.1 ∈ D ∧ Metric.ball p.1 (p.2 : ℝ) ⊆ U}.Countable :=
    (hDc.prod (countable_univ (α := ℚ))).mono fun p hp => mem_prod.2 ⟨hp.1, mem_univ _⟩
  exact MeasurableSet.biUnion hcount fun p _ =>
    measurableSet_lt (h p.1) measurable_const

section Sample

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The empirical quantile on `(0, 1)`, set to `0` elsewhere. -/
noncomputable def empQuantileIoo (Y : ℕ → Ω → ℝ) (n : ℕ) (p : Ω × ℝ) : ℝ :=
  if p.2 ∈ Ioo (0 : ℝ) 1 then empQuantile (fun i => Y i p.1) n p.2 else 0

theorem measurable_empQuantileIoo {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {n : ℕ}
    (hn : 0 < n) : Measurable (empQuantileIoo Y n) := by
  refine measurable_of_Iic fun t => ?_
  have e : empQuantileIoo Y n ⁻¹' Iic t =
      {p : Ω × ℝ | p.2 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ≤ empCdf (fun i => Y i p.1) n t} ∪
        {p : Ω × ℝ | p.2 ∉ Ioo (0 : ℝ) 1 ∧ (0 : ℝ) ≤ t} := by
    ext p
    simp only [mem_preimage, mem_Iic, mem_union, mem_ofPred_eq, empQuantileIoo]
    by_cases hp : p.2 ∈ Ioo (0 : ℝ) 1
    · simp only [hp, ite_true, true_and, not_true_eq_false, false_and, or_false]
      exact quantile_empCdf_le_iff hn ⟨hp.1, hp.2.le⟩
    · simp [hp]
  rw [e]
  refine MeasurableSet.union (MeasurableSet.inter ?_ ?_) (MeasurableSet.inter ?_ ?_)
  · exact measurable_snd measurableSet_Ioo
  · exact measurableSet_le measurable_snd
      ((Core.measurable_empCdf_uncurry hY n).comp (measurable_fst.prodMk measurable_const) :
        Measurable fun p : Ω × ℝ => empCdf (fun i => Y i p.1) n t)
  · exact (measurable_snd measurableSet_Ioo).compl
  · exact MeasurableSet.const _

end Sample

/-- **The P–P process is measurable** in the sample. -/
theorem measurable_ppProcN (μX μY : Measure ℝ) [IsProbabilityMeasure μY] {Ω : Type*}
    [MeasurableSpace Ω] {X Y : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hY : ∀ i, Measurable (Y i)) (n : ℕ) :
    Measurable fun ω => ppProcN μX μY (fun i => X i ω) (fun i => Y i ω) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : ∀ ω, ppProcN μX μY (fun i => X i ω) (fun i => Y i ω) 0 = 0 := fun ω => by
      apply Lp.ext
      filter_upwards [coeFn_ppProcN μX μY (fun i => X i ω) (fun i => Y i ω) 0,
        Lp.coeFn_zero ℝ 1 unifP] with u h1 h2
      rw [h1, h2]; simp
    simp_rw [this]; exact measurable_const
  refine measurable_of_measurable_dist fun e => ?_
  set k : Ω × ℝ → ℝ := fun p => √(n : ℝ) *
    (empCdf (fun i => X i p.1) n (empQuantileIoo Y n p) - ppCurve μX μY p.2) with hk
  have hkm : Measurable k := by
    refine Measurable.const_mul (Measurable.sub ?_ ((monotone_ppCurve μX μY).measurable.comp
      measurable_snd)) _
    unfold empCdf
    exact (Finset.measurable_sum _ fun i _ => Measurable.ite
      (measurableSet_le ((hX i).comp measurable_fst) (measurable_empQuantileIoo hY hn))
      measurable_const measurable_const).const_mul _
  have hdist : ∀ ω, dist (ppProcN μX μY (fun i => X i ω) (fun i => Y i ω) n) e =
      ∫ u, |k (ω, u) - (e : ℝ → ℝ) u| ∂unifP := by
    intro ω
    rw [dist_eq_norm, L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (ppProcN μX μY (fun i => X i ω) (fun i => Y i ω) n) e,
      coeFn_ppProcN μX μY (fun i => X i ω) (fun i => Y i ω) n,
      ae_restrict_mem measurableSet_Ioo] with u h1 h2 hu
    rw [h1, Pi.sub_apply, h2, Real.norm_eq_abs]
    simp only [hk, empQuantileIoo, ite_eq_left hu, ppPlot_of_mem _ _ _ hu]
  simp_rw [hdist]
  exact (StronglyMeasurable.integral_prod_right' (f := fun p : Ω × ℝ => |k p - (e : ℝ → ℝ) p.2|)
    (continuous_abs.measurable.comp (hkm.sub ((Lp.stronglyMeasurable e).measurable.comp
      measurable_snd))).stronglyMeasurable).measurable

end QuantileProcess.PPProcess
