/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.QuantileL1.EmpiricalL1
import QuantileProcess.Core.Weak.Shift

/-!
# The quantile process in `L¹(0, 1)` (Theorem 3.1, first two assertions)

Let `μ` be a law with cdf `F` satisfying Property Q, `q` a density of `Q = F⁻¹`, and `X` an
i.i.d. sample from `μ`.

* `GoodSample F x n`: `n ≥ 1` and `α_F ≤ x_i ≤ β_F` for `i < n`; it holds almost surely
  (`ae_goodSample`). On good samples the empirical cdf lies in the domain `pertDom F` of the
  quantile map (`empCdf_mem_pertDom`).
* `empT hF hPQ x n`: the empirical cdf when the sample is good, and `F` otherwise.
* `quantProcL1 = √n [Q_n - Q] ∈ L¹(0, 1)`, through the quantile map: on good samples its
  class is that of `√n (Q_n - Q)` (`coeFn_quantProcL1`).
* `tendstoInDistribution_quantProcL1`: if `√n (F_n - F) → Z` in distribution in `L¹(ℝ)` and `Z`
  takes values in the classes of `T_F` almost surely, then `√n (Q_n - Q) → φ'(Z)` with
  `φ'(h) = -(h ∘ Q) q`: the delta method with Theorem 2.1.
* `tendstoInMeasure_quantProcL1_sub`: under the same hypotheses,
  `‖√n (Q_n - Q) + q √n (F_n ∘ Q - F ∘ Q)‖_{L¹(0,1)} → 0` in probability.

With `Z = B ∘ F` for a Brownian bridge `B` (`Identification`), the hypotheses hold under
Property Q; see `QuantileTheorem`.
-/

namespace QuantileProcess.QuantileL1

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

variable {F : ℝ → ℝ}

/-- Property Q in terms of `F`. -/
theorem PropertyQ.lintegral_lt_top {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : PropertyQ μ) :
    ∫⁻ x, ENNReal.ofReal √(cdf μ x * (1 - cdf μ x)) < ∞ := by
  rw [← lintegral_sqrt_lsMeasure (isCDF_cdf μ)]
  exact h.2

/-- `n ≥ 1` and every observation lies between the support endpoints. -/
def GoodSample (F : ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ) : Prop :=
  0 < n ∧ ∀ i < n, lowerEnd F ≤ (x i : EReal) ∧ (x i : EReal) ≤ upperEnd F

section

variable (hF : IsCDF F) (hPQ : ∫⁻ x, ENNReal.ofReal √(F x * (1 - F x)) < ∞)

include hF hPQ in
theorem integrable_empCdf_sub (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    Integrable fun s => empCdf x n s - F s := by
  have hi : Integrable fun s => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, indKer F (x i) s :=
    (integrable_finsetSum (Finset.range n) fun i _ =>
      memLp_one_iff_integrable.mp (memLp_indKer hF hPQ (x i))).const_mul _
  refine hi.congr (ae_of_all _ fun s => ?_)
  simp only [indKer, empCdf, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

include hF hPQ in
theorem empCdf_mem_pertDom (x : ℕ → ℝ) {n : ℕ} (h : GoodSample F x n) :
    empCdf x n ∈ pertDom F :=
  ⟨isCDF_empCdf x h.1,
    fun _t ht => empCdf_eq_zero_of_lt fun i hi =>
      EReal.coe_lt_coe_iff.mp (ht.trans_le (h.2 i hi).1),
    fun _t ht => empCdf_eq_one_of_le h.1 fun i hi =>
      EReal.coe_le_coe_iff.mp ((h.2 i hi).2.trans ht),
    integrable_empCdf_sub hF hPQ x h.1⟩

open Classical in
/-- The empirical cdf when the sample is good, and `F` otherwise. -/
noncomputable def empT (x : ℕ → ℝ) (n : ℕ) : pertDom F :=
  if h : GoodSample F x n then ⟨empCdf x n, empCdf_mem_pertDom hF hPQ x h⟩
  else ⟨F, self_mem_pertDom hF⟩

theorem pertEmb_empT_of_good (x : ℕ → ℝ) {n : ℕ} (h : GoodSample F x n) :
    pertEmb F (empT hF hPQ x n) = (√(n : ℝ))⁻¹ • empProcL1 hF hPQ x n := by
  rw [empT, dite_eq_left h, pertEmb]
  apply Lp.ext
  filter_upwards [Integrable.coeFn_toL1 (integrable_empCdf_sub hF hPQ x h.1),
    Lp.coeFn_smul (√(n : ℝ))⁻¹ (empProcL1 hF hPQ x n), coeFn_empProcL1 hF hPQ x h.1]
    with s h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]
  have : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr h.1)
  field_simp

open Classical in
theorem pertEmb_empT (x : ℕ → ℝ) (n : ℕ) :
    pertEmb F (empT hF hPQ x n) =
      if GoodSample F x n then (√(n : ℝ))⁻¹ • empProcL1 hF hPQ x n else 0 := by
  split_ifs with h
  · exact pertEmb_empT_of_good hF hPQ x h
  · rw [empT, dite_eq_right h]
    exact pertEmb_self hF

/-- `√n [Q_n - Q] ∈ L¹(0, 1)` (with `Q_n = Q` on the null set of bad samples). -/
noncomputable def quantProcL1 (x : ℕ → ℝ) (n : ℕ) : L1Unit :=
  √(n : ℝ) • quantMap F (empT hF hPQ x n)

theorem coeFn_quantProcL1 (x : ℕ → ℝ) {n : ℕ} (h : GoodSample F x n) :
    (quantProcL1 hF hPQ x n : ℝ → ℝ) =ᵐ[unifP]
      fun u => √(n : ℝ) * (quantileFn (empCdf x n) u - quantileFn F u) := by
  have e : quantMap F (empT hF hPQ x n) =
      (integrableOn_quantileFn_sub hF ⟨empCdf x n, empCdf_mem_pertDom hF hPQ x h⟩).toL1 _ := by
    rw [empT, dite_eq_left h, quantMap_eq hF]
  filter_upwards [Lp.coeFn_smul (√(n : ℝ)) (quantMap F (empT hF hPQ x n)),
    Integrable.coeFn_toL1 (integrableOn_quantileFn_sub hF
      ⟨empCdf x n, empCdf_mem_pertDom hF hPQ x h⟩)] with u h1 h2
  rw [quantProcL1, h1, Pi.smul_apply, e, h2, smul_eq_mul]

end

/-! ### Almost sure goodness and measurability -/

theorem ae_le_upperEnd {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    ∀ᵐ (y : ℝ) ∂μ, lowerEnd (cdf μ) ≤ (y : EReal) ∧ (y : EReal) ≤ upperEnd (cdf μ) := by
  have hF := isCDF_cdf μ
  have hlo : μ {y : ℝ | (y : EReal) < lowerEnd (cdf μ)} = 0 := by
    refine measure_mono_null (t := ⋃ r : {r : ℚ // ((r : ℝ) : EReal) < lowerEnd (cdf μ)}, Iic (r.1 : ℝ))
      (fun y hy => ?_) (measure_iUnion_null fun r => ?_)
    · obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_rat_btwn.mp hy
      exact mem_iUnion.mpr ⟨⟨r, hr2⟩, (EReal.coe_lt_coe_iff.mp (by exact_mod_cast hr1)).le⟩
    · rw [← ofReal_cdf, hF.eq_zero_of_lt_lowerEnd (by exact_mod_cast r.2), ENNReal.ofReal_zero]
  have hhi : μ {y : ℝ | upperEnd (cdf μ) < (y : EReal)} = 0 := by
    refine measure_mono_null (t := ⋃ r : {r : ℚ // upperEnd (cdf μ) < ((r : ℝ) : EReal)}, Ioi (r.1 : ℝ))
      (fun y hy => ?_) (measure_iUnion_null fun r => ?_)
    · obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_rat_btwn.mp hy
      exact mem_iUnion.mpr ⟨⟨r, hr1⟩, EReal.coe_lt_coe_iff.mp (by exact_mod_cast hr2)⟩
    · rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, ← ofReal_cdf,
        hF.eq_one_of_upperEnd_le (by exact_mod_cast r.2.le), ENNReal.ofReal_one, tsub_self]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hlo, measure_eq_zero_iff_ae_notMem.mp hhi]
    with y h1 h2
  exact ⟨not_lt.mp h1, not_lt.mp h2⟩

theorem ae_goodSample {μ : Measure ℝ} [IsProbabilityMeasure μ] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hX : IIDSample μ P X) :
    ∀ᵐ ω ∂P, ∀ n, 0 < n → GoodSample (cdf μ) (fun i => X i ω) n := by
  have hall : ∀ᵐ ω ∂P, ∀ i, lowerEnd (cdf μ) ≤ (X i ω : EReal) ∧ (X i ω : EReal) ≤ upperEnd (cdf μ) := by
    refine ae_all_iff.mpr fun i => ?_
    have hmap : P.map (X i) = μ := ((hX.identDistrib i).map_eq).trans hX.map_eq
    have h2 : ∀ᵐ (y : ℝ) ∂(P.map (X i)), lowerEnd (cdf μ) ≤ (y : EReal) ∧ (y : EReal) ≤ upperEnd (cdf μ) := by
      rw [hmap]; exact ae_le_upperEnd
    exact ae_of_ae_map (hX.measurable i).aemeasurable h2
  filter_upwards [hall] with ω hω n hn
  exact ⟨hn, fun i _ => hω i⟩

theorem measurableSet_goodSample (F : ℝ → ℝ) {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (n : ℕ) :
    MeasurableSet {ω | GoodSample F (fun i => X i ω) n} := by
  simp only [GoodSample, ofPred_and, ofPred_forall]
  refine (MeasurableSet.const _).inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    (measurableSet_le measurable_const (measurable_coe_real_ereal.comp (hX i))).inter
      (measurableSet_le (measurable_coe_real_ereal.comp (hX i)) measurable_const))

section Random

variable (hF : IsCDF F) (hPQ : ∫⁻ x, ENNReal.ofReal √(F x * (1 - F x)) < ∞)
  {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}

include hF hPQ in
theorem measurable_pertEmb_empT (hX : ∀ i, Measurable (X i)) (n : ℕ) :
    Measurable fun ω => pertEmb F (empT hF hPQ (fun i => X i ω) n) := by
  classical
  simp_rw [pertEmb_empT hF hPQ]
  exact Measurable.ite (measurableSet_goodSample F hX n)
    (by exact (measurable_empProcL1 hF hPQ hX n).const_smul (√(n : ℝ))⁻¹) measurable_const

include hF hPQ in
theorem measurable_quantMap_empT (hX : ∀ i, Measurable (X i)) (n : ℕ) :
    Measurable fun ω => quantMap F (empT hF hPQ (fun i => X i ω) n) :=
  measurable_of_edist_le (measurable_pertEmb_empT hF hPQ hX n) fun _ _ =>
    edist_quantMap_le hF _ _

include hF hPQ in
theorem measurable_quantProcL1 (hX : ∀ i, Measurable (X i)) (n : ℕ) :
    Measurable fun ω => quantProcL1 hF hPQ (fun i => X i ω) n := by
  unfold quantProcL1
  exact (measurable_quantMap_empT hF hPQ hX n).const_smul (√(n : ℝ))

end Random

/-! ### Theorem 3.1 -/

section Theorem31

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (hPQ : PropertyQ μ) {q : ℝ → ℝ}
  (hq : IsQuantileDensity (quantile μ) q) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : IIDSample μ P X) {Ω' : Type*}
  [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (Z : Ω' → L1Real)
  (hν : TendstoInDistribution (fun n ω => empProcL1 (isCDF_cdf μ) hPQ.lintegral_lt_top
    (fun i => X i ω) n) atTop Z (fun _ => P) P')
  (hsupp : ∀ᵐ ω' ∂P', Z ω' ∈ tangentL1 (cdf μ))

include hX hν in
/-- The shifted empirical process in the form used by the delta method. -/
theorem tendstoInDistribution_pertEmb_empT :
    TendstoInDistribution (fun n ω => √((n + 1 : ℕ) : ℝ) •
      (pertEmb (cdf μ) (empT (isCDF_cdf μ) hPQ.lintegral_lt_top (fun i => X i ω) (n + 1)) -
        pertEmb (cdf μ) ⟨cdf μ, self_mem_pertDom (isCDF_cdf μ)⟩)) atTop Z (fun _ => P) P' := by
  refine (QuantileProcess.Core.TendstoInDistribution.shift hν).congr (fun n => ?_) (ae_of_all _ fun _ => rfl)
  filter_upwards [ae_goodSample hX] with ω hω
  have hg := hω (n + 1) n.succ_pos
  rw [pertEmb_self (isCDF_cdf μ), sub_zero, pertEmb_empT_of_good _ _ _ hg,
    smul_inv_smul₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr n.succ_pos)).ne']

include hq hX hν hsupp in
/-- **Theorem 3.1**, first assertion, with the limit of the empirical process given: if
`√n (F_n - F) → Z` in distribution in `L¹(ℝ)` and `Z` lies in the classes of `T_F` almost surely,
then `√n (Q_n - Q) → φ'(Z)` in distribution in `L¹(0, 1)`, where `φ'(h) = -(h ∘ Q) q`. -/
theorem tendstoInDistribution_quantProcL1 :
    TendstoInDistribution (fun n ω => quantProcL1 (isCDF_cdf μ) hPQ.lintegral_lt_top
      (fun i => X i ω) n) atTop (derivMap (isCDF_cdf μ) hPQ.1 hq ∘ Z) (fun _ => P) P' := by
  have hF := isCDF_cdf μ
  have hd := functionalDeltaMethod_tangent (pertEmb (cdf μ)) (quantMap (cdf μ))
    ⟨cdf μ, self_mem_pertDom hF⟩ (derivMap hF hPQ.1 hq) (tangentL1 (cdf μ))
    (hadamardDiffAtTangent_quantMap hF hPQ.1 hq) P
    (fun n ω => empT hF hPQ.lintegral_lt_top (fun i => X i ω) (n + 1))
    (fun n => √((n + 1 : ℕ) : ℝ))
    (fun n => Real.sqrt_pos.mpr (Nat.cast_pos.mpr n.succ_pos))
    ((Real.tendsto_sqrt_atTop).comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    (fun n => measurable_quantMap_empT hF _ hX.measurable (n + 1)) P' Z hsupp
    (tendstoInDistribution_pertEmb_empT hPQ hX P' Z hν)
  refine QuantileProcess.Core.TendstoInDistribution.of_shift
    (measurable_quantProcL1 hF _ hX.measurable 0).aemeasurable ?_
  refine hd.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun _ => rfl)
  simp only [quantProcL1, quantMap_self hF, sub_zero]

include hq hX hν hsupp in
/-- **Theorem 3.1**, second assertion (the `L¹` Bahadur representation), with the limit of the
empirical process given: `√n (Q_n - Q) - φ'(√n (F_n - F)) → 0` in probability in `L¹(0, 1)`,
that is, `‖√n (Q_n - Q) + q √n (F_n ∘ Q - F ∘ Q)‖_{L¹(0,1)} → 0` in probability. -/
theorem tendstoInMeasure_quantProcL1_sub :
    TendstoInMeasure P (fun n ω => quantProcL1 (isCDF_cdf μ) hPQ.lintegral_lt_top (fun i => X i ω) n -
      derivMap (isCDF_cdf μ) hPQ.1 hq
        (empProcL1 (isCDF_cdf μ) hPQ.lintegral_lt_top (fun i => X i ω) n)) atTop (fun _ => 0) := by
  have hF := isCDF_cdf μ
  have hr := tendstoInMeasure_delta_remainder (pertEmb (cdf μ)) (quantMap (cdf μ))
    ⟨cdf μ, self_mem_pertDom hF⟩ (derivMap hF hPQ.1 hq) (tangentL1 (cdf μ))
    (hadamardDiffAtTangent_quantMap hF hPQ.1 hq) P
    (fun n ω => empT hF hPQ.lintegral_lt_top (fun i => X i ω) (n + 1))
    (fun n => √((n + 1 : ℕ) : ℝ))
    (fun n => Real.sqrt_pos.mpr (Nat.cast_pos.mpr n.succ_pos))
    ((Real.tendsto_sqrt_atTop).comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    (fun n => measurable_pertEmb_empT hF _ hX.measurable (n + 1))
    (fun n => measurable_quantMap_empT hF _ hX.measurable (n + 1)) P' Z hsupp
    (tendstoInDistribution_pertEmb_empT hPQ hX P' Z hν)
  refine QuantileProcess.Core.TendstoInMeasure.of_shift (hr.congr_left fun n => ?_)
  filter_upwards [ae_goodSample hX] with ω hω
  have hg := hω (n + 1) n.succ_pos
  simp only [quantProcL1, quantMap_self hF, sub_zero, pertEmb_self hF]
  rw [pertEmb_empT_of_good _ _ _ hg,
    smul_inv_smul₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr n.succ_pos)).ne']

end Theorem31

end QuantileProcess.QuantileL1
