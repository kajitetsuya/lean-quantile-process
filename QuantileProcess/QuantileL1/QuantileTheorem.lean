/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.QuantileL1.Identification
import QuantileProcess.QuantileL1.QuantileCLT

/-!
# Lemma 3.2 (first part) and Theorem 3.1 (first two assertions)

Let `μ` satisfy Property Q, with cdf `F`, quantile function `Q` and quantile density `q`; let `X`
be an i.i.d. sample from `μ` and `B` a Brownian bridge (on any probability space).

* `tendstoInDistribution_empProcL1_bridge` (**Lemma 3.2**, first part):
  `√n (F_n - F) → B ∘ F` in distribution in `L¹(ℝ)`.
* `tendstoInDistribution_quantProcL1_bridge` (**Theorem 3.1**, first assertion):
  `√n (Q_n - Q) → -q B` in distribution in `L¹(0, 1)`; the limit is `φ'(B ∘ F)`, whose class is
  that of `-q B` (`coeFn_derivMap_bridgeL1`).
* `tendstoInMeasure_quantProcL1_sub_bridge` (**Theorem 3.1**, second assertion):
  `‖√n (Q_n - Q) + q √n (F_n ∘ Q - F ∘ Q)‖_{L¹(0,1)} → 0` in probability.
-/

namespace QuantileProcess.QuantileL1

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

variable {F q : ℝ → ℝ}

/-- `g(F(Q(u))) q(u) = g(u) q(u)` for almost every `u ∈ (0, 1)` (Lemma A.3). -/
theorem comp_cdf_quantile_mul_ae_eq (hF : IsCDF F) (hq : IsQuantileDensity (quantileFn F) q)
    {g : ℝ → ℝ} (hg : Measurable g) :
    ∀ᵐ u ∂unifP, g (F (quantileFn F u)) * q u = g u * q u := by
  have hQm := hF.measurable_quantileFn
  have hdm : Measurable fun u => ‖g (F (quantileFn F u)) - g u‖ₑ :=
    ((hg.comp (hF.measurable.comp hQm)).sub hg).enorm
  have hz0 : ∫⁻ u in Ioo 0 1, ENNReal.ofReal (q u) * ‖g (F (quantileFn F u)) - g u‖ₑ = 0 := by
    rw [← hq.lintegral_lsMeasure_of_aemeasurable hF hdm]
    refine (lintegral_congr_ae (hF.ae_apply_quantileFn_eq.mono fun v hv => ?_)).trans
      lintegral_zero
    simp only [hv, sub_self, enorm_zero]
  have hz1 := (lintegral_eq_zero_iff' (hq.aestronglyMeasurable.aemeasurable.ennreal_ofReal.mul
    hdm.aemeasurable)).mp hz0
  filter_upwards [hz1, (ae_restrict_iff' measurableSet_Ioo).mpr (hq.ae_nonneg hF)] with u h1 h2
  simp only [Pi.mul_apply, Pi.zero_apply] at h1
  rcases mul_eq_zero.mp h1 with h | h
  · have : q u = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp h) h2
    simp [this]
  · rw [sub_eq_zero.mp (enorm_eq_zero.mp h)]

section Theorem

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (hPQ : PropertyQ μ)
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
  (hX : IIDSample μ P X) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
  [IsProbabilityMeasure P'] {B : ℝ → Ω' → ℝ} (hB : IsBrownianBridge B P')

include hX hB in
/-- **Lemma 3.2**, first part, under (1) alone: if `∫ √(F(1-F)) < ∞` then `√n (F_n - F) → B ∘ F`
in distribution in `L¹(ℝ)`. -/
theorem tendstoInDistribution_empProcL1_bridge_of_lintegral
    (hPQ' : ∫⁻ x, ENNReal.ofReal √(cdf μ x * (1 - cdf μ x)) < ∞) :
    TendstoInDistribution (fun n ω => empProcL1 (isCDF_cdf μ) hPQ'
      (fun i => X i ω) n) atTop (bridgeL1 B (cdf μ)) (fun _ => P) P' := by
  obtain ⟨ν, hνG, -, hν⟩ := exists_tendstoInDistribution_empProcL1 hPQ' hX
  have heq := map_bridgeL1_eq hX hPQ' ν hν hB
  refine ⟨hν.forall_aemeasurable, aemeasurable_bridgeL1 hB (isCDF_cdf μ) hPQ', ?_⟩
  have h := hν.tendsto
  have e : (⟨ν.map id, inferInstance⟩ :
      ProbabilityMeasure L1Real) = ⟨P'.map (bridgeL1 B (cdf μ)), inferInstance⟩ :=
    Subtype.ext (by simp only [Measure.map_id, heq])
  rw [← e]
  exact h

include hX hB in
/-- **Lemma 3.2**, first part: under Property Q, `√n (F_n - F) → B ∘ F` in distribution in
`L¹(ℝ)`. -/
theorem tendstoInDistribution_empProcL1_bridge :
    TendstoInDistribution (fun n ω => empProcL1 (isCDF_cdf μ) hPQ.lintegral_lt_top
      (fun i => X i ω) n) atTop (bridgeL1 B (cdf μ)) (fun _ => P) P' :=
  tendstoInDistribution_empProcL1_bridge_of_lintegral hX hB hPQ.lintegral_lt_top

include hB in
/-- `B ∘ F` lies in the classes of `T_F` almost surely. -/
theorem ae_bridgeL1_mem_tangentL1 (hPQ' : ∫⁻ x, ENNReal.ofReal √(cdf μ x * (1 - cdf μ x)) < ∞) :
    ∀ᵐ ω' ∂P', bridgeL1 B (cdf μ) ω' ∈ tangentL1 (cdf μ) := by
  filter_upwards [ae_integrable_bridge hB (isCDF_cdf μ) hPQ'] with ω hω
  refine ⟨fun x => B (cdf μ x) ω, ⟨hω, fun t => B t ω, hB.continuousOn ω, hB.zero ω, hB.one ω,
    rfl⟩, ?_⟩
  rw [bridgeL1, dite_eq_left hω]

variable {q : ℝ → ℝ} (hq : IsQuantileDensity (quantile μ) q)

include hq hX hB in
/-- **Theorem 3.1**, first assertion: `√n (Q_n - Q) → φ'(B ∘ F) = -q B` in distribution in
`L¹(0, 1)`. -/
theorem tendstoInDistribution_quantProcL1_bridge :
    TendstoInDistribution (fun n ω => quantProcL1 (isCDF_cdf μ) hPQ.lintegral_lt_top
      (fun i => X i ω) n) atTop (derivMap (isCDF_cdf μ) hPQ.1 hq ∘ bridgeL1 B (cdf μ))
      (fun _ => P) P' :=
  tendstoInDistribution_quantProcL1 hPQ hq hX P' _
    (tendstoInDistribution_empProcL1_bridge hPQ hX hB)
    (ae_bridgeL1_mem_tangentL1 hB hPQ.lintegral_lt_top)

include hq hX hB in
/-- **Theorem 3.1**, second assertion: `‖√n (Q_n - Q) + q √n (F_n ∘ Q - F ∘ Q)‖_{L¹(0,1)} → 0` in
probability. -/
theorem tendstoInMeasure_quantProcL1_sub_bridge :
    TendstoInMeasure P (fun n ω => quantProcL1 (isCDF_cdf μ) hPQ.lintegral_lt_top (fun i => X i ω) n -
      derivMap (isCDF_cdf μ) hPQ.1 hq
        (empProcL1 (isCDF_cdf μ) hPQ.lintegral_lt_top (fun i => X i ω) n)) atTop (fun _ => 0) :=
  tendstoInMeasure_quantProcL1_sub hPQ hq hX P' _
    (tendstoInDistribution_empProcL1_bridge hPQ hX hB)
    (ae_bridgeL1_mem_tangentL1 hB hPQ.lintegral_lt_top)

include hq hB in
/-- The limit `φ'(B ∘ F)` is the class of `-q B` in `L¹(0, 1)`. -/
theorem coeFn_derivMap_bridgeL1 :
    ∀ᵐ ω' ∂P', (derivMap (isCDF_cdf μ) hPQ.1 hq (bridgeL1 B (cdf μ) ω') : ℝ → ℝ) =ᵐ[unifP]
      fun u => -(B u ω' * q u) := by
  have hF := isCDF_cdf μ
  filter_upwards [ae_integrable_bridge hB hF hPQ.lintegral_lt_top] with ω hω
  set g : ℝ → ℝ := fun t => B (projIcc 0 1 zero_le_one t) ω with hgdef
  have hgc : Continuous g := (hB.continuousOn ω).comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun t => Subtype.mem _
  have hgF : ∀ x, g (cdf μ x) = B (cdf μ x) ω := fun x => by
    simp [hgdef, projIcc_of_mem zero_le_one ⟨hF.nonneg x, hF.le_one x⟩]
  have hZ : (bridgeL1 B (cdf μ) ω : ℝ → ℝ) =ᵐ[volume] fun x => g (cdf μ x) := by
    rw [bridgeL1, dite_eq_left hω]
    filter_upwards [Integrable.coeFn_toL1 hω] with x hx
    rw [hx, hgF]
  filter_upwards [Integrable.coeFn_toL1 (integrable_derivFun hF hPQ.1 hq (bridgeL1 B (cdf μ) ω)),
    comp_mul_ae_eq hF hPQ.1 hq (Lp.stronglyMeasurable _).measurable
      (hgc.measurable.comp hF.measurable) hZ,
    comp_cdf_quantile_mul_ae_eq hF hq hgc.measurable, ae_restrict_mem measurableSet_Ioo]
    with u h1 h2 h3 h4
  refine h1.trans ?_
  rw [h2]
  simp only [Function.comp_apply]
  rw [h3]
  simp [hgdef, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self h4)]

end Theorem

end QuantileProcess.QuantileL1
