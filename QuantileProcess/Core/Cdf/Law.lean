/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.Core.Cdf.Quantile
import QuantileProcess.Core.Spaces.Defs
import Mathlib.Topology.Order.ProjIcc

/-!
# The quantile transform

Under Lebesgue measure on `(0, 1)` the left quantile of a cdf `G` has cdf `G`. For a law `μ`
this gives `unifP.map (quantileMk (cdf μ)) = μ`, hence `∫_0^1 Q = ∫ x dμ` and the
integrability of `Q` for integrable `μ`.

`quantileMk G` is a measurable version of the quantile, equal to it `unifP`-a.e. when `G` is a
cdf. It is a total definition (junk `0` when the quantile is not a.e.-measurable).
-/

namespace QuantileProcess.Core

open Set Filter Topology MeasureTheory ProbabilityTheory

variable {G : ℝ → ℝ}

theorem IsCDF.aemeasurable_quantileFn (hG : IsCDF G) : AEMeasurable (quantileFn G) unifP :=
  aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hG.monotoneOn_quantile

/-- Off `(0, 1)` and away from `1`, the left quantile takes the junk value `0`. -/
theorem IsCDF.quantileFn_eq_zero_of_notMem (hG : IsCDF G) {u : ℝ} (hu : u ∉ Ioo (0 : ℝ) 1)
    (h1 : u ≠ 1) : quantileFn G u = 0 := by
  rcases le_or_gt u 0 with h0 | h0
  · have : {x | u ≤ G x} = univ := eq_univ_of_forall fun x => h0.trans (hG.nonneg x)
    rw [quantileFn, this]
    exact Real.sInf_of_not_bddBelow not_bddBelow_univ
  · have hu1 : 1 < u := lt_of_le_of_ne (not_lt.mp fun h => hu ⟨h0, h⟩) (Ne.symm h1)
    have : {x | u ≤ G x} = ∅ := eq_empty_of_forall_notMem fun x hx =>
      absurd (hG.le_one x) (not_le.mpr (hu1.trans_le hx))
    rw [quantileFn, this, Real.sInf_empty]

/-- The left quantile of a cdf is Borel measurable on `ℝ`. -/
theorem IsCDF.measurable_quantileFn (hG : IsCDF G) : Measurable (quantileFn G) := by
  refine measurable_of_Iic fun t => ?_
  set P := quantileFn G ⁻¹' Iic t
  have hA : P ∩ Ioo 0 1 = Ioc 0 (G t) ∩ Ioo 0 1 := by
    ext u
    simp only [P, mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc]
    constructor
    · rintro ⟨h, hu⟩
      exact ⟨⟨hu.1, (hG.quantile_le_iff hu).mp h⟩, hu⟩
    · rintro ⟨⟨-, h⟩, hu⟩
      exact ⟨(hG.quantile_le_iff hu).mpr h, hu⟩
  have hB : MeasurableSet (P ∩ ((Ioo 0 1)ᶜ \ {1})) := by
    by_cases ht : 0 ≤ t
    · have : P ∩ ((Ioo 0 1)ᶜ \ {1}) = (Ioo 0 1)ᶜ \ {1} := by
        refine inter_eq_right.mpr fun u hu => ?_
        simp only [P, mem_preimage, mem_Iic, hG.quantileFn_eq_zero_of_notMem hu.1 hu.2]
        exact ht
      rw [this]
      exact measurableSet_Ioo.compl.diff (measurableSet_singleton 1)
    · have : P ∩ ((Ioo 0 1)ᶜ \ {1}) = ∅ := by
        refine eq_empty_of_forall_notMem fun u hu => ?_
        have h := hu.1
        simp only [P, mem_preimage, mem_Iic, hG.quantileFn_eq_zero_of_notMem hu.2.1 hu.2.2] at h
        exact ht h
      rw [this]
      exact MeasurableSet.empty
  have hC : MeasurableSet (P ∩ {1}) :=
    (subsingleton_singleton.anti inter_subset_right).measurableSet
  have hsplit : P = (P ∩ Ioo 0 1) ∪ (P ∩ ((Ioo 0 1)ᶜ \ {1})) ∪ (P ∩ {1}) := by
    ext u
    constructor
    · intro hu
      by_cases h1 : u ∈ Ioo (0 : ℝ) 1
      · exact Or.inl (Or.inl ⟨hu, h1⟩)
      · by_cases h2 : u = 1
        · exact Or.inr ⟨hu, h2⟩
        · exact Or.inl (Or.inr ⟨hu, h1, h2⟩)
    · rintro ((⟨hu, -⟩ | ⟨hu, -⟩) | ⟨hu, -⟩) <;> exact hu
  rw [hsplit, hA]
  exact ((measurableSet_Ioc.inter measurableSet_Ioo).union hB).union hC

open Classical in
/-- A measurable version of the quantile, equal to it almost everywhere on `(0, 1)` when `G` is a
cdf. -/
noncomputable def quantileMk (G : ℝ → ℝ) : ℝ → ℝ :=
  if h : AEMeasurable (quantileFn G) unifP then h.mk _ else 0

theorem measurable_quantileMk (G : ℝ → ℝ) : Measurable (quantileMk G) := by
  unfold quantileMk
  split_ifs with h
  · exact h.measurable_mk
  · exact measurable_const

theorem IsCDF.quantileFn_ae_eq_quantileMk (hG : IsCDF G) : quantileFn G =ᵐ[unifP] quantileMk G := by
  have h := hG.aemeasurable_quantileFn
  unfold quantileMk
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.ae_eq_mk

/-- The quantile has cdf `G` under Lebesgue measure on `(0, 1)`. -/
theorem IsCDF.unifP_real_quantileFn_le (hG : IsCDF G) (t : ℝ) :
    unifP.real {u | quantileFn G u ≤ t} = G t := by
  rw [measureReal_restrict_apply' measurableSet_Ioo]
  have hset : {u | quantileFn G u ≤ t} ∩ Ioo 0 1 = {u | u ≤ G t} ∩ Ioo 0 1 := by
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨h, hu⟩
      exact ⟨(hG.quantile_le_iff hu).mp h, hu⟩
    · rintro ⟨h, hu⟩
      exact ⟨(hG.quantile_le_iff hu).mpr h, hu⟩
  rw [hset]
  have h0 := hG.nonneg t
  have h1 := hG.le_one t
  refine le_antisymm ?_ ?_
  · calc volume.real ({u | u ≤ G t} ∩ Ioo 0 1) ≤ volume.real (Ioc 0 (G t)) :=
          measureReal_mono (fun u hu => ⟨hu.2.1, hu.1⟩) measure_Ioc_lt_top.ne
      _ = G t := by rw [Real.volume_real_Ioc, sub_zero, max_eq_left h0]
  · calc G t = volume.real (Ioo 0 (G t)) := by rw [Real.volume_real_Ioo, sub_zero, max_eq_left h0]
      _ ≤ volume.real ({u | u ≤ G t} ∩ Ioo 0 1) :=
          measureReal_mono (fun u hu => ⟨hu.2.le, hu.1, hu.2.trans_le h1⟩)
            (measure_ne_top_of_subset inter_subset_right measure_Ioo_lt_top.ne)

theorem IsCDF.unifP_real_quantileMk_le (hG : IsCDF G) (t : ℝ) :
    unifP.real {u | quantileMk G u ≤ t} = G t := by
  rw [← hG.unifP_real_quantileFn_le t, measureReal_def, measureReal_def]
  congr 1
  refine measure_congr (hG.quantileFn_ae_eq_quantileMk.mono fun u hu => ?_)
  change (quantileMk G u ≤ t) = (quantileFn G u ≤ t)
  rw [hu]

/-- Under `unifP`, `quantileMk G` has cdf `G`: its law is the measure with cdf `G`. -/
theorem IsCDF.map_quantileMk_Iic (hG : IsCDF G) (t : ℝ) :
    (unifP.map (quantileMk G)).real (Iic t) = G t := by
  rw [map_measureReal_apply (measurable_quantileMk G) measurableSet_Iic]
  exact hG.unifP_real_quantileMk_le t

theorem IsIntegrableCDF.integrable_quantileMk (hG : IsIntegrableCDF G) :
    Integrable (quantileMk G) unifP :=
  (show Integrable (quantileFn G) unifP from hG.2).congr hG.1.quantileFn_ae_eq_quantileMk

/-- `intQuantileFn G 1 = ∫_0^1 Q_G`, the mean. -/
theorem IsIntegrableCDF.intQuantileFn_one (hG : IsIntegrableCDF G) :
    intQuantileFn G 1 = ∫ u, quantileMk G u ∂unifP := by
  rw [intQuantileFn, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae hG.1.quantileFn_ae_eq_quantileMk

/-! ### Laws -/

section Law

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- **Quantile transform.** Under Lebesgue measure on `(0, 1)`, the quantile of `μ` has law
`μ`. -/
theorem map_quantileMk_cdf : unifP.map (quantileMk (cdf μ)) = μ := by
  have hG := isCDF_cdf μ
  refine Measure.ext_of_Iic _ _ fun t => ?_
  have h1 := hG.map_quantileMk_Iic t
  rw [cdf_eq_real, measureReal_def, measureReal_def] at h1
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h1

variable {μ}

/-- The cdf of an integrable law is an integrable cdf. -/
theorem isIntegrableCDF_cdf (hint : Integrable id μ) : IsIntegrableCDF (cdf μ) := by
  have hG := isCDF_cdf μ
  refine ⟨hG, ?_⟩
  have hq : Integrable (quantileMk (cdf μ)) unifP := by
    have : Integrable id (unifP.map (quantileMk (cdf μ))) := by
      rw [map_quantileMk_cdf]
      exact hint
    exact (integrable_map_measure aestronglyMeasurable_id
      (measurable_quantileMk _).aemeasurable).mp this
  exact (show Integrable (quantileFn (cdf μ)) unifP from
    hq.congr hG.quantileFn_ae_eq_quantileMk.symm)

/-- `GL(1) = ∫_0^1 Q = ∫ x dμ`. -/
theorem genLorenz_one (hint : Integrable id μ) : genLorenz μ 1 = ∫ x, x ∂μ := by
  have hD := isIntegrableCDF_cdf hint
  rw [genLorenz, hD.intQuantileFn_one]
  have h1 : ∫ u, quantileMk (cdf μ) u ∂unifP = ∫ x, x ∂(unifP.map (quantileMk (cdf μ))) :=
    (integral_map (measurable_quantileMk _).aemeasurable aestronglyMeasurable_id).symm
  rw [h1, map_quantileMk_cdf]

end Law

/-- `∫ 1{y ≤ x} dμ(y) = F(x)`. -/
theorem integral_ite_le_eq_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    ∫ y, (if y ≤ x then (1 : ℝ) else 0) ∂μ = cdf μ x := by
  have : (fun y : ℝ => if y ≤ x then (1 : ℝ) else 0) = (Iic x).indicator 1 := by
    funext y
    simp [Set.indicator_apply]
  rw [this, integral_indicator_one measurableSet_Iic, cdf_eq_real]

/-- `F(x)` read in `[0, 1]`. -/
noncomputable def cdfUnit (F : ℝ → ℝ) (x : ℝ) : unitInterval :=
  projIcc 0 1 zero_le_one (F x)

theorem coe_cdfUnit_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    (cdfUnit (cdf μ) x : ℝ) = cdf μ x := by
  rw [cdfUnit, projIcc_of_mem _ ⟨cdf_nonneg μ x, cdf_le_one μ x⟩]

theorem measurable_cdfUnit_cdf (μ : Measure ℝ) : Measurable (cdfUnit (cdf μ)) :=
  continuous_projIcc.measurable.comp (monotone_cdf μ).measurable

end QuantileProcess.Core
