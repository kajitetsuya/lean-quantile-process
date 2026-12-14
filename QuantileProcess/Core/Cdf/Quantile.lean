/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.Core.Cdf.Defs

/-!
# The left quantile and the support endpoints

The Galois connection `Q_G(u) ≤ x ↔ u ≤ G(x)` on `(0, 1)`, monotonicity of the quantile, the
endpoints `α_G`, `β_G` as limits of the quantile, and continuity of the extended quantile. The
law-level cdf is a cdf in the sense of `IsCDF` (`isCDF_cdf`).
-/

namespace QuantileProcess.Core

open Set Filter Topology MeasureTheory ProbabilityTheory

/-- The cdf of a probability law is a cdf. -/
theorem isCDF_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] : IsCDF (cdf μ) :=
  ⟨monotone_cdf μ, fun x => (cdf μ).right_continuous x, tendsto_cdf_atBot μ, tendsto_cdf_atTop μ⟩

/-! ### The left quantile -/

section Quantile

variable {G : ℝ → ℝ} {u x : ℝ}

theorem IsCDF.nonneg (hG : IsCDF G) (x : ℝ) : 0 ≤ G x :=
  le_of_tendsto hG.tendsto_atBot <| by
    filter_upwards [eventually_le_atBot x] with y hy using hG.mono hy

theorem IsCDF.le_one (hG : IsCDF G) (x : ℝ) : G x ≤ 1 :=
  ge_of_tendsto hG.tendsto_atTop <| by
    filter_upwards [eventually_ge_atTop x] with y hy using hG.mono hy

theorem IsCDF.nonempty (hG : IsCDF G) (hu : u < 1) : {x | u ≤ G x}.Nonempty :=
  ((hG.tendsto_atTop.eventually (lt_mem_nhds hu)).exists).imp fun _ h => h.le

theorem IsCDF.bddBelow (hG : IsCDF G) (hu : 0 < u) : BddBelow {x | u ≤ G x} := by
  obtain ⟨M, hM⟩ := eventually_atBot.mp (hG.tendsto_atBot.eventually (gt_mem_nhds hu))
  refine ⟨M, fun x hx => ?_⟩
  by_contra h
  exact absurd hx (not_le.mpr (hM x (not_le.mp h).le))

/-- The Galois connection between `G` and its left quantile on `(0, 1)`. -/
theorem IsCDF.quantile_le_iff (hG : IsCDF G) (hu : u ∈ Ioo 0 1) :
    quantileFn G u ≤ x ↔ u ≤ G x := by
  constructor
  · intro hx
    refine le_trans ?_ (hG.mono hx)
    have hc : ContinuousWithinAt G (Ioi (quantileFn G u)) (quantileFn G u) :=
      (hG.rightCts _).mono Ioi_subset_Ici_self
    refine ge_of_tendsto hc (eventually_nhdsWithin_of_forall fun y hy => ?_)
    obtain ⟨s, hs, hsy⟩ := exists_lt_of_csInf_lt (hG.nonempty hu.2) hy
    exact hs.trans (hG.mono hsy.le)
  · exact fun hx => csInf_le (hG.bddBelow hu.1) hx

theorem IsCDF.le_apply_quantile (hG : IsCDF G) (hu : u ∈ Ioo 0 1) : u ≤ G (quantileFn G u) :=
  (hG.quantile_le_iff hu).mp le_rfl

theorem IsCDF.apply_lt_of_lt_quantile (hG : IsCDF G) (hu : u ∈ Ioo 0 1)
    (hx : x < quantileFn G u) : G x < u :=
  not_le.mp fun h => absurd ((hG.quantile_le_iff hu).mpr h) (not_le.mpr hx)

theorem IsCDF.monotoneOn_quantile (hG : IsCDF G) : MonotoneOn (quantileFn G) (Ioo 0 1) :=
  fun _ hu _ hv huv => (hG.quantile_le_iff hu).mpr (huv.trans (hG.le_apply_quantile hv))

end Quantile

/-! ### Support endpoints and the extended quantile -/

section Endpoints

variable {F : ℝ → ℝ}

theorem IsCDF.lowerEnd_le_quantile (hF : IsCDF F) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    lowerEnd F ≤ (quantileFn F u : EReal) :=
  sInf_le ⟨quantileFn F u, hu.1.trans_le (hF.le_apply_quantile hu), rfl⟩

theorem IsCDF.quantile_le_upperEnd (hF : IsCDF F) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    (quantileFn F u : EReal) ≤ upperEnd F := by
  have hc : Tendsto (fun y : ℝ => (y : EReal)) (𝓝[<] (quantileFn F u)) (𝓝 (quantileFn F u)) :=
    (continuous_coe_real_ereal.tendsto _).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hc (eventually_nhdsWithin_of_forall fun y hy => ?_)
  exact le_sSup ⟨y, (hF.apply_lt_of_lt_quantile hu hy).trans hu.2, rfl⟩

theorem IsCDF.sInf_quantile (hF : IsCDF F) :
    sInf ((fun u => (quantileFn F u : EReal)) '' Ioo 0 1) = lowerEnd F := by
  refine le_antisymm (le_sInf ?_) (le_sInf ?_)
  · rintro _ ⟨x, hx, rfl⟩
    have hu : min (F x) (1 / 2) ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_min hx (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
    refine (sInf_le (mem_image_of_mem (fun u => (quantileFn F u : EReal)) hu)).trans ?_
    exact EReal.coe_le_coe_iff.mpr ((hF.quantile_le_iff hu).mpr (min_le_left _ _))
  · rintro _ ⟨u, hu, rfl⟩
    exact hF.lowerEnd_le_quantile hu

theorem IsCDF.sSup_quantile (hF : IsCDF F) :
    sSup ((fun u => (quantileFn F u : EReal)) '' Ioo 0 1) = upperEnd F := by
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨u, hu, rfl⟩
    exact hF.quantile_le_upperEnd hu
  · rintro _ ⟨x, hx, rfl⟩
    have hx : F x < 1 := hx
    have hu : (F x + 1) / 2 ∈ Ioo (0 : ℝ) 1 :=
      ⟨by linarith [hF.nonneg x], by linarith⟩
    refine le_trans ?_ (le_sSup (mem_image_of_mem (fun u => (quantileFn F u : EReal)) hu))
    refine EReal.coe_le_coe_iff.mpr (le_of_lt ?_)
    by_contra h
    have := (hF.quantile_le_iff hu).mp (not_lt.mp h)
    linarith

theorem IsCDF.tendsto_quantile_zero (hF : IsCDF F) :
    Tendsto (fun u => (quantileFn F u : EReal)) (𝓝[>] 0) (𝓝 (lowerEnd F)) := by
  rw [← hF.sInf_quantile]
  refine MonotoneOn.tendsto_nhdsWithin_Ioo_right ⟨1 / 2, by norm_num, by norm_num⟩ ?_
    (OrderBot.bddBelow _)
  exact fun u hu v hv huv => EReal.coe_le_coe_iff.mpr (hF.monotoneOn_quantile hu hv huv)

theorem IsCDF.tendsto_quantile_one (hF : IsCDF F) :
    Tendsto (fun u => (quantileFn F u : EReal)) (𝓝[<] 1) (𝓝 (upperEnd F)) := by
  rw [← hF.sSup_quantile]
  refine MonotoneOn.tendsto_nhdsWithin_Ioo_left ⟨1 / 2, by norm_num, by norm_num⟩ ?_
    (OrderTop.bddAbove _)
  exact fun u hu v hv huv => EReal.coe_le_coe_iff.mpr (hF.monotoneOn_quantile hu hv huv)

theorem extQuantile_of_mem {u : ℝ} (hu : u ∈ Ioo 0 1) :
    extQuantile F u = (quantileFn F u : EReal) := by
  simp [extQuantile, extQuantileWith, not_le.mpr hu.1, not_le.mpr hu.2]

@[simp] theorem extQuantile_zero : extQuantile F 0 = lowerEnd F := by
  simp [extQuantile, extQuantileWith]

@[simp] theorem extQuantile_one : extQuantile F 1 = upperEnd F := by
  simp [extQuantile, extQuantileWith]

/-- With the endpoint convention, a quantile continuous on `(0, 1)` is continuous on `[0, 1]`
as an `EReal`-valued function. -/
theorem IsCDF.continuousOn_extQuantile (hF : IsCDF F)
    (hQ : ContinuousOn (quantileFn F) (Ioo 0 1)) : ContinuousOn (extQuantile F) (Icc 0 1) := by
  have heq : ∀ᶠ v in 𝓝[Ioo 0 1] (0 : ℝ), extQuantile F v = (quantileFn F v : EReal) :=
    eventually_nhdsWithin_of_forall fun v hv => extQuantile_of_mem hv
  intro u hu
  rcases eq_or_lt_of_le hu.1 with h0 | h0
  · subst h0
    rw [continuousWithinAt_Icc_iff_Ici zero_lt_one, ← continuousWithinAt_Ioi_iff_Ici,
      ContinuousWithinAt, extQuantile_zero]
    refine hF.tendsto_quantile_zero.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with v hv
    exact (extQuantile_of_mem hv).symm
  rcases eq_or_lt_of_le hu.2 with h1 | h1
  · subst h1
    rw [continuousWithinAt_Icc_iff_Iic zero_lt_one, ← continuousWithinAt_Iio_iff_Iic,
      ContinuousWithinAt, extQuantile_one]
    refine hF.tendsto_quantile_one.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with v hv
    exact (extQuantile_of_mem hv).symm
  have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨h0, h1⟩
  have hca : ContinuousAt (fun v => (quantileFn F v : EReal)) u :=
    continuous_coe_real_ereal.continuousAt.comp (hQ.continuousAt (Ioo_mem_nhds h0 h1))
  refine (hca.congr ?_).continuousWithinAt
  filter_upwards [Ioo_mem_nhds h0 h1] with v hv
  exact (extQuantile_of_mem hv).symm

/-- A cdf vanishes strictly below its lower endpoint. -/
theorem IsCDF.eq_zero_of_lt_lowerEnd (hF : IsCDF F) {x : ℝ}
    (hx : (x : EReal) < lowerEnd F) :
    F x = 0 := by
  refine le_antisymm (not_lt.mp fun h => ?_) (hF.nonneg x)
  exact absurd (sInf_le ⟨x, h, rfl⟩ : lowerEnd F ≤ x) (not_le.mpr hx)

/-- A cdf equals `1` from its upper endpoint on. -/
theorem IsCDF.eq_one_of_upperEnd_le (hF : IsCDF F) {x : ℝ}
    (hx : upperEnd F ≤ (x : EReal)) :
    F x = 1 := by
  have hev : ∀ᶠ y in 𝓝[>] x, F y = 1 := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    refine le_antisymm (hF.le_one y) (not_lt.mp fun h => ?_)
    have : (y : EReal) ≤ upperEnd F := le_sSup ⟨y, h, rfl⟩
    exact absurd (this.trans hx) (not_le.mpr (EReal.coe_lt_coe_iff.mpr hy))
  have hlim : Tendsto F (𝓝[>] x) (𝓝 (F x)) :=
    ((hF.rightCts x).mono Ioi_subset_Ici_self).tendsto
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun y hy => hy.symm))

end Endpoints

end QuantileProcess.Core
