/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.QuantileL1.GeneralizedInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Densities of locally absolutely continuous quantile functions

* `IsQuantileDensity.ae_nonneg`: a density of a quantile function is nonnegative a.e. on
  `(0, 1)` (Lebesgue differentiation and monotonicity of `Q`).
* `IsQuantileDensity.lsMeasure_eq`: `dQ = q du` on `(0, 1)`, i.e.
  `lsMeasure F = (Lebesgue on (0, 1)).withDensity q`.
-/

namespace QuantileProcess.QuantileL1

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

variable {F Q q : ℝ → ℝ}

/-! ### Local absolute continuity and densities -/

theorem LocallyAbsCont.isQuantileDensity (h : LocallyAbsCont Q) : IsQuantileDensity Q (deriv Q) :=
  fun a b ha hab hb =>
    ⟨(h a b ha hab hb).intervalIntegrable_deriv, ((h a b ha hab hb).integral_deriv_eq_sub).symm⟩

theorem IsQuantileDensity.locallyAbsCont (h : IsQuantileDensity Q q) : LocallyAbsCont Q := by
  intro a b ha hab hb
  have hi := (h a b ha hab hb).1
  have hac := hi.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => Q a) a b :=
    ((LipschitzWith.const (Q a)).lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval
  refine (hconst.add hac).congr fun x hx => ?_
  rw [uIcc_of_le hab] at hx
  have := (h a x ha hx.1 (hx.2.trans_lt hb)).2
  simp only [Pi.add_apply]
  linarith

/-! ### Nonnegativity -/

/-- A density of a quantile function is nonnegative almost everywhere on `(0, 1)`. -/
theorem IsQuantileDensity.ae_nonneg (hF : IsCDF F) (h : IsQuantileDensity (quantileFn F) q) :
    ∀ᵐ u, u ∈ Ioo (0 : ℝ) 1 → 0 ≤ q u := by
  have hk : ∀ k : ℕ, ∀ᵐ u, u ∈ Ioo ((k + 3 : ℝ)⁻¹) (1 - (k + 3 : ℝ)⁻¹) → 0 ≤ q u := by
    intro k
    set c : ℝ := (k + 3 : ℝ)⁻¹
    have hc0 : 0 < c := by positivity
    have hc : c < 1 / 2 := by
      rw [inv_lt_comm₀ (by positivity) (by norm_num)]
      norm_num
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hcd : c ≤ 1 - c := by linarith
    have hi := (h c (1 - c) hc0 hcd (by linarith)).1
    filter_upwards [hi.ae_hasDerivAt_integral] with u hu hmem
    have hmem' : u ∈ uIcc c (1 - c) := by
      rw [uIcc_of_le hcd]
      exact Ioo_subset_Icc_self hmem
    have hd := hu hmem' c left_mem_uIcc
    have hslope := hasDerivAt_iff_tendsto_slope.mp hd
    refine ge_of_tendsto (hslope.mono_left (nhdsWithin_mono u (show Ioi u ⊆ {u}ᶜ from fun y hy => ne_of_gt hy))) ?_
    filter_upwards [Ioo_mem_nhdsGT hmem.2] with y hy
    have hyu : u < y := hy.1
    have hval : ∀ z, c ≤ z → z ≤ 1 - c →
        ∫ t in c..z, q t = quantileFn F z - quantileFn F c := fun z hz1 hz2 =>
      ((h c z hc0 hz1 (by linarith)).2).symm
    rw [slope_def_field, hval y (hmem.1.le.trans hyu.le) hy.2.le,
      hval u hmem.1.le hmem.2.le]
    refine div_nonneg ?_ (by linarith)
    have hq := hF.monotoneOn_quantile (a := u) (b := y)
      ⟨hc0.trans hmem.1, by linarith [hmem.2]⟩ ⟨hc0.trans (hmem.1.trans hyu), by linarith [hy.2]⟩
      hyu.le
    linarith
  rw [← ae_all_iff] at hk
  filter_upwards [hk] with u hu hmem
  obtain ⟨k, hk1⟩ := exists_nat_gt (max u⁻¹ (1 - u)⁻¹)
  have h1 : u⁻¹ < k + 3 := by linarith [le_max_left u⁻¹ (1 - u)⁻¹]
  have h2 : (1 - u)⁻¹ < k + 3 := by linarith [le_max_right u⁻¹ (1 - u)⁻¹]
  have hu0 := hmem.1
  have hu1 : 0 < 1 - u := by linarith [hmem.2]
  refine hu k ⟨?_, ?_⟩
  · rw [inv_lt_comm₀ (by positivity) hu0]
    exact h1
  · have : (k + 3 : ℝ)⁻¹ < 1 - u := by
      rw [inv_lt_comm₀ (by positivity) hu1]
      exact h2
    linarith

/-! ### `dQ = q du` -/

/-- The measure `q du` on `(0, 1)`. -/
noncomputable def densityMeasure (q : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioo 0 1)).withDensity fun u => ENNReal.ofReal (q u)

theorem IsQuantileDensity.densityMeasure_Ico (hF : IsCDF F) (h : IsQuantileDensity (quantileFn F) q)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    densityMeasure q (Ico a b) = ENNReal.ofReal (quantileFn F b - quantileFn F a) := by
  have hsub : Ico a b ⊆ Ioo 0 1 := fun u hu => ⟨ha.trans_le hu.1, hu.2.trans hb⟩
  rw [densityMeasure, withDensity_apply _ measurableSet_Ico,
    Measure.restrict_restrict measurableSet_Ico, inter_eq_left.mpr hsub]
  obtain ⟨hi, he⟩ := h a b ha hab hb
  have hint : IntegrableOn q (Ico a b) := by
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hi).mono_set
      Ico_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ico a b)] q :=
    (ae_restrict_iff' measurableSet_Ico).mpr
      ((h.ae_nonneg hF).mono fun u hu hmem => hu (hsub hmem))
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, he, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ico_eq_integral_Ioo]

theorem densityMeasure_compl_Ioo (q : ℝ → ℝ) : densityMeasure q (Ioo 0 1)ᶜ = 0 := by
  rw [densityMeasure, withDensity_apply _ measurableSet_Ioo.compl,
    Measure.restrict_restrict measurableSet_Ioo.compl, compl_inter_self, Measure.restrict_empty,
    lintegral_zero_measure]

/-- **`dQ = q du`**: the Lebesgue–Stieltjes measure of `Q` has density `q` on `(0, 1)`. -/
theorem IsQuantileDensity.lsMeasure_eq (hF : IsCDF F) (h : IsQuantileDensity (quantileFn F) q) :
    lsMeasure F = densityMeasure q := by
  set c : ℕ → ℝ := fun k => (k + 3 : ℝ)⁻¹ with hcdef
  have hc0 : ∀ k, 0 < c k := fun k => by positivity
  have hc2 : ∀ k, c k < 1 / 2 := fun k => by
    simp only [hcdef]
    rw [inv_lt_comm₀ (by positivity) (by norm_num)]
    norm_num
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  set I : ℕ → Set ℝ := fun k => Ico (c k) (1 - c k) with hIdef
  have hI : ∀ k, (lsMeasure F).restrict (I k) = (densityMeasure q).restrict (I k) := by
    intro k
    have hk0 := hc0 k
    have hk2 := hc2 k
    have hfin : lsMeasure F (I k) ≠ ∞ := by
      rw [hF.lsMeasure_Ico hk0 (by linarith) (by linarith)]
      exact ENNReal.ofReal_ne_top
    have : IsFiniteMeasure ((lsMeasure F).restrict (I k)) := isFiniteMeasure_restrict.mpr hfin
    refine Measure.ext_of_Ico_finite _ _ ?_ fun a b hab => ?_
    · rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ,
        hF.lsMeasure_Ico hk0 (by linarith) (by linarith),
        h.densityMeasure_Ico hF hk0 (by linarith) (by linarith)]
    · rw [Measure.restrict_apply measurableSet_Ico, Measure.restrict_apply measurableSet_Ico,
        hIdef, Ico_inter_Ico]
      by_cases hle : a ⊔ c k ≤ b ⊓ (1 - c k)
      · have h0 : 0 < a ⊔ c k := lt_of_lt_of_le hk0 le_sup_right
        have h1 : b ⊓ (1 - c k) < 1 := lt_of_le_of_lt inf_le_right (by linarith)
        rw [hF.lsMeasure_Ico h0 hle h1, h.densityMeasure_Ico hF h0 hle h1]
      · rw [Ico_eq_empty fun h' => hle h'.le, measure_empty, measure_empty]
  have hmono : Monotone I := by
    intro j k hjk u hu
    have : c k ≤ c j := by
      simp only [hcdef]
      exact inv_anti₀ (by positivity) (by exact_mod_cast (by omega : j + 3 ≤ k + 3))
    exact ⟨this.trans hu.1, hu.2.trans_le (by linarith)⟩
  have hunion : (⋃ k, I k) = Ioo 0 1 := by
    ext u
    simp only [mem_iUnion, hIdef, mem_Ico, mem_Ioo]
    constructor
    · rintro ⟨k, h1, h2⟩
      exact ⟨(hc0 k).trans_le h1, h2.trans_le (by linarith [hc0 k])⟩
    · rintro ⟨hu0, hu1⟩
      obtain ⟨k, hk1⟩ := exists_nat_gt (max u⁻¹ (1 - u)⁻¹)
      have h1 : u⁻¹ < k + 3 := by linarith [le_max_left u⁻¹ (1 - u)⁻¹]
      have h2 : (1 - u)⁻¹ < k + 3 := by linarith [le_max_right u⁻¹ (1 - u)⁻¹]
      refine ⟨k, ?_, ?_⟩
      · exact ((inv_lt_comm₀ (by positivity) hu0).mpr h1).le
      · have : (k + 3 : ℝ)⁻¹ < 1 - u := (inv_lt_comm₀ (by positivity) (by linarith)).mpr h2
        simp only [hcdef]
        linarith
  ext s hs
  have hsplit : ∀ μ : Measure ℝ, μ (Ioo 0 1)ᶜ = 0 → μ s = ⨆ k, μ (s ∩ I k) := by
    intro μ hμ
    rw [← measure_inter_add_sdiff₀ s measurableSet_Ioo.nullMeasurableSet,
      measure_mono_null (sdiff_subset_compl _ _) hμ, add_zero, ← hunion, inter_iUnion]
    exact (Monotone.measure_iUnion fun j k hjk => inter_subset_inter_right s (hmono hjk))
  rw [hsplit _ hF.lsMeasure_compl_Ioo, hsplit _ (densityMeasure_compl_Ioo q)]
  refine iSup_congr fun k => ?_
  rw [← Measure.restrict_apply hs, ← Measure.restrict_apply hs, hI k]

/-- Integration against `dQ` is integration against `q du` on `(0, 1)`. -/
theorem IsQuantileDensity.lintegral_lsMeasure (hF : IsCDF F)
    (h : IsQuantileDensity (quantileFn F) q) (hq : Measurable q) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ u, g u ∂(lsMeasure F) = ∫⁻ u in Ioo 0 1, ENNReal.ofReal (q u) * g u := by
  rw [h.lsMeasure_eq hF, densityMeasure, lintegral_withDensity_eq_lintegral_mul _
    hq.ennreal_ofReal hg]
  rfl

/-! ### Local integrability and continuity -/

theorem IsQuantileDensity.locallyIntegrableOn (h : IsQuantileDensity Q q) :
    LocallyIntegrableOn q (Ioo 0 1) := by
  rw [locallyIntegrableOn_iff isOpen_Ioo.isLocallyClosed]
  intro k hk hkc
  rcases k.eq_empty_or_nonempty with rfl | hne
  · exact integrableOn_empty
  have ha := hk (hkc.sInf_mem hne)
  have hb := hk (hkc.sSup_mem hne)
  have hab : sInf k ≤ sSup k := csInf_le_csSup hne hkc.bddBelow hkc.bddAbove
  have hi := (h (sInf k) (sSup k) ha.1 hab hb.2).1
  exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hi).mono_set
    fun x hx => ⟨csInf_le hkc.bddBelow hx, le_csSup hkc.bddAbove hx⟩

theorem IsQuantileDensity.aestronglyMeasurable (h : IsQuantileDensity Q q) :
    AEStronglyMeasurable q (volume.restrict (Ioo 0 1)) :=
  h.locallyIntegrableOn.aestronglyMeasurable

/-- A locally absolutely continuous quantile function is continuous on `(0, 1)`. -/
theorem LocallyAbsCont.continuousOn (h : LocallyAbsCont Q) : ContinuousOn Q (Ioo 0 1) := by
  intro u hu
  have ha : 0 < u / 2 := by linarith [hu.1]
  have hb : (u + 1) / 2 < 1 := by linarith [hu.2]
  have hc := (h (u / 2) ((u + 1) / 2) ha (by linarith [hu.2]) hb).continuousOn
  rw [uIcc_of_le (by linarith [hu.2])] at hc
  exact (hc.continuousAt (Icc_mem_nhds (by linarith [hu.1]) (by linarith [hu.2]))).continuousWithinAt

/-- Integration against `dQ` is integration against `q du` on `(0, 1)`, for an a.e.-measurable
density. -/
theorem IsQuantileDensity.lintegral_lsMeasure_of_aemeasurable (hF : IsCDF F)
    (h : IsQuantileDensity (quantileFn F) q) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ u, g u ∂(lsMeasure F) = ∫⁻ u in Ioo 0 1, ENNReal.ofReal (q u) * g u := by
  rw [h.lsMeasure_eq hF, densityMeasure, lintegral_withDensity_eq_lintegral_mul₀
    h.aestronglyMeasurable.aemeasurable.ennreal_ofReal hg.aemeasurable]
  rfl

end QuantileProcess.QuantileL1
