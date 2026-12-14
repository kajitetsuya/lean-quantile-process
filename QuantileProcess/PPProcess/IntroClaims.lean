/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.PPProcess.Necessity

/-!
# Claims of the introduction of the P–P paper

* `ac_without_continuity`: `G` with an atom `1/2` at `0` and mass `1/2` uniform on `[1, 2]`
  (`exG`). With `F = G`, the cdfs are discontinuous but `R(u) = max(1/2, u)` is absolutely
  continuous. With `F` uniform on `[0, 2]` (`exF`), `R = Q/2` on `(0, 1)` jumps at `1/2`, so `R`
  is not absolutely continuous.
* `integrableOn_limitPath`: for any laws `μX, μY` and any functions `b₁, b₂` continuous on
  `[0, 1]`, the path `u ↦ b₁(R(u)) - r(u) b₂(u)` is integrable on `(0, 1)`, where `r = R'`. The
  density `r` is integrable because `R` is nondecreasing and bounded, so no assumption on `r` is
  needed. Applied to the paths of Brownian bridges `B₁, B₂`, every sample path of
  `B₁ ∘ R - r B₂` is integrable (`integrableOn_limitPath_bridge`).
-/

namespace QuantileProcess.PPProcess

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
  QuantileProcess.QuantileL1
open scoped ENNReal

/-! ### Integrable sample paths -/

section Paths

variable (μX μY : Measure ℝ) [IsProbabilityMeasure μY]

/-- The density `r = R'` of the P–P curve is integrable on `(0, 1)`: `R` is monotone. -/
theorem integrableOn_Ioo_deriv_ppCurve :
    IntegrableOn (deriv (ppCurve μX μY)) (Ioo 0 1) := by
  have h := ((monotone_ppCurve μX μY).monotoneOn (uIcc 0 1)).intervalIntegrable_deriv
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h
  exact h.mono_set Ioo_subset_Ioc_self

/-- **The limit has integrable sample paths**: for `b₁, b₂` continuous on `[0, 1]`,
`u ↦ b₁(R(u)) - r(u) b₂(u)` is integrable on `(0, 1)`. No assumption on `R` is needed. -/
theorem integrableOn_limitPath {b₁ b₂ : ℝ → ℝ} (hb₁ : ContinuousOn b₁ (Icc 0 1))
    (hb₂ : ContinuousOn b₂ (Icc 0 1)) :
    IntegrableOn (fun u => b₁ (ppCurve μX μY u) - deriv (ppCurve μX μY) u * b₂ u) (Ioo 0 1) := by
  set e₁ : ℝ → ℝ := fun t => b₁ (projIcc 0 1 zero_le_one t)
  set e₂ : ℝ → ℝ := fun t => b₂ (projIcc 0 1 zero_le_one t)
  have he₁ : Continuous e₁ := hb₁.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    fun t => Subtype.mem _
  have he₂ : Continuous e₂ := hb₂.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    fun t => Subtype.mem _
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hb₁
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hb₂
  have hR := (monotone_ppCurve μX μY).measurable
  have h1 : IntegrableOn (fun u => b₁ (ppCurve μX μY u)) (Ioo 0 1) := by
    have e : (fun u => b₁ (ppCurve μX μY u)) = fun u => e₁ (ppCurve μX μY u) := funext fun u => by
      simp [e₁, projIcc_of_mem zero_le_one (ppCurve_mem_Icc μX μY u)]
    rw [e]
    refine Integrable.of_bound (he₁.measurable.comp hR).aestronglyMeasurable C₁
      (ae_of_all _ fun u => ?_)
    exact hC₁ _ (projIcc 0 1 zero_le_one (ppCurve μX μY u)).2
  have h2 : IntegrableOn (fun u => deriv (ppCurve μX μY) u * b₂ u) (Ioo 0 1) := by
    refine (integrableOn_Ioo_deriv_ppCurve μX μY).mul_bdd (c := C₂)
      ((he₂.measurable).aestronglyMeasurable.congr ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      simp [e₂, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hu)]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact hC₂ u (Ioo_subset_Icc_self hu)
  exact h1.sub h2

/-- Every sample path of `B₁ ∘ R - r B₂` is integrable on `(0, 1)` for Brownian bridges
`B₁, B₂`. -/
theorem integrableOn_limitPath_bridge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B₁ B₂ : ℝ → Ω → ℝ} (hB₁ : IsBrownianBridge B₁ P) (hB₂ : IsBrownianBridge B₂ P) (ω : Ω) :
    IntegrableOn (fun u => B₁ (ppCurve μX μY u) ω - deriv (ppCurve μX μY) u * B₂ u ω)
      (Ioo 0 1) :=
  integrableOn_limitPath μX μY (hB₁.continuousOn ω) (hB₂.continuousOn ω)

end Paths

/-! ### Absolute continuity of `R` does not need continuous `F` and `G` -/

section Example

/-- `G`: an atom of mass `1/2` at `0` and mass `1/2` spread uniformly on `[1, 2]`. -/
noncomputable def exG : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc 1 2)

/-- `F`: the uniform law on `[0, 2]`. -/
noncomputable def exF : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc 0 2)

theorem volume_Iic_inter_Icc {a b x : ℝ} (hab : a ≤ b) :
    volume (Iic x ∩ Icc a b) = ENNReal.ofReal (min (max (x - a) 0) (b - a)) := by
  rcases lt_or_ge x a with h | h
  · have : Iic x ∩ Icc a b = ∅ := by
      ext y; simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false]
      intro h1; linarith [h1.1, h1.2.1]
    rw [this, measure_empty, max_eq_right (by linarith), min_eq_left (by linarith),
      ENNReal.ofReal_zero]
  rcases le_or_gt x b with h' | h'
  · have : Iic x ∩ Icc a b = Icc a x := by
      ext y; simp only [mem_inter_iff, mem_Iic, mem_Icc]
      constructor
      · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans h'⟩
    rw [this, Real.volume_Icc, max_eq_left (by linarith), min_eq_left (by linarith)]
  · have : Iic x ∩ Icc a b = Icc a b := by
      ext y; simp only [mem_inter_iff, mem_Iic, mem_Icc]
      constructor
      · rintro ⟨-, h2⟩; exact h2
      · rintro ⟨h1, h2⟩; exact ⟨h2.trans h'.le, h1, h2⟩
    rw [this, Real.volume_Icc, max_eq_left (by linarith), min_eq_right (by linarith)]

theorem inv_two_ennreal : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
  rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

theorem exG_Iic (x : ℝ) :
    exG (Iic x) = ENNReal.ofReal ((if 0 ≤ x then 1 / 2 else 0) + min (max (x - 1) 0) 1 / 2) := by
  have hm : 0 ≤ min (max (x - 1) 0) 1 := le_min (le_max_right _ _) zero_le_one
  rw [exG, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply' _ measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
    volume_Iic_inter_Icc (by norm_num), show (2 : ℝ) - 1 = 1 by norm_num, smul_eq_mul, smul_eq_mul,
    inv_two_ennreal, ← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by split_ifs <;> norm_num)
      (by positivity)]
  congr 1
  · by_cases h : 0 ≤ x
    · simp [h]
    · simp [h]
  · congr 1; ring

instance : IsProbabilityMeasure exG := ⟨by
  have := exG_Iic 2
  rw [show exG univ = exG (Iic 2) from ?_]
  · rw [this]; norm_num
  · rw [exG, Measure.add_apply, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      Measure.smul_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
      Measure.dirac_apply' _ measurableSet_Iic, indicator_of_mem (show (0 : ℝ) ∈ Iic 2 by
        norm_num [mem_Iic]), Measure.restrict_apply_univ, Measure.restrict_apply measurableSet_Iic,
      show Iic (2 : ℝ) ∩ Icc 1 2 = Icc 1 2 from inter_eq_right.mpr fun y hy => hy.2]
    rfl⟩

theorem cdf_exG (x : ℝ) :
    cdf exG x = (if 0 ≤ x then 1 / 2 else 0) + min (max (x - 1) 0) 1 / 2 := by
  rw [cdf_eq_real, measureReal_def, exG_Iic, ENNReal.toReal_ofReal]
  have : 0 ≤ min (max (x - 1) 0) 1 := le_min (le_max_right _ _) zero_le_one
  split_ifs <;> positivity

theorem exF_Iic (x : ℝ) : exF (Iic x) = ENNReal.ofReal (min (max x 0) 2 / 2) := by
  rw [exF, Measure.smul_apply, Measure.restrict_apply measurableSet_Iic,
    volume_Iic_inter_Icc (by norm_num), smul_eq_mul, inv_two_ennreal,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; simp only [sub_zero]; ring

instance : IsProbabilityMeasure exF := ⟨by
  rw [exF, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul,
    inv_two_ennreal, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num⟩

theorem cdf_exF (x : ℝ) : cdf exF x = min (max x 0) 2 / 2 := by
  rw [cdf_eq_real, measureReal_def, exF_Iic, ENNReal.toReal_ofReal]
  have : 0 ≤ min (max x 0) 2 := le_min (le_max_right _ _) zero_le_two
  positivity

theorem quantile_exG_of_le {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (h : u ≤ 1 / 2) :
    quantile exG u = 0 := by
  have hG := isCDF_cdf exG
  refine le_antisymm ((hG.quantile_le_iff hu).mpr ?_) (not_lt.mp fun hlt => ?_)
  · rw [cdf_exG]; simp; linarith
  · have hlt' : quantileFn (cdf exG) u < 0 := hlt
    have := (hG.quantile_le_iff hu).mp le_rfl
    rw [cdf_exG, ite_eq_right (not_le.mpr hlt'), max_eq_right (by linarith), min_eq_left zero_le_one]
      at this
    linarith [hu.1]

theorem quantile_exG_of_gt {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (h : 1 / 2 < u) :
    quantile exG u = 2 * u := by
  have hG := isCDF_cdf exG
  refine le_antisymm ((hG.quantile_le_iff hu).mpr ?_) (not_lt.mp fun hlt => ?_)
  · rw [cdf_exG, ite_eq_left (by linarith), max_eq_left (by linarith), min_eq_left (by linarith [hu.2])]
    linarith
  · have h1 := (hG.quantile_le_iff hu).mp le_rfl
    rw [cdf_exG] at h1
    set q := quantileFn (cdf exG) u
    have hlt' : q < 2 * u := hlt
    by_cases h0 : 0 ≤ q
    · rw [ite_eq_left h0] at h1
      have : min (max (q - 1) 0) 1 / 2 < u - 1 / 2 := by
        have : min (max (q - 1) 0) 1 ≤ max (q - 1) 0 := min_le_left _ _
        have : max (q - 1) 0 < 2 * u - 1 := max_lt (by linarith) (by linarith)
        linarith
      linarith
    · rw [ite_eq_right h0] at h1
      have : min (max (q - 1) 0) 1 / 2 ≤ 0 := by
        rw [max_eq_right (by linarith), min_eq_left zero_le_one]; norm_num
      linarith [hu.1]

theorem ppCurve_exG_exG_of_mem {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    cdf exG (quantile exG u) = max (1 / 2) u := by
  rcases le_or_gt u (1 / 2) with h | h
  · rw [quantile_exG_of_le hu h, cdf_exG, max_eq_left h]; norm_num
  · rw [quantile_exG_of_gt hu h, cdf_exG, max_eq_right h.le, ite_eq_left (by linarith),
      max_eq_left (by linarith), min_eq_left (by linarith [hu.2])]
    ring

theorem ppCurve_exF_exG_of_mem {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    cdf exF (quantile exG u) = quantile exG u / 2 := by
  rcases le_or_gt u (1 / 2) with h | h
  · rw [quantile_exG_of_le hu h, cdf_exF]; norm_num
  · rw [quantile_exG_of_gt hu h, cdf_exF, max_eq_left (by linarith), min_eq_left (by linarith [hu.2])]

/-- With `F = G`, `R(u) = max(1/2, u)` on `[0, 1]`. -/
theorem ppCurve_exG_exG {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : ppCurve exG exG u = max (1 / 2) u := by
  have hI : ∀ v : Ioo (0 : ℝ) 1, cdf exG (quantile exG v) = max (1 / 2) (v : ℝ) := fun v =>
    ppCurve_exG_exG_of_mem v.2
  have hne : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 4, by norm_num, by norm_num⟩⟩
  have hbdd : BddAbove (range fun v : Ioo (0 : ℝ) 1 => max (1 / 2 : ℝ) v) :=
    ⟨1, by rintro _ ⟨v, rfl⟩; exact max_le (by norm_num) v.2.2.le⟩
  have hbddb : BddBelow (range fun v : Ioo (0 : ℝ) 1 => max (1 / 2 : ℝ) v) :=
    ⟨1 / 2, by rintro _ ⟨v, rfl⟩; exact le_max_left _ _⟩
  unfold ppCurve endExt
  simp_rw [hI]
  split_ifs with h0 h1
  · have hu0 : u = 0 := le_antisymm h0 hu.1
    rw [hu0, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine le_antisymm ((ciInf_le hbddb (⟨1 / 4, by norm_num, by norm_num⟩ : Ioo (0 : ℝ) 1)).trans
      (by norm_num)) (le_ciInf fun v => le_max_left _ _)
  · have hu1 : u = 1 := le_antisymm hu.2 h1
    rw [hu1, max_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    refine le_antisymm (ciSup_le fun v => max_le (by norm_num) v.2.2.le)
      (le_of_forall_lt fun c hc => ?_)
    set v := (max c (1 / 2) + 1) / 2
    have hv : v ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by
      have := max_lt hc (by norm_num : (1 / 2 : ℝ) < 1); simp only [v]; linarith⟩
    have hcv : c < v := by have := le_max_left c (1 / 2); simp only [v]; linarith
    exact hcv.trans_le ((le_max_right _ _).trans (le_ciSup hbdd (⟨v, hv⟩ : Ioo (0 : ℝ) 1)))
  · exact ppCurve_exG_exG_of_mem ⟨not_le.mp h0, not_le.mp h1⟩

/-- **The example of the introduction**: `G` has an atom at `0`, so `F = G` is discontinuous, yet
the P–P curve of `(G, G)` is absolutely continuous. With `F` uniform on `[0, 2]`, the P–P curve
coincides on `(0, 1)` with `Q/2`, which is discontinuous, so it is not absolutely continuous. -/
theorem ac_without_continuity :
    ¬ Continuous (cdf exG) ∧ AbsolutelyContinuousOnInterval (ppCurve exG exG) 0 1 ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, ppCurve exF exG u = quantile exG u / 2) ∧
      ¬ AbsolutelyContinuousOnInterval (ppCurve exF exG) 0 1 := by
  refine ⟨fun hc => ?_, ?_, fun u hu => by rw [ppCurve_of_mem _ _ hu, ppCurve_exF_exG_of_mem hu],
    fun hac => ?_⟩
  · -- `cdf exG` jumps at `0`
    have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Iio 0))
    have h0 : cdf exG 0 = 1 / 2 := by rw [cdf_exG]; norm_num
    have hlim : Tendsto (cdf exG) (𝓝[<] (0 : ℝ)) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [cdf_exG, ite_eq_right (not_le.mpr hx), max_eq_right (by linarith [show x < 0 from hx]),
        min_eq_left zero_le_one]
      norm_num
    have := tendsto_nhds_unique ht hlim
    rw [h0] at this; norm_num at this
  · refine (LipschitzWith.const_max LipschitzWith.id (1 / 2)).lipschitzOnWith.absolutelyContinuousOnInterval
      |>.congr fun u hu => ?_
    rw [uIcc_of_le zero_le_one] at hu
    exact (ppCurve_exG_exG hu).symm
  · -- the curve jumps at `1/2`
    have hcont := hac.continuousOn
    rw [uIcc_of_le zero_le_one] at hcont
    have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h12 : ppCurve exF exG (1 / 2) = 0 := by
      rw [ppCurve_of_mem _ _ ⟨by norm_num, by norm_num⟩, ppCurve_exF_exG_of_mem
        ⟨by norm_num, by norm_num⟩, quantile_exG_of_le ⟨by norm_num, by norm_num⟩ le_rfl]
      norm_num
    have hc := (hcont _ hh).mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) le_rfl) :
      Ioo (1 / 2 : ℝ) 1 ⊆ Icc 0 1)
    have : (𝓝[Ioo (1 / 2 : ℝ) 1] (1 / 2)).NeBot := left_nhdsWithin_Ioo_neBot (by norm_num)
    have hlim : Tendsto (ppCurve exF exG) (𝓝[Ioo (1 / 2 : ℝ) 1] (1 / 2)) (𝓝 (1 / 2)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds (f := id) ?_ |>.congr' ?_
      · exact tendsto_id
      · filter_upwards [self_mem_nhdsWithin] with v hv
        have hv' : v ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hv.1], hv.2⟩
        rw [id, ppCurve_of_mem _ _ hv', ppCurve_exF_exG_of_mem hv', quantile_exG_of_gt hv' hv.1]
        ring
    have := tendsto_nhds_unique hc.tendsto hlim
    rw [h12] at this; norm_num at this

end Example

end QuantileProcess.PPProcess
