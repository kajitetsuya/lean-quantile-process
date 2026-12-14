/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.QuantileL1.GeneralizedInverse
import QuantileProcess.Core.Cdf.Law
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Condition (1) and square integrability (Hoeffding 1973, Appendix)

The introduction (p. 1) states, citing Hoeffding (1973, pp. 64–5), that
`∫_0^1 √(u(1-u)) dQ(u) < ∞` (condition (1)) implies `∫_0^1 Q² < ∞`, and is implied by
`∫_0^1 Q² [log(1 + |Q|)]^{1+δ} < ∞` for some `δ > 0`.

* `integrableOn_sq_quantileFn` (Hoeffding's (A1)): (1) implies `∫_0^1 Q² < ∞`. The proof
  follows Hoeffding's (A1'). On `(1/2, 1)`,
  `∫ (Q(u) - Q(1/2))² du = ∫∫ λ{u : u > v ∨ w} dQ(v) dQ(w) ≤ ∫∫ (1 - v ∨ w) dQ dQ` and
  `1 - v ∨ w ≤ 2 √(v(1-v)) √(w(1-w))` for `v, w ≥ 1/2`; symmetrically on `(0, 1/2)`.
-/

namespace QuantileProcess.QuantileL1

open Set Filter Topology MeasureTheory QuantileProcess.Core
open scoped ENNReal

variable {F : ℝ → ℝ}

/-- `σ(u) = √(u(1-u))` as an `ℝ≥0∞`-valued weight. -/
noncomputable def sdWeight (u : ℝ) : ℝ≥0∞ := ENNReal.ofReal √(u * (1 - u))

theorem measurable_sdWeight : Measurable sdWeight :=
  (Real.continuous_sqrt.comp (continuous_id.mul (continuous_const.sub continuous_id))).measurable.ennreal_ofReal

/-- `1 - v ∨ w ≤ 2 √(v(1-v)) √(w(1-w))` for `v, w ∈ [1/2, 1]`. -/
theorem one_sub_max_le {v w : ℝ} (hv : 1 / 2 ≤ v) (hw : 1 / 2 ≤ w) (hv1 : v ≤ 1) (hw1 : w ≤ 1) :
    1 - max v w ≤ 2 * (√(v * (1 - v)) * √(w * (1 - w))) := by
  rw [← Real.sqrt_mul (by nlinarith), ← Real.sqrt_mul_self (by norm_num : (0:ℝ) ≤ 2),
    ← Real.sqrt_mul (by norm_num)]
  refine Real.le_sqrt_of_sq_le ?_
  have hp : 0 ≤ (1 - v) * (1 - w) := mul_nonneg (sub_nonneg.mpr hv1) (sub_nonneg.mpr hw1)
  have h4 : (1 - v) * (1 - w) ≤ 2 * 2 * (v * (1 - v) * (w * (1 - w))) := by
    nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ 4 * v * w - 1) hp]
  rcases le_total v w with h | h
  · rw [max_eq_right h]
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : 1 - w ≤ 1 - v) (sub_nonneg.mpr hw1)]
  · rw [max_eq_left h]
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 - v ≤ 1 - w) (sub_nonneg.mpr hv1)]

/-- `v ∧ w ≤ 2 √(v(1-v)) √(w(1-w))` for `v, w ∈ [0, 1/2]`. -/
theorem min_le_sd {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) (hv1 : v ≤ 1 / 2) (hw1 : w ≤ 1 / 2) :
    min v w ≤ 2 * (√(v * (1 - v)) * √(w * (1 - w))) := by
  rw [← Real.sqrt_mul (by nlinarith), ← Real.sqrt_mul_self (by norm_num : (0:ℝ) ≤ 2),
    ← Real.sqrt_mul (by norm_num)]
  refine Real.le_sqrt_of_sq_le ?_
  have hp : 0 ≤ v * w := mul_nonneg hv hw
  have h4 : v * w ≤ 2 * 2 * (v * (1 - v) * (w * (1 - w))) := by
    nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ 4 * (1 - v) * (1 - w) - 1) hp]
  rcases le_total v w with h | h
  · rw [min_eq_left h]
    nlinarith [mul_le_mul_of_nonneg_left h hv]
  · rw [min_eq_right h]
    nlinarith [mul_le_mul_of_nonneg_left h hw]

variable (hF : IsCDF F)

/-- Tonelli for a kernel `k(u, v) k(u, w)`: `∫_I (∫ k(u, ·) dμ)² du = ∫∫ (∫_I k(u, v) k(u, w) du) dμ dμ`. -/
theorem lintegral_sq_kernel {μ : Measure ℝ} [SFinite μ] {I : Set ℝ} {k : ℝ → ℝ → ℝ≥0∞}
    (hk : Measurable (Function.uncurry k)) :
    ∫⁻ u in I, (∫⁻ v, k u v ∂μ) ^ 2 =
      ∫⁻ v, ∫⁻ w, (∫⁻ u in I, k u v * k u w) ∂μ ∂μ := by
  have hsq : ∀ u, (∫⁻ v, k u v ∂μ) ^ 2 = ∫⁻ v, ∫⁻ w, k u v * k u w ∂μ ∂μ := fun u => by
    have hku : Measurable (k u) := hk.comp (measurable_const.prodMk measurable_id)
    rw [sq, lintegral_lintegral_mul hku.aemeasurable hku.aemeasurable]
  simp_rw [hsq]
  have h3 : Measurable fun q : (ℝ × ℝ) × ℝ => k q.1.1 q.1.2 * k q.1.1 q.2 :=
    (hk.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst))).mul
      (hk.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  rw [lintegral_lintegral_swap (h3.lintegral_prod_right').aemeasurable]
  congr 1
  funext v
  have h2 : Measurable (Function.uncurry fun u w => k u v * k u w) :=
    (hk.comp (measurable_fst.prodMk measurable_const)).mul hk
  exact lintegral_lintegral_swap h2.aemeasurable

/-- `∫∫ (2 1_A σ)(v) (1_A σ)(w) dμ dμ ≤ 2 (∫ σ dμ)²`. -/
theorem lintegral_lintegral_sd_le (μ : Measure ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    ∫⁻ v, ∫⁻ w, 2 * A.indicator sdWeight v * A.indicator sdWeight w ∂μ ∂μ ≤
      2 * (∫⁻ v, sdWeight v ∂μ) ^ 2 := by
  have hm := (measurable_sdWeight.indicator hA)
  rw [lintegral_lintegral_mul (hm.const_mul 2).aemeasurable hm.aemeasurable,
    lintegral_const_mul _ hm, mul_assoc, ← sq]
  gcongr
  exact indicator_le_self _ _ _

include hF in
theorem quantileFn_mono_of_mem {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    quantileFn F a ≤ quantileFn F b := by
  have h1 : b ≤ F (quantileFn F b) :=
    (hF.le_apply_iff_quantileFn_le ⟨by linarith, hb⟩).mpr le_rfl
  exact (hF.le_apply_iff_quantileFn_le ⟨ha, by linarith⟩).mp (hab.trans h1)

include hF in
/-- The right half: `∫_{(1/2,1)} (Q(u) - Q(1/2))² ≤ 2 (∫ σ dQ)²`. -/
theorem lintegral_right_sq_le :
    ∫⁻ u in Ioo (1 / 2) 1, ENNReal.ofReal ((quantileFn F u - quantileFn F (1 / 2)) ^ 2) ≤
      2 * (∫⁻ v, sdWeight v ∂(lsMeasure F)) ^ 2 := by
  set c : ℝ := 1 / 2 with hc
  set k : ℝ → ℝ → ℝ≥0∞ := fun u v => if c ≤ v ∧ v < u then 1 else 0 with hkdef
  have hk : Measurable (Function.uncurry k) :=
    Measurable.ite ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst)) measurable_const measurable_const
  have hpt : ∀ u ∈ Ioo c 1, ENNReal.ofReal ((quantileFn F u - quantileFn F c) ^ 2) =
      (∫⁻ v, k u v ∂(lsMeasure F)) ^ 2 := by
    intro u hu
    have e : ∫⁻ v, k u v ∂(lsMeasure F) = lsMeasure F (Ico c u) := by
      rw [← lintegral_indicator_one measurableSet_Ico]
      refine lintegral_congr fun v => ?_
      by_cases h : c ≤ v ∧ v < u
      · simp [hkdef, h]
      · simp [hkdef, h]
    rw [e, hF.lsMeasure_Ico (by norm_num) hu.1.le hu.2, ← ENNReal.ofReal_pow
      (sub_nonneg.mpr (quantileFn_mono_of_mem hF (by norm_num) hu.1.le hu.2))]
  rw [setLIntegral_congr_fun measurableSet_Ioo hpt, lintegral_sq_kernel hk]
  refine le_trans (lintegral_mono (μ := lsMeasure F) fun v =>
    lintegral_mono (μ := lsMeasure F) fun w => (?_ : _ ≤
    2 * (Ici c).indicator sdWeight v * (Ici c).indicator sdWeight w))
    (lintegral_lintegral_sd_le (lsMeasure F) measurableSet_Ici)
  by_cases hvw : c ≤ v ∧ c ≤ w
  · have hb : ∫⁻ u in Ioo c 1, k u v * k u w ≤ ENNReal.ofReal (1 - max v w) := by
      calc ∫⁻ u in Ioo c 1, k u v * k u w ≤ ∫⁻ u in Ioo c 1, (Ioi (max v w)).indicator 1 u :=
            lintegral_mono fun u => by
              by_cases hu : max v w < u
              · rw [indicator_of_mem (show u ∈ Ioi (max v w) from hu), Pi.one_apply]
                simp only [hkdef]
                split_ifs <;> simp
              · rw [indicator_of_notMem (show u ∉ Ioi (max v w) from hu)]
                have : ¬ (v < u ∧ w < u) := fun h => hu (max_lt h.1 h.2)
                simp only [hkdef]
                split_ifs with h1 h2 <;> simp_all
        _ ≤ volume (Ioo (max v w) 1) := by
            rw [lintegral_indicator_one measurableSet_Ioi, Measure.restrict_apply measurableSet_Ioi]
            exact measure_mono fun u hu => ⟨hu.1, hu.2.2⟩
        _ = ENNReal.ofReal (1 - max v w) := Real.volume_Ioo
    refine hb.trans ?_
    rw [indicator_of_mem (show v ∈ Ici c from hvw.1), indicator_of_mem (show w ∈ Ici c from hvw.2)]
    rcases le_or_gt 1 (max v w) with h1 | h1
    · rw [ENNReal.ofReal_of_nonpos (by linarith)]; exact zero_le
    · rw [sdWeight, sdWeight, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_assoc]
      exact one_sub_max_le hvw.1 hvw.2 (le_max_left v w |>.trans h1.le)
        (le_max_right v w |>.trans h1.le)
  · have : ∀ u, k u v * k u w = 0 := fun u => by
      simp only [hkdef]
      by_cases h1 : c ≤ v ∧ v < u
      · have h2 : ¬ (c ≤ w ∧ w < u) := fun h2 => hvw ⟨h1.1, h2.1⟩
        simp [h1, h2]
      · simp [h1]
    simp [this]

include hF in
/-- The left half: `∫_{(0,1/2)} (Q(1/2) - Q(u))² ≤ 2 (∫ σ dQ)²`. -/
theorem lintegral_left_sq_le :
    ∫⁻ u in Ioo 0 (1 / 2), ENNReal.ofReal ((quantileFn F (1 / 2) - quantileFn F u) ^ 2) ≤
      2 * (∫⁻ v, sdWeight v ∂(lsMeasure F)) ^ 2 := by
  set c : ℝ := 1 / 2 with hc
  set k : ℝ → ℝ → ℝ≥0∞ := fun u v => if u ≤ v ∧ v < c then 1 else 0 with hkdef
  have hk : Measurable (Function.uncurry k) :=
    Measurable.ite ((measurableSet_le measurable_fst measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_const)) measurable_const measurable_const
  have hpt : ∀ u ∈ Ioo 0 c, ENNReal.ofReal ((quantileFn F c - quantileFn F u) ^ 2) =
      (∫⁻ v, k u v ∂(lsMeasure F)) ^ 2 := by
    intro u hu
    have e : ∫⁻ v, k u v ∂(lsMeasure F) = lsMeasure F (Ico u c) := by
      rw [← lintegral_indicator_one measurableSet_Ico]
      refine lintegral_congr fun v => ?_
      by_cases h : u ≤ v ∧ v < c
      · simp [hkdef, h]
      · simp [hkdef, h]
    rw [e, hF.lsMeasure_Ico hu.1 hu.2.le (by norm_num), ← ENNReal.ofReal_pow
      (sub_nonneg.mpr (quantileFn_mono_of_mem hF hu.1 hu.2.le (by norm_num)))]
  rw [setLIntegral_congr_fun measurableSet_Ioo hpt, lintegral_sq_kernel hk]
  refine le_trans (lintegral_mono (μ := lsMeasure F) fun v =>
    lintegral_mono (μ := lsMeasure F) fun w => (?_ : _ ≤
    2 * (Iio c).indicator sdWeight v * (Iio c).indicator sdWeight w))
    (lintegral_lintegral_sd_le (lsMeasure F) (measurableSet_Iio (a := c)))
  by_cases hvw : v < c ∧ w < c
  · have hb : ∫⁻ u in Ioo 0 c, k u v * k u w ≤ ENNReal.ofReal (min v w) := by
      calc ∫⁻ u in Ioo 0 c, k u v * k u w ≤ ∫⁻ u in Ioo 0 c, (Iic (min v w)).indicator 1 u :=
            lintegral_mono fun u => by
              by_cases hu : u ≤ min v w
              · rw [indicator_of_mem (show u ∈ Iic (min v w) from hu), Pi.one_apply]
                simp only [hkdef]
                split_ifs <;> simp
              · rw [indicator_of_notMem (show u ∉ Iic (min v w) from hu)]
                have : ¬ (u ≤ v ∧ u ≤ w) := fun h => hu (le_min h.1 h.2)
                simp only [hkdef]
                split_ifs with h1 h2 <;> simp_all
        _ ≤ volume (Ioc 0 (min v w)) := by
            rw [lintegral_indicator_one measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
            exact measure_mono fun u hu => ⟨hu.2.1, hu.1⟩
        _ = ENNReal.ofReal (min v w) := by rw [Real.volume_Ioc, sub_zero]
    refine hb.trans ?_
    rw [indicator_of_mem (show v ∈ Iio c from hvw.1), indicator_of_mem (show w ∈ Iio c from hvw.2)]
    rcases le_or_gt (min v w) 0 with h0 | h0
    · rw [ENNReal.ofReal_of_nonpos h0]; exact zero_le
    · rw [sdWeight, sdWeight, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_assoc]
      exact min_le_sd ((lt_min_iff.mp h0).1.le) ((lt_min_iff.mp h0).2.le) hvw.1.le hvw.2.le
  · have : ∀ u, k u v * k u w = 0 := fun u => by
      simp only [hkdef]
      by_cases h1 : u ≤ v ∧ v < c
      · have h2 : ¬ (u ≤ w ∧ w < c) := fun h2 => hvw ⟨h1.2, h2.2⟩
        simp [h1, h2]
      · simp [h1]
    simp [this]

include hF in
/-- **Hoeffding (1973), (A1)**: condition (1) implies `∫_0^1 Q² < ∞`. -/
theorem lintegral_sq_quantileFn_lt_top (h1 : ∫⁻ v, sdWeight v ∂(lsMeasure F) < ∞) :
    ∫⁻ u in Ioo 0 1, ENNReal.ofReal (quantileFn F u ^ 2) < ∞ := by
  set c : ℝ := 1 / 2
  set a := quantileFn F c
  have hJ : 2 * (∫⁻ v, sdWeight v ∂(lsMeasure F)) ^ 2 < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofNat_lt_top (ENNReal.pow_lt_top h1)
  have hpt : ∀ u, ENNReal.ofReal (quantileFn F u ^ 2) ≤
      2 * ENNReal.ofReal ((quantileFn F u - a) ^ 2) + 2 * ENNReal.ofReal (a ^ 2) := fun u => by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (quantileFn F u - 2 * a)])
  have hsplit : Ioo (0 : ℝ) 1 ⊆ Ioo 0 c ∪ Ioo c 1 ∪ {c} := fun u hu => by
    rcases lt_trichotomy u c with h | h | h
    · exact Or.inl (Or.inl ⟨hu.1, h⟩)
    · exact Or.inr h
    · exact Or.inl (Or.inr ⟨h, hu.2⟩)
  have hfin : ∀ s : Set ℝ, volume s < ∞ → ∀ g : ℝ → ℝ≥0∞, Measurable g → (∫⁻ u in s, g u < ∞) →
      ∫⁻ u in s, (2 * g u + 2 * ENNReal.ofReal (a ^ 2)) < ∞ := by
    intro s hs g hgm hg
    calc ∫⁻ u in s, (2 * g u + 2 * ENNReal.ofReal (a ^ 2))
        = (∫⁻ u in s, 2 * g u) + ∫⁻ _u in s, 2 * ENNReal.ofReal (a ^ 2) :=
          lintegral_add_left (hgm.const_mul 2) _
      _ < ∞ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, setLIntegral_const]
          have h2 : (2 : ℝ≥0∞) < ∞ := by norm_num
          exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top h2 hg,
            ENNReal.mul_lt_top (ENNReal.mul_lt_top h2 ENNReal.ofReal_lt_top) hs⟩
  have hgm : Measurable fun u => ENNReal.ofReal ((quantileFn F u - a) ^ 2) :=
    ((hF.measurable_quantileFn.sub_const a).pow_const 2).ennreal_ofReal
  have hR : ∫⁻ u in Ioo c 1, ENNReal.ofReal (quantileFn F u ^ 2) < ∞ :=
    (setLIntegral_mono' measurableSet_Ioo fun u _ => hpt u).trans_lt
      (hfin _ measure_Ioo_lt_top _ hgm ((lintegral_right_sq_le hF).trans_lt hJ))
  have hL : ∫⁻ u in Ioo 0 c, ENNReal.ofReal (quantileFn F u ^ 2) < ∞ := by
    refine (setLIntegral_mono' measurableSet_Ioo fun u _ => hpt u).trans_lt
      (hfin _ measure_Ioo_lt_top _ hgm ((lintegral_mono fun u => ?_).trans_lt
        ((lintegral_left_sq_le hF).trans_lt hJ)))
    rw [show (quantileFn F u - a) ^ 2 = (a - quantileFn F u) ^ 2 by ring]
  calc ∫⁻ u in Ioo 0 1, ENNReal.ofReal (quantileFn F u ^ 2)
      ≤ ∫⁻ u in Ioo 0 c ∪ Ioo c 1 ∪ {c}, ENNReal.ofReal (quantileFn F u ^ 2) :=
        lintegral_mono_set hsplit
    _ ≤ (∫⁻ u in Ioo 0 c ∪ Ioo c 1, ENNReal.ofReal (quantileFn F u ^ 2)) +
          ∫⁻ u in {c}, ENNReal.ofReal (quantileFn F u ^ 2) := lintegral_union_le _ _ _
    _ ≤ ((∫⁻ u in Ioo 0 c, ENNReal.ofReal (quantileFn F u ^ 2)) +
          ∫⁻ u in Ioo c 1, ENNReal.ofReal (quantileFn F u ^ 2)) +
          ∫⁻ u in {c}, ENNReal.ofReal (quantileFn F u ^ 2) := by
        gcongr; exact lintegral_union_le _ _ _
    _ < ∞ := by
        rw [Measure.restrict_singleton, Real.volume_singleton, zero_smul, lintegral_zero_measure,
          add_zero]
        exact ENNReal.add_lt_top.mpr ⟨hL, hR⟩

include hF in
/-- **Hoeffding (1973), (A1)**, in integrable form: (1) implies `Q ∈ L²(0, 1)`. -/
theorem memLp_two_quantileFn (h1 : ∫⁻ v, sdWeight v ∂(lsMeasure F) < ∞) :
    MemLp (quantileFn F) 2 unifP := by
  have hm := hF.measurable_quantileFn
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun u => sq_nonneg _)]
  exact lintegral_sq_quantileFn_lt_top hF h1

end QuantileProcess.QuantileL1
