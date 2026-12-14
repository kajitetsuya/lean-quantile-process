/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.QuantileL1.Hoeffding
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# A log-moment condition implies (1) (Hoeffding 1973, Appendix (A2))

`lintegral_sdWeight_lt_top_of_log_moment`: if `∫_0^1 Q² [log(1 + |Q|)]^{1+δ} < ∞` for some
`δ > 0`, then `∫_0^1 √(u(1-u)) dQ(u) < ∞`. This is condition (1), cited on p. 1 of the paper to
Hoeffding (1973, pp. 64–5).

The proof has two steps, both elementary.

* Hoeffding's (1.10'), one inequality per half (`lintegral_Ici_sdWeight_le`,
  `lintegral_Iio_sdWeight_le`). Use `√(1-v) ≤ ∫_v^1 (1-u)^{-1/2} du` and Tonelli against `dQ`:
  `∫_{[1/2,1)} √(v(1-v)) dQ(v) ≤ ∫_{1/2}^1 (1-u)^{-1/2} (Q(u) - Q(1/2)) du`, and similarly on
  `(0, 1/2)`.
* A replacement for the Young-inequality step of (A2'). With `t = |Q(u)|`,
  `s = u^{-1/2}` (or `(1-u)^{-1/2}`) and `L = log(1 + ·)`, there is the pointwise bound
  `t s ≤ 2^{1+δ} t² L(t)^{1+δ} + s²/L(s)^{1+δ} + s₀ t` (`mul_le_log_young`). Here
  `s²/L(s)^{1+δ} ≤ 2^{1+δ}/(u (-log u)^{1+δ})`, which is integrable near `0`
  (`integrableOn_inv_mul_neg_log_rpow`).
-/

namespace QuantileProcess.QuantileL1

open Set Filter Topology MeasureTheory QuantileProcess.Core Real
open scoped ENNReal

/-! ### Integrability of the weights -/

theorem integrableOn_inv_sqrt : IntegrableOn (fun u : ℝ => 1 / √u) (Ioc 0 (1 / 2)) := by
  refine intervalIntegral.integrableOn_deriv_of_nonneg (g := fun u => 2 * √u)
    ((continuous_const.mul continuous_sqrt).continuousOn) (fun u hu => ?_)
    (fun u hu => by positivity)
  have h := (hasDerivAt_sqrt hu.1.ne').const_mul 2
  convert h using 1
  field_simp

theorem integrableOn_inv_mul_neg_log_rpow {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun u : ℝ => (-log u) ^ (-(1 + δ)) / u) (Ioc 0 (1 / 2)) := by
  set g : ℝ → ℝ := fun u => (-log u) ^ (-δ) / δ with hgdef
  have hlogpos : ∀ u ∈ Ioo (0 : ℝ) (1 / 2), 0 < -log u := fun u hu =>
    neg_pos.mpr (log_neg hu.1 (by linarith [hu.2]))
  refine intervalIntegral.integrableOn_deriv_of_nonneg (g := g) ?_ (fun u hu => ?_)
    (fun u hu => div_nonneg (rpow_nonneg (hlogpos u hu).le _) hu.1.le)
  · intro u hu
    rcases eq_or_lt_of_le hu.1 with h0 | h0
    · subst h0
      refine (continuousWithinAt_Ioi_iff_Ici.mp ?_).mono Icc_subset_Ici_self
      have hg0 : g 0 = 0 := by simp [hgdef, zero_rpow (neg_ne_zero.mpr hδ.ne')]
      rw [ContinuousWithinAt, hg0]
      have h1 : Tendsto (fun u : ℝ => -log u) (𝓝[>] 0) atTop :=
        tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
      have h2 := ((tendsto_rpow_neg_atTop hδ).comp h1).div_const δ
      simpa [hgdef] using h2
    · have hu1 : u < 1 := by linarith [hu.2]
      have hl : 0 < -log u := neg_pos.mpr (log_neg h0 hu1)
      refine ((((continuousAt_log h0.ne').neg).rpow_const (Or.inl hl.ne')).div_const δ)
        |>.continuousWithinAt
  · have hu0 := hu.1
    have hl := hlogpos u hu
    have h := ((((hasDerivAt_log hu0.ne').neg).rpow_const (p := -δ) (Or.inl hl.ne')).div_const δ)
    convert h using 1
    rw [show -δ - 1 = -(1 + δ) by ring]
    simp only [Pi.neg_apply]
    field_simp

/-! ### The pointwise bound -/

/-- There is `s₀ ≥ 2` with `log(1 + s)^{1+δ} ≤ √s` for `s ≥ s₀`. -/
theorem exists_log_rpow_le_sqrt {δ : ℝ} (hδ : 0 < δ) :
    ∃ s₀ : ℝ, 2 ≤ s₀ ∧ ∀ s, s₀ ≤ s → log (1 + s) ^ (1 + δ) ≤ √s := by
  have hr : 0 < 1 / (4 * (1 + δ)) := by positivity
  have hlo := (isLittleO_log_rpow_atTop hr).bound one_pos
  obtain ⟨M, hM⟩ := eventually_atTop.mp hlo
  refine ⟨max 2 M, le_max_left _ _, fun s hs => ?_⟩
  have hs2 : 2 ≤ s := (le_max_left _ _).trans hs
  have h1 : log (1 + s) ≤ (1 + s) ^ (1 / (4 * (1 + δ))) := by
    have := hM (1 + s) (by linarith [(le_max_right 2 M).trans hs])
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (log_nonneg (by linarith)),
      abs_of_nonneg (rpow_nonneg (by linarith) _)] at this
    exact this
  have hl0 : 0 ≤ log (1 + s) := log_nonneg (by linarith)
  calc log (1 + s) ^ (1 + δ) ≤ ((1 + s) ^ (1 / (4 * (1 + δ)))) ^ (1 + δ) :=
        rpow_le_rpow hl0 h1 (by linarith)
    _ = (1 + s) ^ (1 / 4 : ℝ) := by
        rw [← rpow_mul (by linarith)]; congr 1; field_simp
    _ ≤ (2 * s) ^ (1 / 4 : ℝ) := rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    _ ≤ (s * s) ^ (1 / 4 : ℝ) := rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)
    _ = √s := by
        rw [sqrt_eq_rpow, ← sq, ← rpow_natCast, ← rpow_mul (by linarith)]; norm_num

/-- `t s ≤ 2^{1+δ} t² L(t)^{1+δ} + s²/L(s)^{1+δ} + s₀ t` with `L = log(1 + ·)`. -/
theorem mul_le_log_young {δ s₀ t s : ℝ} (hδ : 0 < δ) (hs₀0 : 0 ≤ s₀)
    (hs₀ : ∀ s, s₀ ≤ s → log (1 + s) ^ (1 + δ) ≤ √s) (ht : 0 ≤ t) (hs : 1 ≤ s) :
    t * s ≤ 2 ^ (1 + δ) * (t ^ 2 * log (1 + t) ^ (1 + δ)) + s ^ 2 / log (1 + s) ^ (1 + δ) +
      s₀ * t := by
  have hLs : 0 < log (1 + s) := log_pos (by linarith)
  have hLsδ : 0 < log (1 + s) ^ (1 + δ) := rpow_pos_of_pos hLs _
  have hA : 0 ≤ 2 ^ (1 + δ) * (t ^ 2 * log (1 + t) ^ (1 + δ)) :=
    mul_nonneg (rpow_nonneg (by norm_num) _)
      (mul_nonneg (sq_nonneg _) (rpow_nonneg (log_nonneg (by linarith)) _))
  have hB : 0 ≤ s ^ 2 / log (1 + s) ^ (1 + δ) := div_nonneg (sq_nonneg _) hLsδ.le
  rcases lt_or_ge s s₀ with h0 | h0
  · nlinarith
  rcases lt_or_ge t (s / log (1 + s) ^ (1 + δ)) with h1 | h1
  · have : t * s ≤ s ^ 2 / log (1 + s) ^ (1 + δ) := by
      rw [le_div_iff₀ hLsδ]
      rw [lt_div_iff₀ hLsδ] at h1
      nlinarith
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s₀) ht]
  · -- `t ≥ √s`, so `L(t) ≥ L(s)/2`
    have hsq : √s ≤ t := by
      refine le_trans ?_ h1
      rw [le_div_iff₀ hLsδ]
      calc √s * log (1 + s) ^ (1 + δ) ≤ √s * √s :=
            mul_le_mul_of_nonneg_left (hs₀ s h0) (sqrt_nonneg _)
        _ = s := mul_self_sqrt (by linarith)
    have hLt : log (1 + s) ≤ 2 * log (1 + t) := by
      have hts : s ≤ t ^ 2 := by
        nlinarith [mul_self_le_mul_self (sqrt_nonneg s) hsq, mul_self_sqrt (by linarith : (0 : ℝ) ≤ s)]
      have h2 : 1 + s ≤ (1 + t) ^ 2 := by nlinarith
      calc log (1 + s) ≤ log ((1 + t) ^ 2) := log_le_log (by linarith) h2
        _ = 2 * log (1 + t) := by rw [log_pow]; norm_num
    have hst : s ≤ t * log (1 + s) ^ (1 + δ) := by rwa [div_le_iff₀ hLsδ] at h1
    have hpow : log (1 + s) ^ (1 + δ) ≤ 2 ^ (1 + δ) * log (1 + t) ^ (1 + δ) := by
      rw [← mul_rpow (by norm_num) (log_nonneg (by linarith))]
      exact rpow_le_rpow hLs.le hLt (by linarith)
    have : t * s ≤ 2 ^ (1 + δ) * (t ^ 2 * log (1 + t) ^ (1 + δ)) := by
      calc t * s ≤ t * (t * log (1 + s) ^ (1 + δ)) := mul_le_mul_of_nonneg_left hst ht
        _ ≤ t * (t * (2 ^ (1 + δ) * log (1 + t) ^ (1 + δ))) := by gcongr
        _ = _ := by ring
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s₀) ht]

/-! ### Lebesgue-integral helpers -/

theorem lintegral_ofReal_lt_top_of_integrableOn {f : ℝ → ℝ} {s : Set ℝ}
    (h : IntegrableOn f s) : ∫⁻ u in s, ENNReal.ofReal (f u) < ∞ :=
  (lintegral_mono fun u => by
    rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_lt
    h.hasFiniteIntegral

/-- `u ↦ 1 - u` preserves Lebesgue measure. -/
theorem measurePreserving_one_sub :
    MeasurePreserving (fun x : ℝ => 1 - x) volume volume := by
  refine ⟨measurable_const.sub measurable_id, (Measure.ext_of_Ioc volume _ fun a b hab => ?_).symm⟩
  have hm : Measurable (fun x : ℝ => 1 - x) := measurable_const.sub measurable_id
  rw [Measure.map_apply hm measurableSet_Ioc]
  have e : (fun x : ℝ => 1 - x) ⁻¹' Ioc a b = Ico (1 - b) (1 - a) := by
    ext x
    simp only [mem_preimage, mem_Ioc, mem_Ico]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [e, Real.volume_Ioc, Real.volume_Ico]
  congr 1; ring

/-- Reflection `u ↦ 1 - u`: `∫_{(1/2,1)} f(1 - u) du = ∫_{(0,1/2)} f(u) du`. -/
theorem lintegral_Ioo_reflect (f : ℝ → ℝ≥0∞) :
    ∫⁻ u in Ioo (1 / 2) 1, f (1 - u) = ∫⁻ u in Ioo 0 (1 / 2), f u := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
  have e : (Ioo (1 / 2 : ℝ) 1).indicator (fun u => f (1 - u)) =
      fun u => (Ioo 0 (1 / 2 : ℝ)).indicator f (1 - u) := by
    funext u
    by_cases hu : u ∈ Ioo (1 / 2 : ℝ) 1
    · rw [indicator_of_mem hu, indicator_of_mem (show 1 - u ∈ Ioo (0 : ℝ) (1 / 2) from
        ⟨by linarith [hu.2], by linarith [hu.1]⟩)]
    · rw [indicator_of_notMem hu, indicator_of_notMem (show 1 - u ∉ Ioo (0 : ℝ) (1 / 2) from
        fun h => hu ⟨by linarith [h.2], by linarith [h.1]⟩)]
  rw [e]
  exact measurePreserving_one_sub.lintegral_comp_emb
    (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding _

/-! ### Step (1.10'): the weight against `dQ` is bounded by a Lebesgue integral -/

variable {F : ℝ → ℝ} (hF : IsCDF F)

include hF in
/-- Right half: `∫_{[1/2,∞)} σ dQ ≤ ∫_{1/2}^1 (1-u)^{-1/2} (Q(u) - Q(1/2)) du`. -/
theorem lintegral_Ici_sdWeight_le :
    ∫⁻ v, (Ici (1 / 2 : ℝ)).indicator sdWeight v ∂(lsMeasure F) ≤
      ∫⁻ u in Ioo (1 / 2) 1, ENNReal.ofReal (1 / √(1 - u)) *
        ENNReal.ofReal (quantileFn F u - quantileFn F (1 / 2)) := by
  set c : ℝ := 1 / 2 with hc
  set k : ℝ → ℝ → ℝ≥0∞ := fun u v => if c ≤ v ∧ v < u then 1 else 0 with hkdef
  set w : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (1 / √(1 - u)) with hwdef
  have hk : Measurable (Function.uncurry k) :=
    Measurable.ite ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst)) measurable_const measurable_const
  have hw : Measurable w := (measurable_const.div
    (continuous_sqrt.measurable.comp (measurable_const.sub measurable_id))).ennreal_ofReal
  -- pointwise bound
  have hpt : ∀ v, (Ici c).indicator sdWeight v ≤ ∫⁻ u in Ioo c 1, k u v * w u := by
    intro v
    by_cases hv : c ≤ v
    · rw [indicator_of_mem (show v ∈ Ici c from hv)]
      rcases lt_or_ge v 1 with hv1 | hv1
      · have hpos : 0 < 1 - v := by linarith
        calc sdWeight v ≤ ENNReal.ofReal √(1 - v) := by
              refine ENNReal.ofReal_le_ofReal (sqrt_le_sqrt ?_)
              nlinarith
          _ = ENNReal.ofReal (1 / √(1 - v)) * volume (Ioo v 1) := by
              rw [Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              field_simp
              rw [sq_sqrt hpos.le]
          _ = ∫⁻ _u in Ioo v 1, ENNReal.ofReal (1 / √(1 - v)) := by rw [setLIntegral_const, mul_comm]
          _ ≤ ∫⁻ u in Ioo v 1, w u := by
              refine setLIntegral_mono hw fun u hu => ENNReal.ofReal_le_ofReal ?_
              have h1 : 0 < √(1 - u) := sqrt_pos.mpr (by linarith [hu.2])
              exact one_div_le_one_div_of_le h1 (sqrt_le_sqrt (by linarith [hu.1]))
          _ = ∫⁻ u in Ioo c 1, (Ioo v 1).indicator w u := by
              rw [setLIntegral_indicator measurableSet_Ioo, inter_eq_left.mpr
                (Ioo_subset_Ioo_left hv)]
          _ ≤ ∫⁻ u in Ioo c 1, k u v * w u := lintegral_mono fun u => by
              by_cases hu : u ∈ Ioo v 1
              · rw [indicator_of_mem hu]
                simp [hkdef, hv, hu.1]
              · rw [indicator_of_notMem hu]; exact zero_le
      · have : sdWeight v = 0 := by
          rw [sdWeight, ENNReal.ofReal_eq_zero]
          rw [sqrt_eq_zero'.mpr (by nlinarith)]
        rw [this]; exact zero_le
    · rw [indicator_of_notMem (show v ∉ Ici c from hv)]; exact zero_le
  calc ∫⁻ v, (Ici c).indicator sdWeight v ∂(lsMeasure F)
      ≤ ∫⁻ v, (∫⁻ u in Ioo c 1, k u v * w u) ∂(lsMeasure F) := lintegral_mono hpt
    _ = ∫⁻ u in Ioo c 1, ∫⁻ v, k u v * w u ∂(lsMeasure F) := by
        refine lintegral_lintegral_swap ?_
        exact ((hk.comp measurable_swap).mul (hw.comp measurable_snd)).aemeasurable
    _ = ∫⁻ u in Ioo c 1, w u * ENNReal.ofReal (quantileFn F u - quantileFn F c) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
        have hku : Measurable (k u) := hk.comp (measurable_const.prodMk measurable_id)
        rw [lintegral_mul_const _ hku, mul_comm]
        congr 1
        rw [← hF.lsMeasure_Ico (by norm_num) hu.1.le hu.2,
          ← lintegral_indicator_one measurableSet_Ico]
        refine lintegral_congr fun v => ?_
        by_cases h : c ≤ v ∧ v < u
        · simp [hkdef, h]
        · simp [hkdef, h]

include hF in
/-- Left half: `∫_{(-∞,1/2)} σ dQ ≤ ∫_0^{1/2} u^{-1/2} (Q(1/2) - Q(u)) du`. -/
theorem lintegral_Iio_sdWeight_le :
    ∫⁻ v, (Iio (1 / 2 : ℝ)).indicator sdWeight v ∂(lsMeasure F) ≤
      ∫⁻ u in Ioo 0 (1 / 2), ENNReal.ofReal (1 / √u) *
        ENNReal.ofReal (quantileFn F (1 / 2) - quantileFn F u) := by
  set c : ℝ := 1 / 2 with hc
  set k : ℝ → ℝ → ℝ≥0∞ := fun u v => if u ≤ v ∧ v < c then 1 else 0 with hkdef
  set w : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (1 / √u) with hwdef
  have hk : Measurable (Function.uncurry k) :=
    Measurable.ite ((measurableSet_le measurable_fst measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_const)) measurable_const measurable_const
  have hw : Measurable w := (measurable_const.div continuous_sqrt.measurable).ennreal_ofReal
  have hpt : ∀ v, (Iio c).indicator sdWeight v ≤ ∫⁻ u in Ioo 0 c, k u v * w u := by
    intro v
    by_cases hv : v < c
    · rw [indicator_of_mem (show v ∈ Iio c from hv)]
      rcases le_or_gt v 0 with hv0 | hv0
      · have : sdWeight v = 0 := by
          rw [sdWeight, ENNReal.ofReal_eq_zero]
          rw [sqrt_eq_zero'.mpr (by nlinarith)]
        rw [this]; exact zero_le
      · calc sdWeight v ≤ ENNReal.ofReal √v := by
              refine ENNReal.ofReal_le_ofReal (sqrt_le_sqrt ?_)
              nlinarith
          _ = ENNReal.ofReal (1 / √v) * volume (Ioo 0 v) := by
              rw [Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              field_simp
              rw [sq_sqrt hv0.le]
          _ = ∫⁻ _u in Ioo 0 v, ENNReal.ofReal (1 / √v) := by rw [setLIntegral_const, mul_comm]
          _ ≤ ∫⁻ u in Ioo 0 v, w u := by
              refine setLIntegral_mono hw fun u hu => ENNReal.ofReal_le_ofReal ?_
              exact one_div_le_one_div_of_le (sqrt_pos.mpr hu.1) (sqrt_le_sqrt hu.2.le)
          _ = ∫⁻ u in Ioo 0 c, (Ioo 0 v).indicator w u := by
              rw [setLIntegral_indicator measurableSet_Ioo, inter_eq_left.mpr
                (Ioo_subset_Ioo_right hv.le)]
          _ ≤ ∫⁻ u in Ioo 0 c, k u v * w u := lintegral_mono fun u => by
              by_cases hu : u ∈ Ioo 0 v
              · rw [indicator_of_mem hu]
                simp [hkdef, hv, hu.2.le]
              · rw [indicator_of_notMem hu]; exact zero_le
    · rw [indicator_of_notMem (show v ∉ Iio c from hv)]; exact zero_le
  calc ∫⁻ v, (Iio c).indicator sdWeight v ∂(lsMeasure F)
      ≤ ∫⁻ v, (∫⁻ u in Ioo 0 c, k u v * w u) ∂(lsMeasure F) := lintegral_mono hpt
    _ = ∫⁻ u in Ioo 0 c, ∫⁻ v, k u v * w u ∂(lsMeasure F) := by
        refine lintegral_lintegral_swap ?_
        exact ((hk.comp measurable_swap).mul (hw.comp measurable_snd)).aemeasurable
    _ = ∫⁻ u in Ioo 0 c, w u * ENNReal.ofReal (quantileFn F c - quantileFn F u) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
        have hku : Measurable (k u) := hk.comp (measurable_const.prodMk measurable_id)
        rw [lintegral_mul_const _ hku, mul_comm]
        congr 1
        rw [← hF.lsMeasure_Ico hu.1 hu.2.le (by norm_num),
          ← lintegral_indicator_one measurableSet_Ico]
        refine lintegral_congr fun v => ?_
        by_cases h : u ≤ v ∧ v < c
        · simp [hkdef, h]
        · simp [hkdef, h]

/-! ### Step B and the conclusion -/

/-- `s²/L(s)^{1+δ} ≤ 2^{1+δ} (-log v)^{-(1+δ)}/v` for `s = v^{-1/2}`, `0 < v < 1`. -/
theorem sq_div_log_rpow_le {δ v : ℝ} (hδ : 0 < δ) (hv0 : 0 < v) (hv1 : v < 1) :
    (1 / √v) ^ 2 / log (1 + 1 / √v) ^ (1 + δ) ≤ 2 ^ (1 + δ) * ((-log v) ^ (-(1 + δ)) / v) := by
  have hsv : 0 < √v := sqrt_pos.mpr hv0
  have hlv : 0 < -log v := neg_pos.mpr (log_neg hv0 hv1)
  have hL : -log v / 2 ≤ log (1 + 1 / √v) := by
    have h1 : log (1 / √v) = -log v / 2 := by
      rw [one_div, log_inv, log_sqrt hv0.le]; ring
    rw [← h1]
    exact log_le_log (by positivity) (by linarith)
  have hLpos : 0 < -log v / 2 := by positivity
  have hpow : (-log v / 2) ^ (1 + δ) ≤ log (1 + 1 / √v) ^ (1 + δ) :=
    rpow_le_rpow hLpos.le hL (by linarith)
  have hp0 : 0 < (-log v / 2) ^ (1 + δ) := rpow_pos_of_pos hLpos _
  rw [div_pow, one_pow, sq_sqrt hv0.le]
  calc 1 / v / log (1 + 1 / √v) ^ (1 + δ) ≤ 1 / v / (-log v / 2) ^ (1 + δ) :=
        div_le_div_of_nonneg_left (by positivity) hp0 hpow
    _ = 2 ^ (1 + δ) * ((-log v) ^ (-(1 + δ)) / v) := by
        rw [div_rpow hlv.le (by norm_num), rpow_neg hlv.le]
        field_simp

/-- The pointwise bound used for both halves. -/
theorem mul_inv_sqrt_le {δ s₀ t v : ℝ} (hδ : 0 < δ) (hs₀0 : 0 ≤ s₀)
    (hs₀ : ∀ s, s₀ ≤ s → log (1 + s) ^ (1 + δ) ≤ √s) (ht : 0 ≤ t) (hv0 : 0 < v) (hv1 : v < 1) :
    t * (1 / √v) ≤ 2 ^ (1 + δ) * (t ^ 2 * log (1 + t) ^ (1 + δ)) +
      2 ^ (1 + δ) * ((-log v) ^ (-(1 + δ)) / v) + s₀ * t := by
  have hs : 1 ≤ 1 / √v := by
    rw [le_div_iff₀ (sqrt_pos.mpr hv0), one_mul]
    exact sqrt_le_one.mpr hv1.le
  have := mul_le_log_young hδ hs₀0 hs₀ ht hs
  linarith [sq_div_log_rpow_le hδ hv0 hv1]

include hF in
/-- **Hoeffding (1973), (A2)**: if `∫_0^1 Q² [log(1 + |Q|)]^{1+δ} < ∞` for some `δ > 0`, then
condition (1) holds. -/
theorem lintegral_sdWeight_lt_top_of_log_moment {δ : ℝ} (hδ : 0 < δ)
    (h : ∫⁻ u in Ioo 0 1, ENNReal.ofReal
      (quantileFn F u ^ 2 * log (1 + |quantileFn F u|) ^ (1 + δ)) < ∞) :
    ∫⁻ v, sdWeight v ∂(lsMeasure F) < ∞ := by
  set Q := quantileFn F with hQdef
  set c : ℝ := 1 / 2 with hc
  have hQm : Measurable Q := hF.measurable_quantileFn
  set H : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (Q u ^ 2 * log (1 + |Q u|) ^ (1 + δ)) with hHdef
  have hHm : Measurable H := ((hQm.pow_const 2).mul
    ((measurable_const.add (continuous_abs.measurable.comp hQm)).log.pow_const _)).ennreal_ofReal
  obtain ⟨s₀, hs₀2, hs₀⟩ := exists_log_rpow_le_sqrt hδ
  have hs₀0 : 0 ≤ s₀ := by linarith
  have h2 : (0 : ℝ) < 2 ^ (1 + δ) := rpow_pos_of_pos (by norm_num) _
  -- `∫ |Q| < ∞`
  have hL2 : 0 < log 2 := log_pos (by norm_num)
  have hA : ∫⁻ u in Ioo 0 1, ENNReal.ofReal |Q u| < ∞ := by
    have hpt : ∀ u, ENNReal.ofReal |Q u| ≤
        1 + ENNReal.ofReal (1 / log 2 ^ (1 + δ)) * H u := by
      intro u
      rw [hHdef, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one (mul_nonneg (by positivity)
          (mul_nonneg (sq_nonneg _) (rpow_nonneg (log_nonneg (by linarith [abs_nonneg (Q u)])) _)))]
      refine ENNReal.ofReal_le_ofReal ?_
      set t := |Q u|
      have ht : 0 ≤ t := abs_nonneg _
      rcases le_or_gt t 1 with h1 | h1
      · nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / log 2 ^ (1 + δ))
          (mul_nonneg (sq_nonneg (Q u)) (rpow_nonneg (log_nonneg (by linarith : (1 : ℝ) ≤ 1 + t))
            (1 + δ)))]
      · have hLt : log 2 ≤ log (1 + t) := log_le_log (by norm_num) (by linarith)
        have hratio : 1 ≤ (log (1 + t) / log 2) ^ (1 + δ) :=
          one_le_rpow ((one_le_div hL2).mpr hLt) (by linarith)
        have hsq : Q u ^ 2 = t ^ 2 := (sq_abs _).symm
        rw [hsq]
        have : t ≤ t ^ 2 * (log (1 + t) / log 2) ^ (1 + δ) := by nlinarith
        rw [div_rpow (log_nonneg (by linarith)) hL2.le] at this
        have e : t ^ 2 * (log (1 + t) ^ (1 + δ) / log 2 ^ (1 + δ)) =
            1 / log 2 ^ (1 + δ) * (t ^ 2 * log (1 + t) ^ (1 + δ)) := by ring
        linarith
    calc ∫⁻ u in Ioo 0 1, ENNReal.ofReal |Q u|
        ≤ ∫⁻ u in Ioo 0 1, (1 + ENNReal.ofReal (1 / log 2 ^ (1 + δ)) * H u) := lintegral_mono hpt
      _ = volume (Ioo (0 : ℝ) 1) + ENNReal.ofReal (1 / log 2 ^ (1 + δ)) *
            ∫⁻ u in Ioo 0 1, H u := by
          rw [lintegral_add_left measurable_const, lintegral_const_mul _ hHm, setLIntegral_const,
            one_mul]
      _ < ∞ := ENNReal.add_lt_top.mpr ⟨measure_Ioo_lt_top,
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top h⟩
  -- Step B: `∫ |Q| w < ∞` on each half
  set G : ℝ → ℝ≥0∞ := fun v => ENNReal.ofReal ((-log v) ^ (-(1 + δ)) / v) with hGdef
  have hG : ∫⁻ v in Ioo 0 c, G v < ∞ :=
    lintegral_ofReal_lt_top_of_integrableOn
      ((integrableOn_inv_mul_neg_log_rpow hδ).mono_set Ioo_subset_Ioc_self)
  have hHc : ∀ s : Set ℝ, s ⊆ Ioo 0 1 → ∫⁻ u in s, H u < ∞ := fun s hs =>
    (lintegral_mono_set hs).trans_lt h
  have hAc : ∀ s : Set ℝ, s ⊆ Ioo 0 1 → ∫⁻ u in s, ENNReal.ofReal |Q u| < ∞ := fun s hs =>
    (lintegral_mono_set hs).trans_lt hA
  have hcomb : ∀ (s : Set ℝ) (V : ℝ → ℝ), MeasurableSet s → s ⊆ Ioo 0 1 →
      (∀ u ∈ s, 0 < V u ∧ V u < 1) → Measurable V → (∫⁻ u in s, G (V u) < ∞) →
      ∫⁻ u in s, ENNReal.ofReal (|Q u| * (1 / √(V u))) < ∞ := by
    intro s V hs hs01 hV hVm hGV
    calc ∫⁻ u in s, ENNReal.ofReal (|Q u| * (1 / √(V u)))
        ≤ ∫⁻ u in s, (ENNReal.ofReal (2 ^ (1 + δ)) * H u + ENNReal.ofReal (2 ^ (1 + δ)) * G (V u) +
            ENNReal.ofReal s₀ * ENNReal.ofReal |Q u|) := by
          refine setLIntegral_mono' hs fun u hu => ?_
          obtain ⟨hv0, hv1⟩ := hV u hu
          have hb := mul_inv_sqrt_le hδ hs₀0 hs₀ (abs_nonneg (Q u)) hv0 hv1
          rw [sq_abs] at hb
          have n1 : 0 ≤ 2 ^ (1 + δ) * (Q u ^ 2 * log (1 + |Q u|) ^ (1 + δ)) :=
            mul_nonneg h2.le (mul_nonneg (sq_nonneg _)
              (rpow_nonneg (log_nonneg (by linarith [abs_nonneg (Q u)])) _))
          have n2 : 0 ≤ 2 ^ (1 + δ) * ((-log (V u)) ^ (-(1 + δ)) / V u) :=
            mul_nonneg h2.le (div_nonneg (rpow_nonneg (neg_nonneg.mpr
              (log_nonpos hv0.le hv1.le)) _) hv0.le)
          rw [hHdef, hGdef]
          simp only
          rw [← ENNReal.ofReal_mul h2.le, ← ENNReal.ofReal_mul h2.le, ← ENNReal.ofReal_mul hs₀0,
            ← ENNReal.ofReal_add n1 n2,
            ← ENNReal.ofReal_add (add_nonneg n1 n2) (mul_nonneg hs₀0 (abs_nonneg _))]
          exact ENNReal.ofReal_le_ofReal hb
      _ < ∞ := by
          have hGm : Measurable fun u => G (V u) :=
            ((((measurable_log.comp hVm).neg).pow_const _).div hVm).ennreal_ofReal
          have hAm : Measurable fun u => ENNReal.ofReal |Q u| :=
            (continuous_abs.measurable.comp hQm).ennreal_ofReal
          have hf1 : Measurable fun u => ENNReal.ofReal (2 ^ (1 + δ)) * H u +
              ENNReal.ofReal (2 ^ (1 + δ)) * G (V u) := (hHm.const_mul _).add (hGm.const_mul _)
          rw [lintegral_add_left hf1,
            lintegral_add_left (hHm.const_mul _), lintegral_const_mul _ hHm,
            lintegral_const_mul _ hGm, lintegral_const_mul _ hAm]
          exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
            ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hHc s hs01),
              ENNReal.mul_lt_top ENNReal.ofReal_lt_top hGV⟩,
            ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hAc s hs01)⟩
  have hleft := hcomb (Ioo 0 c) (fun u => u) measurableSet_Ioo (Ioo_subset_Ioo_right (by norm_num))
    (fun u hu => by
      obtain ⟨h1, h2⟩ := hu
      exact ⟨h1, by norm_num [hc] at h2 ⊢; linarith⟩) measurable_id hG
  have hright := hcomb (Ioo c 1) (fun u => 1 - u) measurableSet_Ioo
    (Ioo_subset_Ioo_left (by norm_num)) (fun u hu => by
      obtain ⟨h1, h2⟩ := hu
      norm_num [hc] at h1 ⊢
      constructor <;> linarith)
    (measurable_const.sub measurable_id) (by rw [lintegral_Ioo_reflect G]; exact hG)
  -- the weights themselves
  have hw0 : ∫⁻ u in Ioo 0 c, ENNReal.ofReal (1 / √u) < ∞ :=
    lintegral_ofReal_lt_top_of_integrableOn (integrableOn_inv_sqrt.mono_set Ioo_subset_Ioc_self)
  have hw1 : ∫⁻ u in Ioo c 1, ENNReal.ofReal (1 / √(1 - u)) < ∞ := by
    rw [lintegral_Ioo_reflect (fun v => ENNReal.ofReal (1 / √v))]; exact hw0
  -- combine the halves
  have hsplit : ∫⁻ v, sdWeight v ∂(lsMeasure F) =
      ∫⁻ v, (Iio c).indicator sdWeight v ∂(lsMeasure F) +
        ∫⁻ v, (Ici c).indicator sdWeight v ∂(lsMeasure F) := by
    rw [lintegral_indicator measurableSet_Iio, lintegral_indicator measurableSet_Ici,
      ← compl_Iio, lintegral_add_compl _ measurableSet_Iio]
  have hbound : ∀ (s : Set ℝ) (W : ℝ → ℝ), MeasurableSet s → Measurable W →
      (∀ u ∈ s, 0 ≤ W u) →
      ∫⁻ u in s, ENNReal.ofReal (W u) * ENNReal.ofReal |Q u - Q c| ≤
        (∫⁻ u in s, ENNReal.ofReal (|Q u| * W u)) + ENNReal.ofReal |Q c| *
          ∫⁻ u in s, ENNReal.ofReal (W u) := by
    intro s W hs hWm hW
    calc ∫⁻ u in s, ENNReal.ofReal (W u) * ENNReal.ofReal |Q u - Q c|
        ≤ ∫⁻ u in s, (ENNReal.ofReal (|Q u| * W u) + ENNReal.ofReal |Q c| * ENNReal.ofReal (W u)) := by
          refine setLIntegral_mono' hs fun u hu => ?_
          rw [← ENNReal.ofReal_mul (hW u hu), ← ENNReal.ofReal_mul (abs_nonneg _),
            ← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) (hW u hu))
              (mul_nonneg (abs_nonneg _) (hW u hu))]
          refine ENNReal.ofReal_le_ofReal ?_
          calc W u * |Q u - Q c| ≤ W u * (|Q u| + |Q c|) :=
                mul_le_mul_of_nonneg_left (abs_sub _ _) (hW u hu)
            _ = |Q u| * W u + |Q c| * W u := by ring
      _ = _ := by
          have hm1 : Measurable fun u => ENNReal.ofReal (|Q u| * W u) :=
            ((continuous_abs.measurable.comp hQm).mul hWm).ennreal_ofReal
          rw [lintegral_add_left hm1,
            lintegral_const_mul _ hWm.ennreal_ofReal]
  rw [hsplit]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · refine (lintegral_Iio_sdWeight_le hF).trans_lt ?_
    refine (lintegral_mono fun u => ?_).trans_lt
      ((hbound (Ioo 0 c) (fun u => 1 / √u) measurableSet_Ioo
        (measurable_const.div continuous_sqrt.measurable) fun u _ => by positivity).trans_lt
        (ENNReal.add_lt_top.mpr ⟨hleft, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw0⟩))
    gcongr
    exact (le_abs_self _).trans_eq (abs_sub_comm _ _)
  · refine (lintegral_Ici_sdWeight_le hF).trans_lt ?_
    refine (lintegral_mono fun u => ?_).trans_lt
      ((hbound (Ioo c 1) (fun u => 1 / √(1 - u)) measurableSet_Ioo
        (measurable_const.div (continuous_sqrt.measurable.comp (measurable_const.sub measurable_id)))
        fun u _ => by positivity).trans_lt
        (ENNReal.add_lt_top.mpr ⟨hright, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw1⟩))
    gcongr
    exact le_abs_self _

end QuantileProcess.QuantileL1
