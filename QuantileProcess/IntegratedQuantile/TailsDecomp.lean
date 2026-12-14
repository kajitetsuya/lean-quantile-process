/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.TailsDefs
import QuantileProcess.IntegratedQuantile.Kernel
import QuantileProcess.Core.Empirical.Cdf
import QuantileProcess.Core.Spaces.Primitive
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Well-definedness, the exact decomposition, and the endpoint

For a probability law `μ` on `ℝ` with cdf `F = cdf μ`, quantile `Q`, survival function
`F̄ = 1 - F` and `K = intSurvivalFn F`, and for data `x : ℕ → ℝ`:

* layer-cake formulas for a quantile: `∫_0^u Q = ∫_0^∞ (u - F)₊ - ∫_{-∞}^0 (u ∧ F)` and
  `∫_0^1 (1 - v) |Q(v)| dv = ∫_{-∞}^0 (F - F²/2) + ½ ∫_0^∞ F̄²` (in `[0, ∞]`);
* well-definedness: if `E[X₋] = ∞` then `Q ∉ L¹(0, u]` for every `u ∈ (0, 1]`; if `E[X₋] < ∞`
  then `Q ∈ L¹(0, u]` for `u < 1`, and `∫_0^· Q ∈ L¹(0, 1)` iff `∫_0^∞ F̄² < ∞`; under (W),
  `(1 - v) Q(v)` is integrable on `(0, 1)` (`integrableOn_one_sub_mul_quantileFn`);
* the exact decomposition of the integrated quantile process `W_n = √n (GL_n - GL)`
  (`iqProc_decomposition`): for `n ≥ 1` and `u ∈ [0, 1)`,
  `W_n(u) = -∫_{-∞}^0 𝔽_n 1{F < u} - ∫_0^∞ 𝔽_n 1{F < u} + R_n(u)`, with the remainder
  `R_n(u) = √n ∫ r(u; F_n(t), F(t)) dt ≥ 0` (`remainderProc`) and
  `∫_0^1 R_n = (2√n)⁻¹ ∫ 𝔽_n²`;
* the endpoint identity (`integral_iqProc`): under (W),
  `∫_0^1 W_n = n^{-1/2} ∑_{i<n} (K(x_i) - ∫ K dμ) + ∫_0^1 R_n`, with `K ∈ L¹(μ)`.

All statements about the processes are deterministic in the data `x`.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

/-! ### Layer-cake formulas for a quantile -/

section Layer

variable {G : ℝ → ℝ}

/-- The Galois connection between `G` and its left quantile on `(0, 1)`. -/
def QGalois (G : ℝ → ℝ) : Prop := ∀ v ∈ Ioo (0 : ℝ) 1, ∀ x, quantileFn G v ≤ x ↔ v ≤ G x

theorem abs_eq_max_add_max (a : ℝ) : |a| = max a 0 + max (-a) 0 := by
  rcases le_total a 0 with h | h
  · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring

/-- Weighted layer formula for the positive part:
`∫ w(v) Q(v)₊ dμ(v) = ∫_0^∞ ∫_{v > G(x)} w dμ dx`. -/
theorem lintegral_mul_quantile_pos (hGm : Measurable G) (hGC : QGalois G) (μ : Measure ℝ)
    [SFinite μ] (hμ : ∀ᵐ v ∂μ, v ∈ Ioo (0 : ℝ) 1) {w : ℝ → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ v, w v * ENNReal.ofReal (max (quantileFn G v) 0) ∂μ =
      ∫⁻ x in Ioi 0, ∫⁻ v in Ioi (G x), w v ∂μ := by
  set f : ℝ → ℝ → ℝ≥0∞ := fun v x => {p : ℝ × ℝ | G p.2 < p.1}.indicator (fun p => w p.1) (v, x)
    with hf
  have hfm : Measurable (Function.uncurry f) := by
    have : Function.uncurry f = {p : ℝ × ℝ | G p.2 < p.1}.indicator (fun p => w p.1) := by
      funext p; rfl
    rw [this]
    exact (hw.comp measurable_fst).indicator
      (measurableSet_lt (hGm.comp measurable_snd) measurable_fst)
  have h1 : ∀ᵐ v ∂μ, w v * ENNReal.ofReal (max (quantileFn G v) 0) = ∫⁻ x in Ioi 0, f v x := by
    filter_upwards [hμ] with v hv
    have : (fun x => f v x) = fun x => w v * (Iio (quantileFn G v)).indicator 1 x := by
      funext x
      have hx : G x < v ↔ x < quantileFn G v := by rw [← not_le, ← not_le, hGC v hv]
      by_cases h : G x < v
      · simp [hf, Set.indicator_apply, h, hx.mp h]
      · simp [hf, Set.indicator_apply, h, mt hx.mpr h]
    rw [this, lintegral_const_mul _ (measurable_one.indicator measurableSet_Iio),
      lintegral_indicator_one measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
      Iio_inter_Ioi, Real.volume_Ioo, sub_zero, ← ofReal_max_sub]
  calc ∫⁻ v, w v * ENNReal.ofReal (max (quantileFn G v) 0) ∂μ
      = ∫⁻ v, (∫⁻ x in Ioi 0, f v x) ∂μ := lintegral_congr_ae h1
    _ = ∫⁻ x in Ioi 0, ∫⁻ v, f v x ∂μ := lintegral_lintegral_swap hfm.aemeasurable
    _ = ∫⁻ x in Ioi 0, ∫⁻ v in Ioi (G x), w v ∂μ := by
        refine lintegral_congr fun x => ?_
        have : (fun v => f v x) = (Ioi (G x)).indicator w := by
          funext v
          by_cases h : G x < v <;> simp [hf, Set.indicator_apply, h]
        rw [this, lintegral_indicator measurableSet_Ioi]

/-- Weighted layer formula for the negative part:
`∫ w(v) Q(v)₋ dμ(v) = ∫_{-∞}^0 ∫_{v ≤ G(x)} w dμ dx`. -/
theorem lintegral_mul_quantile_neg (hGm : Measurable G) (hGC : QGalois G) (μ : Measure ℝ)
    [SFinite μ] (hμ : ∀ᵐ v ∂μ, v ∈ Ioo (0 : ℝ) 1) {w : ℝ → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ v, w v * ENNReal.ofReal (max (-quantileFn G v) 0) ∂μ =
      ∫⁻ x in Iic 0, ∫⁻ v in Iic (G x), w v ∂μ := by
  set f : ℝ → ℝ → ℝ≥0∞ := fun v x => {p : ℝ × ℝ | p.1 ≤ G p.2}.indicator (fun p => w p.1) (v, x)
    with hf
  have hfm : Measurable (Function.uncurry f) := by
    have : Function.uncurry f = {p : ℝ × ℝ | p.1 ≤ G p.2}.indicator (fun p => w p.1) := by
      funext p; rfl
    rw [this]
    exact (hw.comp measurable_fst).indicator
      (measurableSet_le measurable_fst (hGm.comp measurable_snd))
  have h1 : ∀ᵐ v ∂μ, w v * ENNReal.ofReal (max (-quantileFn G v) 0) =
      ∫⁻ x in Iic 0, f v x := by
    filter_upwards [hμ] with v hv
    have : (fun x => f v x) = fun x => w v * (Ici (quantileFn G v)).indicator 1 x := by
      funext x
      by_cases h : v ≤ G x
      · simp [hf, Set.indicator_apply, h, (hGC v hv x).mpr h]
      · simp [hf, Set.indicator_apply, h, mt (hGC v hv x).mp h]
    rw [this, lintegral_const_mul _ (measurable_one.indicator measurableSet_Ici),
      lintegral_indicator_one measurableSet_Ici, Measure.restrict_apply measurableSet_Ici,
      Ici_inter_Iic, Real.volume_Icc, zero_sub, ← ofReal_max_sub]
  calc ∫⁻ v, w v * ENNReal.ofReal (max (-quantileFn G v) 0) ∂μ
      = ∫⁻ v, (∫⁻ x in Iic 0, f v x) ∂μ := lintegral_congr_ae h1
    _ = ∫⁻ x in Iic 0, ∫⁻ v, f v x ∂μ := lintegral_lintegral_swap hfm.aemeasurable
    _ = ∫⁻ x in Iic 0, ∫⁻ v in Iic (G x), w v ∂μ := by
        refine lintegral_congr fun x => ?_
        have : (fun v => f v x) = (Iic (G x)).indicator w := by
          funext v
          by_cases h : v ≤ G x <;> simp [hf, Set.indicator_apply, h]
        rw [this, lintegral_indicator measurableSet_Iic]

theorem volume_Ioi_inter_Ioo {b u : ℝ} (hb : 0 ≤ b) :
    volume (Ioi b ∩ Ioo 0 u) = ENNReal.ofReal (u - b) := by
  have : Ioi b ∩ Ioo 0 u = Ioo b u := by
    ext x
    simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, hb.trans_lt h1, h3⟩
  rw [this, Real.volume_Ioo]

theorem volume_Iic_inter_Ioo (b u : ℝ) :
    volume (Iic b ∩ Ioo 0 u) = ENNReal.ofReal (min u b) := by
  refine le_antisymm ?_ ?_
  · calc volume (Iic b ∩ Ioo 0 u) ≤ volume (Icc 0 (min u b)) := by
          refine measure_mono fun x hx => ?_
          exact ⟨hx.2.1.le, le_min hx.2.2.le hx.1⟩
      _ = ENNReal.ofReal (min u b) := by rw [Real.volume_Icc, sub_zero]
  · calc ENNReal.ofReal (min u b) = volume (Ioo 0 (min u b)) := by
          rw [Real.volume_Ioo, sub_zero]
      _ ≤ volume (Iic b ∩ Ioo 0 u) := by
          refine measure_mono fun x hx => ?_
          exact ⟨hx.2.le.trans (min_le_right _ _), hx.1, hx.2.trans_le (min_le_left _ _)⟩

/-- `∫_0^u Q₊ = ∫_0^∞ (u - G)₊`. -/
theorem lintegral_quantile_pos (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x) (hGC : QGalois G)
    {u : ℝ} (hu1 : u ≤ 1) :
    ∫⁻ v in Ioo 0 u, ENNReal.ofReal (max (quantileFn G v) 0) =
      ∫⁻ x in Ioi 0, ENNReal.ofReal (max (u - G x) 0) := by
  have hμ : ∀ᵐ v ∂(volume.restrict (Ioo (0 : ℝ) u)), v ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    exact ⟨hv.1, hv.2.trans_le hu1⟩
  have h := lintegral_mul_quantile_pos hGm hGC _ hμ measurable_const (w := fun _ => 1)
  simp only [one_mul] at h
  rw [h]
  refine lintegral_congr fun x => ?_
  rw [setLIntegral_one, Measure.restrict_apply measurableSet_Ioi, volume_Ioi_inter_Ioo (hG0 x),
    ← ofReal_max_sub]

/-- `∫_0^u Q₋ = ∫_{-∞}^0 (u ∧ G)`. -/
theorem lintegral_quantile_neg (hGm : Measurable G) (hGC : QGalois G) {u : ℝ} (hu1 : u ≤ 1) :
    ∫⁻ v in Ioo 0 u, ENNReal.ofReal (max (-quantileFn G v) 0) =
      ∫⁻ x in Iic 0, ENNReal.ofReal (min u (G x)) := by
  have hμ : ∀ᵐ v ∂(volume.restrict (Ioo (0 : ℝ) u)), v ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    exact ⟨hv.1, hv.2.trans_le hu1⟩
  have h := lintegral_mul_quantile_neg hGm hGC _ hμ measurable_const (w := fun _ => 1)
  simp only [one_mul] at h
  rw [h]
  refine lintegral_congr fun x => ?_
  rw [setLIntegral_one, Measure.restrict_apply measurableSet_Iic,
    volume_Iic_inter_Ioo]

/-- `∫_b^1 (1 - v) dv = (1 - b)² / 2` as a lintegral. -/
theorem lintegral_one_sub_Ioi {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ∫⁻ v in Ioi b, ENNReal.ofReal (1 - v) ∂(volume.restrict (Ioo 0 1)) =
      ENNReal.ofReal ((1 - b) ^ 2 / 2) := by
  have hset : Ioi b ∩ Ioo 0 1 = Ioo b 1 := by
    ext x
    simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, hb0.trans_lt h1, h3⟩
  rw [Measure.restrict_restrict measurableSet_Ioi, hset]
  have hc : IntegrableOn (fun v : ℝ => 1 - v) (Ioo b 1) :=
    (continuous_const.sub continuous_id).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hc
    (ae_restrict_of_forall_mem measurableSet_Ioo fun v hv => by
      simp only [Pi.zero_apply]; linarith [hv.2]),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb1,
    intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  congr 1
  ring

/-- `∫_0^b (1 - v) dv = b - b² / 2` as a lintegral. -/
theorem lintegral_one_sub_Iic {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ∫⁻ v in Iic b, ENNReal.ofReal (1 - v) ∂(volume.restrict (Ioo 0 1)) =
      ENNReal.ofReal (b - b ^ 2 / 2) := by
  rw [Measure.restrict_restrict measurableSet_Iic]
  have hc : IntegrableOn (fun v : ℝ => 1 - v) (Ioc 0 b) :=
    (continuous_const.sub continuous_id).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hval : ∫⁻ v in Ioc 0 b, ENNReal.ofReal (1 - v) = ENNReal.ofReal (b - b ^ 2 / 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hc
      (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv => by
        simp only [Pi.zero_apply]; linarith [hv.2]),
      ← intervalIntegral.integral_of_le hb0,
      intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    congr 1
    ring
  rw [← hval]
  refine le_antisymm ?_ ?_
  · exact lintegral_mono_set fun x hx => ⟨hx.2.1, hx.1⟩
  · calc ∫⁻ v in Ioc 0 b, ENNReal.ofReal (1 - v)
        = ∫⁻ v in Ioo 0 b, ENNReal.ofReal (1 - v) := setLIntegral_congr Ioo_ae_eq_Ioc.symm
      _ ≤ ∫⁻ v in Iic b ∩ Ioo 0 1, ENNReal.ofReal (1 - v) :=
          lintegral_mono_set fun x hx => ⟨hx.2.le, hx.1, hx.2.trans_le hb1⟩

/-- The triangle swap `∫_0^1 ∫_0^u g(v) dv du = ∫_0^1 (1 - v) g(v) dv`. -/
theorem lintegral_triangle {g : ℝ → ℝ≥0∞} (hg : AEMeasurable g (volume.restrict (Ioo 0 1))) :
    ∫⁻ u in Ioo 0 1, ∫⁻ v in Ioo 0 u, g v =
      ∫⁻ v in Ioo 0 1, ENNReal.ofReal (1 - v) * g v := by
  set f : ℝ → ℝ → ℝ≥0∞ := fun u v => {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p => g p.2) (u, v)
    with hf
  have hfm : AEMeasurable (Function.uncurry f)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    have : Function.uncurry f = {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p => g p.2) := by
      funext p; rfl
    rw [this]
    exact hg.comp_snd.indicator (measurableSet_lt measurable_snd measurable_fst)
  have h1 : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ∫⁻ v in Ioo 0 u, g v = ∫⁻ v in Ioo 0 1, f u v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have : (fun v => f u v) = (Iio u).indicator g := by
      funext v
      by_cases h : v < u <;> simp [hf, Set.indicator_apply, h]
    rw [this, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    congr 2
    ext v
    simp only [mem_inter_iff, mem_Iio, mem_Ioo]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hu.2⟩
    · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
  have h2 : ∀ᵐ v ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ∫⁻ u in Ioo 0 1, f u v = ENNReal.ofReal (1 - v) * g v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have : (fun u => f u v) = (Ioi v).indicator fun _ => g v := by
      funext u
      by_cases h : v < u <;> simp [hf, Set.indicator_apply, h]
    rw [this, lintegral_indicator measurableSet_Ioi, setLIntegral_const,
      Measure.restrict_apply measurableSet_Ioi, volume_Ioi_inter_Ioo hv.1.le, mul_comm]
  rw [lintegral_congr_ae h1, lintegral_lintegral_swap hfm, lintegral_congr_ae h2]

theorem QGalois.monotoneOn (hGC : QGalois G) : MonotoneOn (quantileFn G) (Ioo 0 1) :=
  fun v hv _ hv' h => (hGC v hv _).mpr (h.trans ((hGC _ hv' _).mp le_rfl))

theorem QGalois.aemeasurable (hGC : QGalois G) :
    AEMeasurable (quantileFn G) (volume.restrict (Ioo 0 1)) :=
  aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hGC.monotoneOn

/-- `∫_0^u Q = ∫_0^u Q₊ - ∫_0^u Q₋`. -/
theorem intQuantileFn_eq_pos_sub_neg {u : ℝ} (hu0 : 0 ≤ u)
    (hQ : IntegrableOn (quantileFn G) (Ioc 0 u)) :
    intQuantileFn G u =
      (∫ v in Ioo 0 u, max (quantileFn G v) 0) - ∫ v in Ioo 0 u, max (-quantileFn G v) 0 := by
  have hQ' : IntegrableOn (quantileFn G) (Ioo 0 u) := hQ.mono_set Ioo_subset_Ioc_self
  rw [intQuantileFn, intervalIntegral.integral_of_le hu0, integral_Ioc_eq_integral_Ioo,
    ← integral_sub hQ'.pos_part hQ'.neg_part]
  congr 1
  funext v
  exact (max_zero_sub_max_neg_zero_eq_self _).symm

/-- The layer representation `∫_0^u Q = ∫_0^∞ (u - G)₊ - ∫_{-∞}^0 (u ∧ G)`, with both
integrals genuine. -/
theorem intQuantileFn_eq_layers (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x) (hGC : QGalois G)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hQ : IntegrableOn (quantileFn G) (Ioc 0 u)) :
    IntegrableOn (fun x => max (u - G x) 0) (Ioi 0) ∧
      IntegrableOn (fun x => min u (G x)) (Iic 0) ∧
      intQuantileFn G u = (∫ x in Ioi 0, max (u - G x) 0) - ∫ x in Iic 0, min u (G x) := by
  have hQ' : IntegrableOn (quantileFn G) (Ioo 0 u) := hQ.mono_set Ioo_subset_Ioc_self
  have hP := lintegral_quantile_pos hGm hG0 hGC hu1
  have hN := lintegral_quantile_neg hGm hGC hu1
  have hpm : Measurable fun x => max (u - G x) 0 := (measurable_const.sub hGm).max measurable_const
  have hnm : Measurable fun x => min u (G x) := measurable_const.min hGm
  have hp0 : ∀ x, 0 ≤ max (u - G x) 0 := fun x => le_max_right _ _
  have hn0 : ∀ x, 0 ≤ min u (G x) := fun x => le_min hu0 (hG0 x)
  have hPi : IntegrableOn (fun x => max (u - G x) 0) (Ioi 0) := by
    refine ⟨hpm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hp0)).mpr ?_⟩
    rw [← hP]
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun v => le_max_right _ _)).mp
      hQ'.pos_part.2
  have hNi : IntegrableOn (fun x => min u (G x)) (Iic 0) := by
    refine ⟨hnm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hn0)).mpr ?_⟩
    rw [← hN]
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun v => le_max_right _ _)).mp
      hQ'.neg_part.2
  refine ⟨hPi, hNi, ?_⟩
  rw [intQuantileFn_eq_pos_sub_neg hu0 hQ,
    integral_eq_lintegral_of_nonneg_ae (f := fun v => max (quantileFn G v) 0)
      (ae_of_all _ fun v => le_max_right _ _) hQ'.pos_part.1,
    integral_eq_lintegral_of_nonneg_ae (f := fun v => max (-quantileFn G v) 0)
      (ae_of_all _ fun v => le_max_right _ _) hQ'.neg_part.1,
    integral_eq_lintegral_of_nonneg_ae (f := fun x => max (u - G x) 0)
      (ae_of_all _ hp0) hpm.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (f := fun x => min u (G x))
      (ae_of_all _ hn0) hnm.aestronglyMeasurable, hP, hN]

/-- `∫_{-∞}^0 G = ∫_0^1 Q₋`. -/
theorem lintegral_Iic_eq_lintegral_quantile_neg (hGm : Measurable G) (hG1 : ∀ x, G x ≤ 1)
    (hGC : QGalois G) :
    ∫⁻ x in Iic 0, ENNReal.ofReal (G x) =
      ∫⁻ v in Ioo 0 1, ENNReal.ofReal (max (-quantileFn G v) 0) := by
  rw [lintegral_quantile_neg hGm hGC le_rfl]
  refine lintegral_congr fun x => ?_
  rw [min_eq_right (hG1 x)]

/-- If `Q₋` is integrable on `(0, 1)`, then `Q` is integrable on `(0, u]` for `u < 1`. -/
theorem integrableOn_quantile_of_neg (hGC : QGalois G)
    (hneg : IntegrableOn (fun v => max (-quantileFn G v) 0) (Ioo 0 1)) {u : ℝ} (hu1 : u < 1) :
    IntegrableOn (quantileFn G) (Ioc 0 u) := by
  rcases le_or_gt u 0 with hu0 | hu0
  · rw [Ioc_eq_empty (not_lt.mpr hu0)]; exact integrableOn_empty
  have hsub : Ioc 0 u ⊆ Ioo 0 1 := fun v hv => ⟨hv.1, hv.2.trans_lt hu1⟩
  have hneg' : IntegrableOn (fun v => max (-quantileFn G v) 0) (Ioc 0 u) := hneg.mono_set hsub
  refine Integrable.mono' (hneg'.add (integrableOn_const (C := max (quantileFn G u) 0)
    measure_Ioc_lt_top.ne)) ?_ ?_
  · exact (aemeasurable_restrict_of_monotoneOn measurableSet_Ioc
      (hGC.monotoneOn.mono hsub)).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioc fun v hv => ?_
    have h1 : quantileFn G v ≤ quantileFn G u := hGC.monotoneOn (hsub hv) ⟨hu0, hu1⟩ hv.2
    have h2 : max (quantileFn G v) 0 ≤ max (quantileFn G u) 0 := max_le_max h1 le_rfl
    rw [Real.norm_eq_abs, abs_eq_max_add_max, Pi.add_apply]
    linarith

/-- The identity `∫_0^1 (1 - v) |Q(v)| dv = ∫_{-∞}^0 (G - G²/2) + ∫_0^∞ (1 - G)² / 2`, in
`[0, ∞]`. -/
theorem lintegral_one_sub_mul_abs_quantile (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x)
    (hG1 : ∀ x, G x ≤ 1) (hGC : QGalois G) :
    ∫⁻ v in Ioo 0 1, ENNReal.ofReal ((1 - v) * |quantileFn G v|) =
      (∫⁻ x in Iic 0, ENNReal.ofReal (G x - G x ^ 2 / 2)) +
        ∫⁻ x in Ioi 0, ENNReal.ofReal ((1 - G x) ^ 2 / 2) := by
  have hμ : ∀ᵐ v ∂(volume.restrict (Ioo (0 : ℝ) 1)), v ∈ Ioo (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioo
  have hw : Measurable fun v : ℝ => ENNReal.ofReal (1 - v) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_id)
  have hP := lintegral_mul_quantile_pos hGm hGC _ hμ hw
  have hN := lintegral_mul_quantile_neg hGm hGC _ hμ hw
  have hpt : ∀ᵐ v ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ENNReal.ofReal ((1 - v) * |quantileFn G v|) =
        ENNReal.ofReal (1 - v) * ENNReal.ofReal (max (quantileFn G v) 0) +
          ENNReal.ofReal (1 - v) * ENNReal.ofReal (max (-quantileFn G v) 0) := by
    filter_upwards [hμ] with v hv
    rw [abs_eq_max_add_max, ENNReal.ofReal_mul (by linarith [hv.2]),
      ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _), mul_add]
  have hae : AEMeasurable
      (fun v => ENNReal.ofReal (1 - v) * ENNReal.ofReal (max (quantileFn G v) 0))
      (volume.restrict (Ioo 0 1)) :=
    hw.aemeasurable.mul (hGC.aemeasurable.max aemeasurable_const).ennreal_ofReal
  rw [lintegral_congr_ae hpt, lintegral_add_left' hae, hP, hN, add_comm]
  have e1 : ∫⁻ x in Iic 0, ∫⁻ v in Iic (G x), ENNReal.ofReal (1 - v) ∂(volume.restrict (Ioo 0 1)) =
      ∫⁻ x in Iic 0, ENNReal.ofReal (G x - G x ^ 2 / 2) :=
    lintegral_congr fun x => lintegral_one_sub_Iic (hG0 x) (hG1 x)
  have e2 : ∫⁻ x in Ioi 0, ∫⁻ v in Ioi (G x), ENNReal.ofReal (1 - v) ∂(volume.restrict (Ioo 0 1)) =
      ∫⁻ x in Ioi 0, ENNReal.ofReal ((1 - G x) ^ 2 / 2) :=
    lintegral_congr fun x => lintegral_one_sub_Ioi (hG0 x) (hG1 x)
  rw [e1, e2]

/-- The integrated quantile is a.e.-measurable on `(0, 1)` when `Q` is integrable on each
`(0, u]`, `u < 1`. -/
theorem aemeasurable_intQuantileFn
    (hQu : ∀ u ∈ Ioo (0 : ℝ) 1, IntegrableOn (quantileFn G) (Ioc 0 u)) :
    AEMeasurable (intQuantileFn G) (volume.restrict (Ioo 0 1)) := by
  have hQo : ∀ u ∈ Ioo (0 : ℝ) 1, IntegrableOn (quantileFn G) (Ioo 0 u) :=
    fun u hu => (hQu u hu).mono_set Ioo_subset_Ioc_self
  have hmonoA : MonotoneOn (fun u => ∫ v in Ioo 0 u, max (quantileFn G v) 0) (Ioo 0 1) :=
    fun u _ u' hu' h => setIntegral_mono_set (hQo u' hu').pos_part
      (ae_of_all _ fun v => le_max_right _ _) (Ioo_subset_Ioo_right h).eventuallyLE
  have hmonoB : MonotoneOn (fun u => ∫ v in Ioo 0 u, max (-quantileFn G v) 0) (Ioo 0 1) :=
    fun u _ u' hu' h => setIntegral_mono_set (hQo u' hu').neg_part
      (ae_of_all _ fun v => le_max_right _ _) (Ioo_subset_Ioo_right h).eventuallyLE
  refine ((aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hmonoA).sub
    (aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hmonoB)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact (intQuantileFn_eq_pos_sub_neg hu.1.le (hQu u hu)).symm

/-- For a general `G` with `∫_0^1 Q₋ < ∞`: `u ↦ ∫_0^u Q` is integrable on `(0, 1)` iff
`∫_0^∞ (1 - G)² < ∞`. -/
theorem integrableOn_intQuantileFn_iff_of_neg (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x)
    (hG1 : ∀ x, G x ≤ 1) (hGC : QGalois G)
    (hneg : IntegrableOn (fun v => max (-quantileFn G v) 0) (Ioo 0 1)) :
    IntegrableOn (intQuantileFn G) (Ioo 0 1) ↔
      IntegrableOn (fun x => (1 - G x) ^ 2) (Ioi 0) := by
  have hQu : ∀ u ∈ Ioo (0 : ℝ) 1, IntegrableOn (quantileFn G) (Ioc 0 u) :=
    fun u hu => integrableOn_quantile_of_neg hGC hneg hu.2
  have hQo : ∀ u ∈ Ioo (0 : ℝ) 1, IntegrableOn (quantileFn G) (Ioo 0 u) :=
    fun u hu => (hQu u hu).mono_set Ioo_subset_Ioc_self
  have hQae : AEMeasurable (quantileFn G) (volume.restrict (Ioo 0 1)) := hGC.aemeasurable
  have hw : Measurable fun v : ℝ => ENNReal.ofReal (1 - v) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_id)
  have hNfin : ∫⁻ v in Ioo 0 1, ENNReal.ofReal (max (-quantileFn G v) 0) < ∞ :=
    hneg.lintegral_lt_top
  constructor
  · intro hH
    set c := ∫ v in Ioo 0 1, max (-quantileFn G v) 0 with hc
    have hle : ∀ u ∈ Ioo (0 : ℝ) 1, ∫⁻ v in Ioo 0 u, ENNReal.ofReal (max (quantileFn G v) 0) ≤
        ENNReal.ofReal (intQuantileFn G u + c) := by
      intro u hu
      rw [← ofReal_integral_eq_lintegral_ofReal (hQo u hu).pos_part
        (ae_of_all _ fun v => le_max_right _ _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hB : ∫ v in Ioo 0 u, max (-quantileFn G v) 0 ≤ c :=
        setIntegral_mono_set hneg (ae_of_all _ fun v => le_max_right _ _)
          (Ioo_subset_Ioo_right hu.2.le).eventuallyLE
      rw [intQuantileFn_eq_pos_sub_neg hu.1.le (hQu u hu)]
      linarith
    have hfin : ∫⁻ u in Ioo 0 1, ∫⁻ v in Ioo 0 u, ENNReal.ofReal (max (quantileFn G v) 0) < ∞ := by
      calc _ ≤ ∫⁻ u in Ioo 0 1, ENNReal.ofReal (intQuantileFn G u + c) :=
            setLIntegral_mono' measurableSet_Ioo hle
        _ < ∞ := (hH.add (integrableOn_const measure_Ioo_lt_top.ne)).lintegral_lt_top
    have e2 : ∫⁻ x in Ioi 0, ∫⁻ v in Ioi (G x), ENNReal.ofReal (1 - v)
        ∂(volume.restrict (Ioo 0 1)) = ∫⁻ x in Ioi 0, ENNReal.ofReal ((1 - G x) ^ 2 / 2) :=
      lintegral_congr fun x => lintegral_one_sub_Ioi (hG0 x) (hG1 x)
    rw [lintegral_triangle (hQae.max aemeasurable_const).ennreal_ofReal,
      lintegral_mul_quantile_pos hGm hGC _ (ae_restrict_mem measurableSet_Ioo) hw, e2] at hfin
    have hm2 : Measurable fun x => (1 - G x) ^ 2 / 2 :=
      ((measurable_const.sub hGm).pow_const 2).div_const 2
    have hI : IntegrableOn (fun x => (1 - G x) ^ 2 / 2) (Ioi 0) :=
      ⟨hm2.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x =>
        (div_nonneg (sq_nonneg _) zero_le_two : (0 : ℝ) ≤ (1 - G x) ^ 2 / 2))).mpr hfin⟩
    exact IntegrableOn.congr_fun (hI.const_mul 2) (fun x _ => by ring) measurableSet_Ioi
  · intro hF
    have hFfin : ∫⁻ x in Ioi 0, ENNReal.ofReal ((1 - G x) ^ 2 / 2) < ∞ :=
      (hF.div_const 2).lintegral_lt_top
    have hIicfin : ∫⁻ x in Iic 0, ENNReal.ofReal (G x - G x ^ 2 / 2) < ∞ := by
      calc _ ≤ ∫⁻ x in Iic 0, ENNReal.ofReal (G x) :=
            lintegral_mono fun x => ENNReal.ofReal_le_ofReal (by nlinarith [hG0 x])
        _ < ∞ := by rw [lintegral_Iic_eq_lintegral_quantile_neg hGm hG1 hGC]; exact hNfin
    refine ⟨(aemeasurable_intQuantileFn hQu).aestronglyMeasurable, ?_⟩
    change ∫⁻ u in Ioo 0 1, ‖intQuantileFn G u‖ₑ < ∞
    calc ∫⁻ u in Ioo 0 1, ‖intQuantileFn G u‖ₑ
        ≤ ∫⁻ u in Ioo 0 1, ∫⁻ v in Ioo 0 u, ENNReal.ofReal |quantileFn G v| := by
          refine setLIntegral_mono' measurableSet_Ioo fun u hu => ?_
          rw [Real.enorm_eq_ofReal_abs, ← ofReal_integral_eq_lintegral_ofReal (hQo u hu).abs
            (ae_of_all _ fun v => abs_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [intQuantileFn, intervalIntegral.integral_of_le hu.1.le,
            integral_Ioc_eq_integral_Ioo]
          exact abs_integral_le_integral_abs
      _ = ∫⁻ v in Ioo 0 1, ENNReal.ofReal (1 - v) * ENNReal.ofReal |quantileFn G v| :=
          lintegral_triangle (continuous_abs.measurable.comp_aemeasurable hQae).ennreal_ofReal
      _ = ∫⁻ v in Ioo 0 1, ENNReal.ofReal ((1 - v) * |quantileFn G v|) := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
          rw [ENNReal.ofReal_mul (by linarith [hv.2])]
      _ < ∞ := by
          rw [lintegral_one_sub_mul_abs_quantile hGm hG0 hG1 hGC]
          exact ENNReal.add_lt_top.mpr ⟨hIicfin, hFfin⟩

end Layer

/-! ### Well-definedness for the cdf of a law -/

section Cdf

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem qGalois_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] : QGalois (cdf μ) :=
  fun _ hv _ => (isCDF_cdf μ).quantile_le_iff hv

/-- Under Lebesgue measure on `(0, 1)` the negative part of the quantile has the law of `X₋`:
`∫_0^1 Q₋ = ∫ y₋ dμ(y)` in `[0, ∞]`. -/
theorem lintegral_quantile_neg_cdf :
    ∫⁻ v in Ioo 0 1, ENNReal.ofReal (max (-quantileFn (cdf μ) v) 0) =
      ∫⁻ y, ENNReal.ofReal (max (-y) 0) ∂μ := by
  have hG := isCDF_cdf μ
  have hφ : Measurable fun y : ℝ => ENNReal.ofReal (max (-y) 0) :=
    ENNReal.measurable_ofReal.comp (measurable_neg.max measurable_const)
  calc ∫⁻ v in Ioo 0 1, ENNReal.ofReal (max (-quantileFn (cdf μ) v) 0)
      = ∫⁻ v, ENNReal.ofReal (max (-quantileMk (cdf μ) v) 0) ∂unifP :=
        lintegral_congr_ae (hG.quantileFn_ae_eq_quantileMk.mono fun v hv => by simp only [hv])
    _ = ∫⁻ y, ENNReal.ofReal (max (-y) 0) ∂(unifP.map (quantileMk (cdf μ))) :=
        (lintegral_map hφ (measurable_quantileMk _)).symm
    _ = ∫⁻ y, ENNReal.ofReal (max (-y) 0) ∂μ := by rw [map_quantileMk_cdf]

/-- `Q₋ ∈ L¹(0, 1)` iff `E[X₋] < ∞`. -/
theorem integrableOn_quantile_neg_cdf_iff :
    IntegrableOn (fun v => max (-quantileFn (cdf μ) v) 0) (Ioo 0 1) ↔
      Integrable (fun y => max (-y) 0) μ := by
  have hG := isCDF_cdf μ
  have h1 : AEStronglyMeasurable (fun v => max (-quantileFn (cdf μ) v) 0)
      (volume.restrict (Ioo 0 1)) :=
    (hG.aemeasurable_quantileFn.neg.max aemeasurable_const).aestronglyMeasurable
  have h2 : AEStronglyMeasurable (fun y : ℝ => max (-y) 0) μ :=
    (measurable_neg.max measurable_const).aestronglyMeasurable
  constructor
  · intro h
    refine ⟨h2, (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun y : ℝ => le_max_right (-y) 0)).mpr ?_⟩
    rw [← lintegral_quantile_neg_cdf]
    exact (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun v => le_max_right (-quantileFn (cdf μ) v) 0)).mp h.2
  · intro h
    refine ⟨h1, (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun v => le_max_right (-quantileFn (cdf μ) v) 0)).mpr ?_⟩
    rw [lintegral_quantile_neg_cdf]
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y : ℝ => le_max_right (-y) 0)).mp h.2

/-- `∫_{-∞}^0 F = E[X₋]` in `[0, ∞]`. -/
theorem lintegral_Iic_cdf :
    ∫⁻ x in Iic 0, ENNReal.ofReal (cdf μ x) = ∫⁻ y, ENNReal.ofReal (max (-y) 0) ∂μ := by
  have hG := isCDF_cdf μ
  rw [lintegral_Iic_eq_lintegral_quantile_neg hG.mono.measurable hG.le_one (qGalois_cdf μ),
    lintegral_quantile_neg_cdf]

/-- `F` is integrable on `(-∞, c]` when `E[X₋] < ∞`. -/
theorem integrableOn_cdf_Iic (hneg : Integrable (fun y => max (-y) 0) μ) (c : ℝ) :
    IntegrableOn (cdf μ) (Iic c) := by
  have hG := isCDF_cdf μ
  have h0 : IntegrableOn (cdf μ) (Iic 0) := by
    refine ⟨hG.mono.measurable.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ hG.nonneg)).mpr ?_⟩
    rw [lintegral_Iic_cdf]
    exact hneg.lintegral_lt_top
  have h1 : IntegrableOn (cdf μ) (Icc 0 c) :=
    hG.mono.locallyIntegrable.integrableOn_isCompact isCompact_Icc
  refine (h0.union h1).mono_set fun x hx => ?_
  rcases le_total x 0 with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, hx⟩

/-- If `E[X₋] = ∞` then `∫_0^u Q₋ = ∞` for `u ∈ (0, 1]`. -/
theorem lintegral_quantile_neg_cdf_eq_top (hneg : ¬ Integrable (fun y => max (-y) 0) μ)
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    ∫⁻ v in Ioc 0 u, ENNReal.ofReal (max (-quantileFn (cdf μ) v) 0) = ∞ := by
  have hG := isCDF_cdf μ
  have htot : ∫⁻ v in Ioo 0 1, ENNReal.ofReal (max (-quantileFn (cdf μ) v) 0) = ∞ := by
    by_contra h
    exact hneg (integrableOn_quantile_neg_cdf_iff.mp
      ⟨(hG.aemeasurable_quantileFn.neg.max aemeasurable_const).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal
          (ae_of_all _ fun v => le_max_right (-quantileFn (cdf μ) v) 0)).mpr
          (lt_top_iff_ne_top.mpr h)⟩)
  rcases eq_or_lt_of_le hu.2 with h1 | h1
  · rw [h1, ← setLIntegral_congr Ioo_ae_eq_Ioc]
    exact htot
  · have hrest : ∫⁻ v in Ioo u 1, ENNReal.ofReal (max (-quantileFn (cdf μ) v) 0) ≤
        ENNReal.ofReal (max (-quantileFn (cdf μ) u) 0) * volume (Ioo u 1) := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono' measurableSet_Ioo fun v hv => ?_
      have huv : quantileFn (cdf μ) u ≤ quantileFn (cdf μ) v :=
        hG.monotoneOn_quantile ⟨hu.1, h1⟩ ⟨hu.1.trans hv.1, hv.2⟩ hv.1.le
      exact ENNReal.ofReal_le_ofReal (max_le_max (neg_le_neg huv) le_rfl)
    have hfin : ∫⁻ v in Ioo u 1, ENNReal.ofReal (max (-quantileFn (cdf μ) v) 0) < ∞ :=
      hrest.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioo_lt_top)
    have hle : ∫⁻ v in Ioo 0 1, ENNReal.ofReal (max (-quantileFn (cdf μ) v) 0) ≤
        (∫⁻ v in Ioc 0 u, ENNReal.ofReal (max (-quantileFn (cdf μ) v) 0)) +
          ∫⁻ v in Ioo u 1, ENNReal.ofReal (max (-quantileFn (cdf μ) v) 0) := by
      refine (lintegral_mono_set fun v hv => ?_).trans (lintegral_union_le _ _ _)
      rcases le_or_gt v u with h | h
      · exact Or.inl ⟨hv.1, h⟩
      · exact Or.inr ⟨h, hv.2⟩
    by_contra hne
    rw [htot] at hle
    exact absurd hle (not_le.mpr (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hne, hfin⟩))

/-- If `E[X₋] = ∞` then `Q` is not integrable on `(0, u]` for any `u ∈ (0, 1]`. -/
theorem not_integrableOn_quantile_cdf (hneg : ¬ Integrable (fun y => max (-y) 0) μ) {u : ℝ}
    (hu : u ∈ Ioc (0 : ℝ) 1) :
    ¬ IntegrableOn (quantileFn (cdf μ)) (Ioc 0 u) := by
  intro h
  have := (hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun v => le_max_right (-quantileFn (cdf μ) v) 0)).mp h.neg_part.2
  rw [lintegral_quantile_neg_cdf_eq_top hneg hu] at this
  exact lt_irrefl _ this

/-- If `E[X₋] < ∞` then `Q` is integrable on `(0, u]` for every `u < 1`, so `∫_0^u Q` is a
genuine integral for `u ∈ [0, 1)`. -/
theorem integrableOn_quantile_cdf (hneg : Integrable (fun y => max (-y) 0) μ) {u : ℝ}
    (hu1 : u < 1) :
    IntegrableOn (quantileFn (cdf μ)) (Ioc 0 u) :=
  integrableOn_quantile_of_neg (qGalois_cdf μ) (integrableOn_quantile_neg_cdf_iff.mpr hneg) hu1

/-- The identity `∫_0^1 (1 - v) |Q(v)| dv = ∫_{-∞}^0 (F - F²/2) + ½ ∫_0^∞ F̄²`, in `[0, ∞]`. -/
theorem lintegral_one_sub_mul_abs_quantile_cdf :
    ∫⁻ v in Ioo 0 1, ENNReal.ofReal ((1 - v) * |quantileFn (cdf μ) v|) =
      (∫⁻ x in Iic 0, ENNReal.ofReal (cdf μ x - cdf μ x ^ 2 / 2)) +
        ∫⁻ x in Ioi 0, ENNReal.ofReal ((1 - cdf μ x) ^ 2 / 2) :=
  have hG := isCDF_cdf μ
  lintegral_one_sub_mul_abs_quantile hG.mono.measurable hG.nonneg hG.le_one (qGalois_cdf μ)

/-- Under `E[X₋] < ∞`, `∫_0^· Q ∈ L¹(0, 1)` iff `∫_0^∞ F̄² < ∞`. -/
theorem integrableOn_intQuantileFn_cdf_iff (hneg : Integrable (fun y => max (-y) 0) μ) :
    IntegrableOn (intQuantileFn (cdf μ)) (Ioo 0 1) ↔
      IntegrableOn (fun x => (1 - cdf μ x) ^ 2) (Ioi 0) :=
  have hG := isCDF_cdf μ
  integrableOn_intQuantileFn_iff_of_neg hG.mono.measurable hG.nonneg hG.le_one (qGalois_cdf μ)
    (integrableOn_quantile_neg_cdf_iff.mpr hneg)

/-- Under (W), `(1 - v) Q(v)` is integrable on `(0, 1)`, although `Q` need not be. -/
theorem integrableOn_one_sub_mul_quantileFn (hW : CondW μ) :
    IntegrableOn (fun v => (1 - v) * quantileFn (cdf μ) v) (Ioo 0 1) := by
  have hF := isCDF_cdf μ
  have hwQ : IntegrableOn (fun v => (1 - v) * |quantileFn (cdf μ) v|) (Ioo 0 1) := by
    refine ⟨(continuous_const.sub continuous_id).aestronglyMeasurable.mul
      (continuous_abs.comp_aestronglyMeasurable hF.aemeasurable_quantileFn.aestronglyMeasurable),
      ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioo fun v hv =>
      mul_nonneg (by linarith [hv.2]) (abs_nonneg _)), lintegral_one_sub_mul_abs_quantile_cdf]
    refine ENNReal.add_lt_top.mpr ⟨?_, (hW.2.div_const 2).lintegral_lt_top⟩
    calc _ ≤ ∫⁻ x in Iic 0, ENNReal.ofReal (cdf μ x) :=
          lintegral_mono fun x => ENNReal.ofReal_le_ofReal
            (by nlinarith [sq_nonneg (cdf μ x)])
      _ < ∞ := (integrableOn_cdf_Iic hW.1 0).lintegral_lt_top
  refine hwQ.mono' ((continuous_const.sub continuous_id).aestronglyMeasurable.mul
    hF.aemeasurable_quantileFn.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [hv.2] : (0 : ℝ) ≤ 1 - v)]

end Cdf

/-! ### Deterministic ingredients of the decomposition -/

section Deterministic

theorem integrableOn_empCdf_Iic (x : ℕ → ℝ) (n : ℕ) (c : ℝ) :
    IntegrableOn (empCdf x n) (Iic c) :=
  (integrable_finsetSum _ fun i _ => integrableOn_Iic_indicator c (x i)).const_mul _

theorem integrableOn_ite_lt_Ioi (c d : ℝ) :
    IntegrableOn (fun t : ℝ => if t < d then (1 : ℝ) else 0) (Ioi c) := by
  have : (fun t : ℝ => if t < d then (1 : ℝ) else 0) = (Iio d).indicator fun _ => 1 := by
    funext t; simp [Set.indicator, mem_Iio]
  rw [this, IntegrableOn, integrable_indicator_iff measurableSet_Iio]
  refine integrableOn_const ?_
  rw [Measure.restrict_apply measurableSet_Iio, Iio_inter_Ioi]
  exact measure_Ioo_lt_top.ne

/-- `1 - F_n` is integrable on `(c, ∞)` for `n ≥ 1`. -/
theorem integrableOn_one_sub_empCdf_Ioi (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (c : ℝ) :
    IntegrableOn (fun t => 1 - empCdf x n t) (Ioi c) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have : (fun t => 1 - empCdf x n t) =
      fun t => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (if t < x i then (1 : ℝ) else 0) := by
    funext t
    have hs : ∑ i ∈ Finset.range n, (if t < x i then (1 : ℝ) else 0) =
        n - ∑ i ∈ Finset.range n, (if x i ≤ t then (1 : ℝ) else 0) := by
      rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib,
        Finset.sum_congr rfl fun i _ => (show (if t < x i then (1 : ℝ) else 0) +
          (if x i ≤ t then 1 else 0) = 1 by split_ifs <;> first | (exfalso; linarith) | norm_num)]
      simp
    rw [empCdf, hs, mul_sub, inv_mul_cancel₀ hn']
  rw [this]
  exact (integrable_finsetSum _ fun i _ => integrableOn_ite_lt_Ioi c (x i)).const_mul _

theorem measurable_remainderKernel_comp {a b : ℝ → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun p : ℝ × ℝ => remainderKernel p.1 (a p.2) (b p.2)) := by
  unfold remainderKernel
  refine Measurable.add (Measurable.sub ?_ ?_) (Measurable.ite ?_ ?_ measurable_const)
  · exact (measurable_fst.sub (ha.comp measurable_snd)).max measurable_const
  · exact (measurable_fst.sub (hb.comp measurable_snd)).max measurable_const
  · exact measurableSet_lt (hb.comp measurable_snd) measurable_fst
  · exact (ha.comp measurable_snd).sub (hb.comp measurable_snd)

/-- `∫_0^1 r(u; a, b) du = (a - b)² / 2` as a lintegral over `(0, 1)`. -/
theorem lintegral_remainderKernel {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) :
    ∫⁻ u in Ioo 0 1, ENNReal.ofReal (remainderKernel u a b) =
      ENNReal.ofReal ((a - b) ^ 2 / 2) := by
  have hm : Measurable fun u => remainderKernel u a b := by
    unfold remainderKernel
    exact (((measurable_id.sub measurable_const).max measurable_const).sub
      ((measurable_id.sub measurable_const).max measurable_const)).add
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  have hi : IntegrableOn (fun u => remainderKernel u a b) (Ioo 0 1) := by
    refine Integrable.of_bound hm.aestronglyMeasurable |a - b| (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (remainderKernel_nonneg _ _ _)]
    exact (remainderKernel_le u a b).trans (by split_ifs <;> simp [abs_nonneg])
  rw [← ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun u => remainderKernel_nonneg _ _ _),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_remainderKernel ha0 ha1 hb0 hb1]

theorem min_eq_sub_max (u c : ℝ) : min u c = u - max (u - c) 0 := by
  rcases le_total u c with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]; ring
  · rw [min_eq_right h, max_eq_left (by linarith)]; ring

/-- The deterministic core of the decomposition: for cdf-like `a`, `b` with integrable
quantiles on `(0, u]`,
`∫_0^u a⁻¹ - ∫_0^u b⁻¹ = -∫ (a - b) 1{b < u} + ∫ r(u; a, b)`, all integrals genuine. -/
theorem intQuantileFn_sub_eq {a b : ℝ → ℝ} (ham : Measurable a) (hbm : Measurable b)
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x) (ha1 : ∀ x, a x ≤ 1) (hb1 : ∀ x, b x ≤ 1)
    (haGC : QGalois a) (hbGC : QGalois b) (haI : IntegrableOn a (Iic 0))
    (hbI : IntegrableOn b (Iic 0)) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (haQ : IntegrableOn (quantileFn a) (Ioc 0 u)) (hbQ : IntegrableOn (quantileFn b) (Ioc 0 u))
    {M : ℝ} (hM : ∀ x, M ≤ x → u ≤ b x) :
    Integrable (fun x => if b x < u then a x - b x else 0) ∧
      Integrable (fun x => remainderKernel u (a x) (b x)) ∧
      intQuantileFn a u - intQuantileFn b u =
        -(∫ x, if b x < u then a x - b x else 0) + ∫ x, remainderKernel u (a x) (b x) := by
  obtain ⟨haP, haN, haE⟩ := intQuantileFn_eq_layers ham ha0 haGC hu0 hu1 haQ
  obtain ⟨hbP, hbN, hbE⟩ := intQuantileFn_eq_layers hbm hb0 hbGC hu0 hu1 hbQ
  have hDIic : IntegrableOn (fun x => max (u - a x) 0 - max (u - b x) 0) (Iic 0) :=
    IntegrableOn.congr_fun (hbN.sub haN)
      (fun x _ => by simp only [Pi.sub_apply, min_eq_sub_max]; ring) measurableSet_Iic
  have hDIoi : IntegrableOn (fun x => max (u - a x) 0 - max (u - b x) 0) (Ioi 0) := haP.sub hbP
  have hLm : Measurable fun x => if b x < u then a x - b x else 0 :=
    Measurable.ite (measurableSet_lt hbm measurable_const) (ham.sub hbm) measurable_const
  have hLIic : IntegrableOn (fun x => if b x < u then a x - b x else 0) (Iic 0) := by
    refine Integrable.mono' (haI.add hbI) hLm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have h0a := ha0 x
    have h0b := hb0 x
    simp only [Pi.add_apply]
    split_ifs
    · rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
    · rw [norm_zero]; linarith
  have hLIoi : IntegrableOn (fun x => if b x < u then a x - b x else 0) (Ioi 0) := by
    refine Integrable.mono' (integrableOn_ite_lt_Ioi 0 M) hLm.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    have h0a := ha0 x
    have h0b := hb0 x
    have h1a := ha1 x
    have h1b := hb1 x
    by_cases h1 : b x < u
    · have h2 : x < M := by
        by_contra h2
        exact absurd (hM x (not_lt.mp h2)) (not_le.mpr h1)
      simp only [h1, h2, ↓reduceIte]
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
    · simp only [h1, ↓reduceIte, norm_zero]
      split_ifs <;> norm_num
  have hL : Integrable (fun x => if b x < u then a x - b x else 0) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hLIic.union hLIoi
  have hD : Integrable (fun x => max (u - a x) 0 - max (u - b x) 0) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hDIic.union hDIoi
  have hDeq : (fun x => max (u - a x) 0 - max (u - b x) 0) =
      fun x => remainderKernel u (a x) (b x) - (if b x < u then a x - b x else 0) := by
    funext x
    rw [pos_sub_pos_eq]
    ring
  have hr : Integrable (fun x => remainderKernel u (a x) (b x)) := by
    refine (hD.add hL).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply]
    rw [pos_sub_pos_eq]
    ring
  refine ⟨hL, hr, ?_⟩
  have hIic : ∫ x in Iic 0, (max (u - a x) 0 - max (u - b x) 0) =
      (∫ x in Iic 0, min u (b x)) - ∫ x in Iic 0, min u (a x) := by
    rw [← integral_sub hbN haN]
    refine setIntegral_congr_fun measurableSet_Iic fun x _ => ?_
    simp only [min_eq_sub_max]
    ring
  have hsplit := intervalIntegral.integral_Iic_add_Ioi hDIic hDIoi
  rw [hIic, integral_sub haP hbP, hDeq, integral_sub hr hL] at hsplit
  rw [haE, hbE]
  linarith

/-- For `n ≥ 1` the integrated empirical quantile is integrable on `(0, 1)`. -/
theorem integrableOn_intQuantileFn_empCdf (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    IntegrableOn (intQuantileFn (empCdf x n)) (Ioo 0 1) := by
  have haem : AEMeasurable (intQuantileFn (empCdf x n)) (volume.restrict (Ioo 0 1)) :=
    aemeasurable_intQuantileFn fun u hu =>
      (integrableOn_quantile_empCdf x n).mono_set (Ioc_subset_Ioc_right hu.2.le)
  refine Integrable.of_bound haem.aestronglyMeasurable (∑ i ∈ Finset.range n, |x i|)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => ?_)
  have hC : 0 ≤ ∑ i ∈ Finset.range n, |x i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := u)
    (C := ∑ i ∈ Finset.range n, |x i|) (f := quantileFn (empCdf x n)) fun v hv => by
      rw [uIoc_of_le hu.1.le] at hv
      rw [Real.norm_eq_abs]
      exact abs_quantile_empCdf_le hn ⟨hv.1, hv.2.trans hu.2.le⟩
  rw [sub_zero, abs_of_nonneg hu.1.le] at hb
  exact hb.trans (mul_le_of_le_one_right hC hu.2.le)

end Deterministic

/-! ### The exact decomposition -/

section Decomposition

variable {μ : Measure ℝ}

/-- The remainder `R_n(u) = √n ∫_ℝ r(u; F_n(t), F(t)) dt`. -/
noncomputable def remainderProc (μ : Measure ℝ) (x : ℕ → ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  √(n : ℝ) * ∫ t, remainderKernel u (empCdf x n t) (cdf μ t)

/-- `R_n ≥ 0`. -/
theorem remainderProc_nonneg (μ : Measure ℝ) (x : ℕ → ℝ) (n : ℕ) (u : ℝ) :
    0 ≤ remainderProc μ x n u :=
  mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun _ => remainderKernel_nonneg _ _ _)

variable [IsProbabilityMeasure μ]

/-- **The exact decomposition.** For `E[X₋] < ∞`, `n ≥ 1` and `u ∈ [0, 1)`,
`W_n(u) = L_{n,-}(u) + L_{n,+}(u) + R_n(u)` with
`L_{n,∓}(u) = -∫_{half-line} 𝔽_n(t) 1{F(t) < u} dt`, all integrals genuine. -/
theorem iqProc_decomposition (hneg : Integrable (fun y => max (-y) 0) μ) (x : ℕ → ℝ) {n : ℕ}
    (hn : 0 < n) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    IntegrableOn (fun t => empProc μ x n t * (if cdf μ t < u then 1 else 0)) (Iic 0) ∧
      IntegrableOn (fun t => empProc μ x n t * (if cdf μ t < u then 1 else 0)) (Ioi 0) ∧
      Integrable (fun t => remainderKernel u (empCdf x n t) (cdf μ t)) ∧
      iqProc μ x n u =
        -(∫ t in Iic 0, empProc μ x n t * (if cdf μ t < u then 1 else 0)) +
          -(∫ t in Ioi 0, empProc μ x n t * (if cdf μ t < u then 1 else 0)) +
            remainderProc μ x n u := by
  have hb := isCDF_cdf μ
  have ha := isCDF_empCdf x hn
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hb.tendsto_atTop.eventually (lt_mem_nhds hu1))
  obtain ⟨hL, hr, heq⟩ := intQuantileFn_sub_eq ha.mono.measurable hb.mono.measurable ha.nonneg
    hb.nonneg ha.le_one hb.le_one (fun v hv t => quantile_empCdf_le_iff hn ⟨hv.1, hv.2.le⟩)
    (qGalois_cdf μ) (integrableOn_empCdf_Iic x n 0)
    (integrableOn_cdf_Iic hneg 0) hu0 hu1.le
    ((integrableOn_quantile_empCdf x n).mono_set (Ioc_subset_Ioc_right hu1.le))
    (integrableOn_quantile_cdf hneg hu1) (fun t ht => (hM t ht).le)
  have hE : (fun t => empProc μ x n t * (if cdf μ t < u then 1 else 0)) =
      fun t => √(n : ℝ) * (if cdf μ t < u then empCdf x n t - cdf μ t else 0) := by
    funext t
    simp only [empProc]
    split_ifs <;> ring
  rw [hE]
  have hLs := hL.const_mul (√(n : ℝ))
  refine ⟨hLs.integrableOn, hLs.integrableOn, hr, ?_⟩
  have hsum := intervalIntegral.integral_Iic_add_Ioi (b := 0) hL.integrableOn hL.integrableOn
  rw [integral_const_mul, integral_const_mul]
  simp only [iqProc, empIntQuantile, genLorenz, remainderProc]
  rw [heq, ← hsum]
  ring

/-- `∫_0^1 R_n(u) du = (2√n)⁻¹ ∫_ℝ 𝔽_n(t)² dt` in `[0, ∞]`. -/
theorem lintegral_remainderProc (hneg : Integrable (fun y => max (-y) 0) μ) (x : ℕ → ℝ)
    {n : ℕ} (hn : 0 < n) :
    ∫⁻ u in Ioo 0 1, ENNReal.ofReal (remainderProc μ x n u) =
      ENNReal.ofReal ((2 * √(n : ℝ))⁻¹) * ∫⁻ t, ENNReal.ofReal (empProc μ x n t ^ 2) := by
  have hb := isCDF_cdf μ
  have ha := isCDF_empCdf x hn
  have hrm := measurable_remainderKernel_comp ha.mono.measurable hb.mono.measurable
  have h1 : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ENNReal.ofReal (remainderProc μ x n u) = ENNReal.ofReal √(n : ℝ) *
        ∫⁻ t, ENNReal.ofReal (remainderKernel u (empCdf x n t) (cdf μ t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    obtain ⟨-, -, hr, -⟩ := iqProc_decomposition hneg x hn hu.1.le hu.2
    rw [remainderProc, ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hr (ae_of_all _ fun t => remainderKernel_nonneg _ _ _)]
  have h2 : ∀ t, ∫⁻ u in Ioo 0 1, ENNReal.ofReal
      (remainderKernel u (empCdf x n t) (cdf μ t)) =
        ENNReal.ofReal ((empCdf x n t - cdf μ t) ^ 2 / 2) := fun t =>
    lintegral_remainderKernel (ha.nonneg t) (ha.le_one t) (hb.nonneg t) (hb.le_one t)
  rw [lintegral_congr_ae h1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_lintegral_swap (f := fun u t => ENNReal.ofReal
      (remainderKernel u (empCdf x n t) (cdf μ t)))
      (ENNReal.measurable_ofReal.comp hrm).aemeasurable,
    lintegral_congr h2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun t => ?_
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [empProc]
  have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  field_simp

/-- Under (W), `∫_ℝ 𝔽_n² < ∞`. -/
theorem integrable_empProc_sq (hW : CondW μ) (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    Integrable (fun t => empProc μ x n t ^ 2) := by
  have hb := isCDF_cdf μ
  have ha := isCDF_empCdf x hn
  have hmeas : Measurable fun t => (empCdf x n t - cdf μ t) ^ 2 :=
    (ha.mono.measurable.sub hb.mono.measurable).pow_const 2
  have h1 : IntegrableOn (fun t => (empCdf x n t - cdf μ t) ^ 2) (Iic 0) := by
    refine Integrable.mono' ((integrableOn_empCdf_Iic x n 0).add
      (integrableOn_cdf_Iic hW.1 0)) hmeas.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    have h0a := ha.nonneg t
    have h1a := ha.le_one t
    have h0b := hb.nonneg t
    have h1b := hb.le_one t
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]
    nlinarith [mul_nonneg h0a h0b, mul_le_mul_of_nonneg_left h1a h0a,
      mul_le_mul_of_nonneg_left h1b h0b]
  have h2 : IntegrableOn (fun t => (empCdf x n t - cdf μ t) ^ 2) (Ioi 0) := by
    refine Integrable.mono' (((integrableOn_one_sub_empCdf_Ioi x hn 0).const_mul
      2).add (hW.2.const_mul 2)) hmeas.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    have h0a := ha.nonneg t
    have h1a := ha.le_one t
    have h0b := hb.nonneg t
    have h1b := hb.le_one t
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]
    nlinarith [sq_nonneg (2 - empCdf x n t - cdf μ t),
      mul_le_mul_of_nonneg_left (by linarith : 1 - empCdf x n t ≤ 1)
        (by linarith : 0 ≤ 1 - empCdf x n t)]
  have h3 : Integrable (fun t => (empCdf x n t - cdf μ t) ^ 2) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact h1.union h2
  refine (h3.const_mul (n : ℝ)).congr (ae_of_all _ fun t => ?_)
  simp only [empProc]
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

theorem measurable_remainderProc (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℕ → ℝ)
    {n : ℕ} (hn : 0 < n) : Measurable (remainderProc μ x n) := by
  have hb := isCDF_cdf μ
  have ha := isCDF_empCdf x hn
  have hrm := measurable_remainderKernel_comp ha.mono.measurable hb.mono.measurable
  exact (hrm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.const_mul _

/-- Under (W), `∫_0^1 R_n < ∞` and `R_n ∈ L¹(0, 1)`. -/
theorem integrableOn_remainderProc (hW : CondW μ) (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    IntegrableOn (remainderProc μ x n) (Ioo 0 1) := by
  refine ⟨(measurable_remainderProc μ x hn).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun u => remainderProc_nonneg μ x n u)).mpr ?_⟩
  rw [lintegral_remainderProc hW.1 x hn]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (integrable_empProc_sq hW x hn).lintegral_lt_top

/-- Under `E[X₋] < ∞`, for `n ≥ 1` and all data, `W_n ∈ L¹(0, 1)` iff `∫_0^∞ F̄² < ∞`. -/
theorem integrableOn_iqProc_iff (hneg : Integrable (fun y => max (-y) 0) μ) (x : ℕ → ℝ)
    {n : ℕ} (hn : 0 < n) :
    IntegrableOn (iqProc μ x n) (Ioo 0 1) ↔
      IntegrableOn (fun t => (1 - cdf μ t) ^ 2) (Ioi 0) := by
  rw [← integrableOn_intQuantileFn_cdf_iff hneg]
  have hE := integrableOn_intQuantileFn_empCdf x hn
  have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  constructor
  · intro h
    refine IntegrableOn.congr_fun (hE.sub (h.const_mul (√(n : ℝ))⁻¹)) (fun u _ => ?_)
      measurableSet_Ioo
    simp only [iqProc, empIntQuantile, genLorenz, Pi.sub_apply]
    rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]
    ring
  · intro h
    exact (hE.sub h).const_mul (√(n : ℝ))

end Decomposition

/-! ### The endpoint -/

section Endpoint

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Under (W), `F̄²` is integrable on `[c, ∞)`. -/
theorem integrableOn_one_sub_cdf_sq_Ici (hW : CondW μ) (c : ℝ) :
    IntegrableOn (fun x => (1 - cdf μ x) ^ 2) (Ici c) := by
  have hG := isCDF_cdf μ
  have hanti : Antitone fun x => (1 - cdf μ x) ^ 2 := fun x y hxy =>
    pow_le_pow_left₀ (sub_nonneg.mpr (hG.le_one y)) (sub_le_sub_left (hG.mono hxy) 1) 2
  have h1 : IntegrableOn (fun x => (1 - cdf μ x) ^ 2) (Icc c 0) :=
    hanti.locallyIntegrable.integrableOn_isCompact isCompact_Icc
  refine (h1.union hW.2).mono_set fun x hx => ?_
  rcases le_or_gt x 0 with h | h
  · exact Or.inl ⟨hx, h⟩
  · exact Or.inr h

/-- Under (W), `x ↦ (1{y ≤ x} - F(x)) F̄(x)` is integrable for every `y`. -/
theorem integrable_endpointIntegrand (hW : CondW μ) (y : ℝ) :
    Integrable (fun x => ((if y ≤ x then (1 : ℝ) else 0) - cdf μ x) * (1 - cdf μ x)) := by
  have hG := isCDF_cdf μ
  have hFm := hG.mono.measurable
  have hmeas : Measurable fun x => ((if y ≤ x then (1 : ℝ) else 0) - cdf μ x) *
      (1 - cdf μ x) :=
    ((Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
      measurable_const).sub hFm).mul (measurable_const.sub hFm)
  have h1 : IntegrableOn (fun x => ((if y ≤ x then (1 : ℝ) else 0) - cdf μ x) *
      (1 - cdf μ x)) (Iio y) := by
    refine Integrable.mono' ((integrableOn_cdf_Iic hW.1 y).mono_set Iio_subset_Iic_self)
      hmeas.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Iio fun x hx => ?_)
    have h0 := hG.nonneg x
    have h1 := hG.le_one x
    have hx' : ¬ y ≤ x := not_le.mpr hx
    simp only [hx', ↓reduceIte]
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  have h2 : IntegrableOn (fun x => ((if y ≤ x then (1 : ℝ) else 0) - cdf μ x) *
      (1 - cdf μ x)) (Ici y) := by
    refine (integrableOn_one_sub_cdf_sq_Ici hW y).congr_fun (fun x hx => ?_) measurableSet_Ici
    have hx' : y ≤ x := hx
    simp only [hx', ↓reduceIte]
    ring
  rw [← integrableOn_univ, ← Iio_union_Ici (a := y)]
  exact h1.union h2

/-- The function `φ(y) = ∫_ℝ (1{y ≤ x} - F(x)) F̄(x) dx`. -/
noncomputable def endpointPhi (μ : Measure ℝ) (y : ℝ) : ℝ :=
  ∫ x, ((if y ≤ x then (1 : ℝ) else 0) - cdf μ x) * (1 - cdf μ x)

/-- `φ(y) - φ(0) = -K(y)`. -/
theorem endpointPhi_sub (hW : CondW μ) (y : ℝ) :
    endpointPhi μ y - endpointPhi μ 0 = -intSurvivalFn (cdf μ) y := by
  rw [endpointPhi, endpointPhi, ← integral_sub (integrable_endpointIntegrand hW y)
    (integrable_endpointIntegrand hW 0)]
  rcases le_total 0 y with hy | hy
  · have : (fun x => ((if y ≤ x then (1 : ℝ) else 0) - cdf μ x) * (1 - cdf μ x) -
        ((if 0 ≤ x then (1 : ℝ) else 0) - cdf μ x) * (1 - cdf μ x)) =
        fun x => -((Ico 0 y).indicator (fun t => 1 - cdf μ t) x) := by
      funext x
      simp only [Set.indicator_apply, mem_Ico, ite_and]
      split_ifs <;> first | (exfalso; linarith) | ring
    rw [this, integral_neg, integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hy, intSurvivalFn]
  · have : (fun x => ((if y ≤ x then (1 : ℝ) else 0) - cdf μ x) * (1 - cdf μ x) -
        ((if 0 ≤ x then (1 : ℝ) else 0) - cdf μ x) * (1 - cdf μ x)) =
        fun x => (Ico y 0).indicator (fun t => 1 - cdf μ t) x := by
      funext x
      simp only [Set.indicator_apply, mem_Ico, ite_and]
      split_ifs <;> first | (exfalso; linarith) | ring
    rw [this, integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hy, intSurvivalFn, intervalIntegral.integral_symm]

/-- Under (W), `(y, x) ↦ (1{y ≤ x} - F(x)) F̄(x)` is integrable for `μ ⊗ dx`. -/
theorem integrable_endpoint_prod (hW : CondW μ) :
    Integrable (fun p : ℝ × ℝ => ((if p.1 ≤ p.2 then (1 : ℝ) else 0) - cdf μ p.2) *
      (1 - cdf μ p.2)) (μ.prod volume) := by
  have hG := isCDF_cdf μ
  have hFm := hG.mono.measurable
  have hmeas : Measurable fun p : ℝ × ℝ => ((if p.1 ≤ p.2 then (1 : ℝ) else 0) -
      cdf μ p.2) * (1 - cdf μ p.2) :=
    ((Measurable.ite (measurableSet_le measurable_fst measurable_snd)
      measurable_const measurable_const).sub (hFm.comp measurable_snd)).mul
      (measurable_const.sub (hFm.comp measurable_snd))
  rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
  have hite : ∀ x, Measurable fun y : ℝ => if y ≤ x then (1 : ℝ) else 0 := fun x =>
    Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
      measurable_const
  have hiteI : ∀ x, Integrable (fun y : ℝ => if y ≤ x then (1 : ℝ) else 0) μ := fun x =>
    Integrable.of_bound (hite x).aestronglyMeasurable 1
      (ae_of_all _ fun y => by split_ifs <;> simp)
  refine ⟨ae_of_all _ fun x => by
    exact ((hiteI x).sub (integrable_const (cdf μ x))).mul_const (1 - cdf μ x), ?_⟩
  have hnorm : ∀ x, ∫ y, ‖((if y ≤ x then (1 : ℝ) else 0) - cdf μ x) *
      (1 - cdf μ x)‖ ∂μ = 2 * (cdf μ x * (1 - cdf μ x) ^ 2) := by
    intro x
    have h0 := hG.nonneg x
    have h1 := hG.le_one x
    have hpt : ∀ y : ℝ, ‖((if y ≤ x then (1 : ℝ) else 0) - cdf μ x) * (1 - cdf μ x)‖ =
        (cdf μ x + (1 - 2 * cdf μ x) * (if y ≤ x then (1 : ℝ) else 0)) *
          (1 - cdf μ x) := by
      intro y
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr h1)]
      split_ifs
      · rw [abs_of_nonneg (by linarith)]; ring
      · rw [abs_of_nonpos (by linarith)]; ring
    simp_rw [hpt]
    rw [integral_mul_const, integral_add (integrable_const _) ((hiteI x).const_mul _),
      integral_const_mul, Core.integral_ite_le_eq_cdf, integral_const]
    simp only [probReal_univ, one_smul]
    ring
  simp_rw [hnorm]
  refine Integrable.const_mul ?_ 2
  have hm2 : Measurable fun x => cdf μ x * (1 - cdf μ x) ^ 2 :=
    hFm.mul ((measurable_const.sub hFm).pow_const 2)
  have hA : IntegrableOn (fun x => cdf μ x * (1 - cdf μ x) ^ 2) (Iic 0) := by
    refine Integrable.mono' (integrableOn_cdf_Iic hW.1 0) hm2.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    have h0 := hG.nonneg x
    have h1 := hG.le_one x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right h0 (pow_le_one₀ (by linarith) (by linarith))
  have hB : IntegrableOn (fun x => cdf μ x * (1 - cdf μ x) ^ 2) (Ioi 0) := by
    refine Integrable.mono' hW.2 hm2.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have h0 := hG.nonneg x
    have h1 := hG.le_one x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (sq_nonneg _) h1
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hA.union hB

/-- Under (W), `∫ |K| dμ < ∞`, and `φ(y) = -(K(y) - ∫ K dμ)`. -/
theorem integrable_intSurvivalFn_and_endpointPhi_eq (hW : CondW μ) :
    Integrable (intSurvivalFn (cdf μ)) μ ∧
      ∀ y, endpointPhi μ y = -(intSurvivalFn (cdf μ) y - ∫ z, intSurvivalFn (cdf μ) z ∂μ) := by
  have hprod := integrable_endpoint_prod hW
  have hφ : Integrable (fun y => endpointPhi μ y) μ := hprod.integral_prod_left
  have hK : ∀ y, intSurvivalFn (cdf μ) y = endpointPhi μ 0 - endpointPhi μ y := fun y => by
    linarith [endpointPhi_sub hW y]
  have hKi : Integrable (intSurvivalFn (cdf μ)) μ := by
    refine ((integrable_const (endpointPhi μ 0)).sub hφ).congr (ae_of_all _ fun y => ?_)
    simp only [Pi.sub_apply]
    rw [hK]
  have hE0 : ∫ y, endpointPhi μ y ∂μ = 0 := by
    have hswap := integral_integral_swap (f := fun y x => ((if y ≤ x then (1 : ℝ) else 0) -
      cdf μ x) * (1 - cdf μ x)) hprod
    simp only [endpointPhi]
    rw [hswap]
    have hite : ∀ x, Integrable (fun y : ℝ => if y ≤ x then (1 : ℝ) else 0) μ := fun x =>
      Integrable.of_bound (Measurable.ite (measurableSet_le measurable_id measurable_const)
        measurable_const measurable_const).aestronglyMeasurable 1
        (ae_of_all _ fun y => by split_ifs <;> simp)
    have hz : ∀ x, ∫ y, ((if y ≤ x then (1 : ℝ) else 0) - cdf μ x) *
        (1 - cdf μ x) ∂μ = 0 := by
      intro x
      rw [integral_mul_const, integral_sub (hite x) (integrable_const _), Core.integral_ite_le_eq_cdf,
        integral_const]
      simp
    simp_rw [hz]
    exact integral_zero _ _
  have hEK : ∫ y, intSurvivalFn (cdf μ) y ∂μ = endpointPhi μ 0 := by
    simp_rw [hK]
    rw [integral_sub (integrable_const _) hφ, hE0, integral_const]
    simp
  refine ⟨hKi, fun y => ?_⟩
  rw [hEK, hK]
  ring

/-- Under (W), `∫ |K| dμ < ∞`. -/
theorem integrable_intSurvivalFn (hW : CondW μ) : Integrable (intSurvivalFn (cdf μ)) μ :=
  (integrable_intSurvivalFn_and_endpointPhi_eq hW).1

/-- **The endpoint identity.** Under (W), for `n ≥ 1` and all data `x`, `W_n` and `R_n` are
integrable on `(0, 1)` and
`∫_0^1 W_n(u) du = n^{-1/2} ∑_{i<n} (K(x_i) - ∫ K dμ) + ∫_0^1 R_n(u) du`. -/
theorem integral_iqProc (hW : CondW μ) (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    IntegrableOn (iqProc μ x n) (Ioo 0 1) ∧ IntegrableOn (remainderProc μ x n) (Ioo 0 1) ∧
      ∫ u in Ioo 0 1, iqProc μ x n u =
        (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n,
            (intSurvivalFn (cdf μ) (x i) - ∫ y, intSurvivalFn (cdf μ) y ∂μ) +
          ∫ u in Ioo 0 1, remainderProc μ x n u := by
  set F : ℝ → ℝ := ⇑(cdf μ) with hFdef
  have hG := isCDF_cdf μ
  have hFm : Measurable F := hG.mono.measurable
  have ha := isCDF_empCdf x hn
  have hiq : IntegrableOn (iqProc μ x n) (Ioo 0 1) :=
    (integrableOn_iqProc_iff hW.1 x hn).mpr hW.2
  have hR := integrableOn_remainderProc hW x hn
  refine ⟨hiq, hR, ?_⟩
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  have hEm : Measurable (empProc μ x n) :=
    measurable_const.mul (ha.mono.measurable.sub hFm)
  -- `𝔽_n F̄` as a finite sum
  have hpt : ∀ t, empProc μ x n t * (1 - F t) = √(n : ℝ) * (n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range n, ((if x i ≤ t then (1 : ℝ) else 0) - F t) * (1 - F t) := by
    intro t
    simp only [empProc, empCdf]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    field_simp
    ring
  have hEF : Integrable (fun t => empProc μ x n t * (1 - F t)) := by
    have hsum : Integrable (fun t => ∑ i ∈ Finset.range n,
        ((if x i ≤ t then (1 : ℝ) else 0) - F t) * (1 - F t)) :=
      integrable_finsetSum (Finset.range n) fun i _ => integrable_endpointIntegrand hW (x i)
    exact (hsum.const_mul (√(n : ℝ) * (n : ℝ)⁻¹)).congr (ae_of_all _ fun t => (hpt t).symm)
  -- Fubini in `(u, t)`
  have hite : ∀ t, ∫ u in Ioo 0 1, (if F t < u then (1 : ℝ) else 0) = 1 - F t := by
    intro t
    have : (fun u => if F t < u then (1 : ℝ) else 0) = (Ioi (F t)).indicator 1 := by
      funext u
      simp [Set.indicator_apply]
    rw [this, integral_indicator_one measurableSet_Ioi,
      measureReal_restrict_apply measurableSet_Ioi,
      measureReal_def, volume_Ioi_inter_Ioo (hG.nonneg t),
      ENNReal.toReal_ofReal (sub_nonneg.mpr (hG.le_one t))]
  have hk : Integrable (Function.uncurry fun u t => empProc μ x n t *
      (if F t < u then (1 : ℝ) else 0)) ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) := by
    have hkm : Measurable (Function.uncurry fun u t => empProc μ x n t *
        (if F t < u then (1 : ℝ) else 0)) :=
      (hEm.comp measurable_snd).mul (Measurable.ite
        (measurableSet_lt (hFm.comp measurable_snd) measurable_fst) measurable_const
        measurable_const)
    rw [integrable_prod_iff' hkm.aestronglyMeasurable]
    have hiteI : ∀ t, Integrable (fun u => if F t < u then (1 : ℝ) else 0)
        (volume.restrict (Ioo (0 : ℝ) 1)) := fun t =>
      Integrable.of_bound (Measurable.ite measurableSet_Ioi measurable_const
        measurable_const).aestronglyMeasurable 1 (ae_of_all _ fun u => by split_ifs <;> simp)
    refine ⟨ae_of_all _ fun t => by exact (hiteI t).const_mul (empProc μ x n t), ?_⟩
    refine hEF.norm.congr (ae_of_all _ fun t => ?_)
    simp only [Function.uncurry_apply_pair]
    have hpt2 : ∀ u, ‖empProc μ x n t * (if F t < u then (1 : ℝ) else 0)‖ =
        |empProc μ x n t| * (if F t < u then (1 : ℝ) else 0) := by
      intro u
      rw [Real.norm_eq_abs, abs_mul]
      split_ifs <;> simp
    simp_rw [hpt2]
    rw [integral_const_mul, hite, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr (hG.le_one t))]
  -- the decomposition, integrated
  have hdec : ∀ u ∈ Ioo (0 : ℝ) 1, iqProc μ x n u =
      -(∫ t, empProc μ x n t * (if F t < u then (1 : ℝ) else 0)) +
        remainderProc μ x n u := by
    intro u hu
    obtain ⟨h1, h2, -, h4⟩ := iqProc_decomposition hW.1 x hn hu.1.le hu.2
    rw [h4, ← intervalIntegral.integral_Iic_add_Ioi h1 h2]
    ring
  have hLint : Integrable (fun u => -∫ t, empProc μ x n t * (if F t < u then (1 : ℝ) else 0))
      (volume.restrict (Ioo 0 1)) := hk.integral_prod_left.neg
  have hinner : ∀ t, ∫ u in Ioo 0 1, empProc μ x n t * (if F t < u then (1 : ℝ) else 0) =
      empProc μ x n t * (1 - F t) := fun t => by rw [integral_const_mul, hite]
  have key : ∫ u in Ioo 0 1, ∫ t, empProc μ x n t * (if F t < u then (1 : ℝ) else 0) =
      ∫ t, empProc μ x n t * (1 - F t) := by
    refine (integral_integral_swap hk).trans ?_
    exact integral_congr_ae (ae_of_all _ fun t => hinner t)
  rw [setIntegral_congr_fun measurableSet_Ioo hdec, integral_add hLint hR, integral_neg, key]
  simp_rw [hpt]
  rw [integral_const_mul, integral_finsetSum _ fun i _ =>
    integrable_endpointIntegrand hW (x i)]
  have hφ := (integrable_intSurvivalFn_and_endpointPhi_eq hW).2
  have hφ' : ∀ i, ∫ t, ((if x i ≤ t then (1 : ℝ) else 0) - F t) * (1 - F t) =
      -(intSurvivalFn F (x i) - ∫ y, intSurvivalFn F y ∂μ) := fun i => hφ (x i)
  rw [Finset.sum_congr rfl fun i _ => hφ' i, Finset.sum_neg_distrib]
  have hinv : √(n : ℝ) * (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ := by
    calc √(n : ℝ) * (n : ℝ)⁻¹ = √(n : ℝ) * (√(n : ℝ) * √(n : ℝ))⁻¹ := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
      _ = (√(n : ℝ))⁻¹ := by rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  rw [hinv]
  ring

end Endpoint

end QuantileProcess.IntegratedQuantile
