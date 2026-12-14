/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.TailsExact
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# A one-sided law whose endpoint value is not tight

`Y ≥ 0` has survival function `s(y) = 1/e` on `[0, e)` and `s(y) = 1/(y log² y)` for `y ≥ e`
(`lawY`; `Y = 0` with probability `1 - 1/e`). With `a(y) = ∫_0^y dv / s(v)` (`aY`), `X = a(Y)`
(`lawX`). For an i.i.d. sample from `lawX` (`one_sided_endpoint`):

* (a) (W) holds, `E X_1 = ∞`, `K(X_1)` has the law of `Y` (so `K(X_1) = Y_1` with
  `Y_i = a⁻¹(X_i)`), and `E[K(X_1)²] = ∞`;
* (b) `n^{-1/2} ∑_{i<n} (K(X_i) - E K(X_1)) → -∞` in probability;
* (c) `U_n(1)` is not tight, even after any deterministic recentering (from the two-sample
  argument `two_sample`).

Proof of (a): `F̄(a(y)) = s(y)` and `K(a(y)) = y`, since `a' = 1/s` (change of variables,
`integral_image_eq_integral_abs_deriv_smul`); `∫_0^∞ F̄² = ∫_0^∞ s < ∞`; `a(y) ≥ y²/2`, so
`E X ≥ E[Y²]/2`; and `E[Y²] = ∞` because `b² P(Y > b) = b / log² b → ∞` (Markov).

Proof of (b): with `L = log n`, truncate at `b = n / L^{3/2}`. Then `E(Y - b)₊ = ∫_b^∞ s =
1/log b ≥ 1/L` (layer cake), `n P(Y > b) ≤ 4/√L`, and, splitting at `c = b / L`,
`E[(Y ∧ b)²] ≤ c E Y + b² P(Y > c)`, so Chebyshev's inequality bounds the probability that the
truncated centered sum exceeds `n/(2L)` by `4 (E Y + 4)/√L`. On the event that no `Y_i`
exceeds `b`, `∑ (Y_i - E Y) = ∑ (Y_i ∧ b - E(Y ∧ b)) - n/log b`.
-/

namespace QuantileProcess.IntegratedQuantile

namespace OneSided

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

/-- The survival function `s` of `Y` on `[0, ∞)`. -/
noncomputable def sY (y : ℝ) : ℝ :=
  if y < Real.exp 1 then (Real.exp 1)⁻¹ else (y * Real.log y ^ 2)⁻¹

/-- The cdf of `Y`. -/
noncomputable def cdfY (y : ℝ) : ℝ := if y < 0 then 0 else 1 - sY y

/-! ### The survival function `s` -/

/-- `1/s(y) = (y ∨ e) log² (y ∨ e)`. -/
noncomputable def gY (y : ℝ) : ℝ := max y (Real.exp 1) * Real.log (max y (Real.exp 1)) ^ 2

lemma one_lt_exp_one : (1 : ℝ) < Real.exp 1 := by
  have := Real.add_one_lt_exp (one_ne_zero (α := ℝ)); linarith

lemma max_exp_pos (y : ℝ) : 0 < max y (Real.exp 1) :=
  lt_of_lt_of_le (Real.exp_pos 1) (le_max_right _ _)

lemma one_le_log_max (y : ℝ) : 1 ≤ Real.log (max y (Real.exp 1)) := by
  have := Real.log_le_log (Real.exp_pos 1) (le_max_right y (Real.exp 1))
  rwa [Real.log_exp] at this

lemma one_le_log_of_ge {y : ℝ} (hy : Real.exp 1 ≤ y) : 1 ≤ Real.log y := by
  have := Real.log_le_log (Real.exp_pos 1) hy
  rwa [Real.log_exp] at this

lemma exp_one_le_gY (y : ℝ) : Real.exp 1 ≤ gY y := by
  unfold gY
  have h3 : (1 : ℝ) ≤ Real.log (max y (Real.exp 1)) ^ 2 := one_le_pow₀ (one_le_log_max y)
  have h2 : Real.exp 1 ≤ max y (Real.exp 1) := le_max_right _ _
  have h4 := Real.exp_pos 1
  nlinarith

lemma gY_pos (y : ℝ) : 0 < gY y := lt_of_lt_of_le (Real.exp_pos 1) (exp_one_le_gY y)

lemma le_gY (y : ℝ) : y ≤ gY y := by
  unfold gY
  have h3 : (1 : ℝ) ≤ Real.log (max y (Real.exp 1)) ^ 2 := one_le_pow₀ (one_le_log_max y)
  have h2 : y ≤ max y (Real.exp 1) := le_max_left _ _
  have h5 := max_exp_pos y
  nlinarith

lemma gY_mono : Monotone gY := by
  intro x y hxy
  unfold gY
  have hm : max x (Real.exp 1) ≤ max y (Real.exp 1) := max_le_max hxy le_rfl
  have hl := Real.log_le_log (max_exp_pos x) hm
  have h1 := one_le_log_max x
  exact mul_le_mul hm (pow_le_pow_left₀ (by linarith) hl 2) (by positivity)
    (max_exp_pos y).le

lemma continuous_gY : Continuous gY := by
  have hm : Continuous fun y : ℝ => max y (Real.exp 1) := continuous_id.max continuous_const
  exact hm.mul ((hm.log fun y => (max_exp_pos y).ne').pow 2)

lemma sY_eq (y : ℝ) : sY y = (gY y)⁻¹ := by
  unfold sY gY
  split_ifs with h
  · rw [max_eq_right h.le, Real.log_exp]; ring
  · rw [max_eq_left (not_lt.1 h)]

lemma inv_sY (y : ℝ) : (sY y)⁻¹ = gY y := by rw [sY_eq, inv_inv]

lemma sY_pos (y : ℝ) : 0 < sY y := by rw [sY_eq]; exact inv_pos.2 (gY_pos y)

lemma continuous_sY : Continuous sY := by
  have : sY = fun y => (gY y)⁻¹ := funext sY_eq
  rw [this]
  exact continuous_gY.inv₀ fun y => (gY_pos y).ne'

lemma continuous_inv_sY : Continuous fun y => (sY y)⁻¹ :=
  continuous_sY.inv₀ fun y => (sY_pos y).ne'

lemma sY_antitone : Antitone sY := fun x y hxy => by
  rw [sY_eq, sY_eq]; exact inv_anti₀ (gY_pos x) (gY_mono hxy)

lemma sY_le (y : ℝ) : sY y ≤ (Real.exp 1)⁻¹ := by
  rw [sY_eq]; exact inv_anti₀ (Real.exp_pos 1) (exp_one_le_gY y)

lemma sY_lt_one (y : ℝ) : sY y < 1 :=
  lt_of_le_of_lt (sY_le y) (inv_lt_one_of_one_lt₀ one_lt_exp_one)

lemma sY_of_ge {y : ℝ} (hy : Real.exp 1 ≤ y) : sY y = (y * Real.log y ^ 2)⁻¹ := by
  rw [sY_eq, gY, max_eq_left hy]

lemma sY_le_inv {y : ℝ} (hy : 0 < y) : sY y ≤ y⁻¹ := by
  rw [sY_eq]; exact inv_anti₀ hy (le_gY y)

lemma tendsto_sY_atTop : Tendsto sY atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero
    (Eventually.of_forall fun y => (sY_pos y).le) ?_
  filter_upwards [eventually_gt_atTop 0] with y hy using sY_le_inv hy

/-- If `log y ≥ L/2 > 0`, then `s(y) ≤ 4 / (y L²)`. -/
lemma sY_le_of_log {y L : ℝ} (hy : Real.exp 1 ≤ y) (hL : 0 < L) (h : L / 2 ≤ Real.log y) :
    sY y ≤ 4 / (y * L ^ 2) := by
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hy
  rw [sY_of_ge hy, div_eq_mul_inv, ← inv_inv (4 : ℝ), ← mul_inv]
  refine inv_anti₀ (by positivity) ?_
  have h2 : (L / 2) ^ 2 ≤ Real.log y ^ 2 := pow_le_pow_left₀ (by positivity) h 2
  nlinarith

/-! ### The law of `Y` -/

lemma cdfY_of_neg {y : ℝ} (hy : y < 0) : cdfY y = 0 := by simp [cdfY, hy]

lemma cdfY_of_nonneg {y : ℝ} (hy : 0 ≤ y) : cdfY y = 1 - sY y := by
  simp [cdfY, not_lt.2 hy]

lemma cdfY_mono : Monotone cdfY := by
  intro x y hxy
  rcases lt_or_ge y 0 with hy | hy
  · rw [cdfY_of_neg hy, cdfY_of_neg (lt_of_le_of_lt hxy hy)]
  · rw [cdfY_of_nonneg hy]
    rcases lt_or_ge x 0 with hx | hx
    · rw [cdfY_of_neg hx]; linarith [sY_lt_one y]
    · rw [cdfY_of_nonneg hx]; linarith [sY_antitone hxy]

lemma cdfY_rightCont (x : ℝ) : ContinuousWithinAt cdfY (Ici x) x := by
  rcases lt_or_ge x 0 with hx | hx
  · refine ContinuousAt.continuousWithinAt ?_
    refine (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) x).congr ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact (cdfY_of_neg hy).symm
  · exact ((continuous_const.sub continuous_sY).continuousAt.continuousWithinAt).congr
      (fun y hy => cdfY_of_nonneg (le_trans hx hy)) (cdfY_of_nonneg hx)

/-- The Stieltjes function of `Y`. -/
noncomputable def stY : StieltjesFunction ℝ where
  toFun := cdfY
  mono' := cdfY_mono
  right_continuous' := cdfY_rightCont

/-- The law of `Y`. -/
noncomputable def lawY : Measure ℝ := stY.measure

lemma stY_apply (y : ℝ) : stY y = cdfY y := rfl

lemma tendsto_stY_atBot : Tendsto stY atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_lt_atBot 0] with y hy
  rw [stY_apply, cdfY_of_neg hy]

lemma tendsto_stY_atTop : Tendsto stY atTop (𝓝 1) := by
  have h := tendsto_sY_atTop.const_sub 1
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with y hy
  rw [stY_apply, cdfY_of_nonneg hy]

instance : IsProbabilityMeasure lawY :=
  stY.isProbabilityMeasure tendsto_stY_atBot tendsto_stY_atTop

lemma lawY_Iic (t : ℝ) : lawY (Iic t) = ENNReal.ofReal (cdfY t) := by
  rw [lawY, stY.measure_Iic tendsto_stY_atBot t, stY_apply, sub_zero]

lemma lawY_Ioi (t : ℝ) : lawY (Ioi t) = ENNReal.ofReal (1 - cdfY t) := by
  rw [lawY, stY.measure_Ioi tendsto_stY_atTop t, stY_apply]

lemma lawY_real_Ioi {t : ℝ} (ht : 0 ≤ t) : lawY.real (Ioi t) = sY t := by
  rw [measureReal_def, lawY_Ioi, cdfY_of_nonneg ht, sub_sub_cancel,
    ENNReal.toReal_ofReal (sY_pos t).le]

lemma lawY_real_Iic {t : ℝ} (ht : 0 ≤ t) : lawY.real (Iic t) = 1 - sY t := by
  rw [measureReal_def, lawY_Iic, cdfY_of_nonneg ht,
    ENNReal.toReal_ofReal (by linarith [sY_lt_one t])]

lemma lawY_Iio_zero : lawY (Iio 0) = 0 := by
  have hsub : Iio (0 : ℝ) ⊆ ⋃ n : ℕ, Iic (-(1 / ((n : ℝ) + 1))) := by
    intro y hy
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.2 (show y < 0 from hy))
    exact mem_iUnion.2 ⟨n, show y ≤ _ by linarith⟩
  refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  rw [lawY_Iic, cdfY_of_neg (by linarith), ENNReal.ofReal_zero]

lemma ae_nonneg_lawY : ∀ᵐ y ∂lawY, 0 ≤ y := by
  rw [ae_iff]
  refine measure_mono_null (fun y hy => ?_) lawY_Iio_zero
  simpa using hy

/-- `E[Y²] = ∞`: `b² P(Y > b) = b / log² b` is unbounded. -/
lemma not_memLp_id_lawY : ¬ MemLp id 2 lawY := by
  intro h
  have hi : Integrable (fun y : ℝ => y ^ 2) lawY :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).1 h
  set C := ∫ y, y ^ 2 ∂lawY with hC
  have hb : ∀ b, Real.exp 1 ≤ b → b ≤ C * Real.log b ^ 2 := by
    intro b hb
    have hb0 : 0 < b := lt_of_lt_of_le (Real.exp_pos 1) hb
    have hm := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun y => sq_nonneg y) hi (b ^ 2)
    have hsub : lawY.real (Ioi b) ≤ lawY.real {y | b ^ 2 ≤ y ^ 2} :=
      measureReal_mono (fun y (hy : b < y) => by
        show b ^ 2 ≤ y ^ 2; nlinarith)
    rw [lawY_real_Ioi hb0.le, sY_of_ge hb] at hsub
    have hlog : 0 < Real.log b ^ 2 := by
      have := one_le_log_of_ge hb; positivity
    have h1 : b ^ 2 * (b * Real.log b ^ 2)⁻¹ ≤ C :=
      le_trans (mul_le_mul_of_nonneg_left hsub (by positivity)) hm
    have h2 : b ^ 2 * (b * Real.log b ^ 2)⁻¹ = b / Real.log b ^ 2 := by
      field_simp
    rw [h2, div_le_iff₀ hlog] at h1
    exact h1
  have ht := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  obtain ⟨b, hb1, hb2⟩ := ((ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (|C| + 1) by
    positivity))).and (eventually_ge_atTop (Real.exp 1))).exists
  have hb0 : 0 < b := lt_of_lt_of_le (Real.exp_pos 1) hb2
  simp only [one_mul, add_zero] at hb1
  rw [div_lt_div_iff₀ hb0 (by positivity)] at hb1
  have hlog : 0 < Real.log b ^ 2 := by
    have := one_le_log_of_ge hb2; positivity
  have := hb b hb2
  nlinarith [le_abs_self C]

/-! ### The map `a` -/

/-- `a(y) = ∫_0^y dv / s(v)`. -/
noncomputable def aY (y : ℝ) : ℝ := ∫ v in (0 : ℝ)..y, (sY v)⁻¹

lemma hasDerivAt_aY (y : ℝ) : HasDerivAt aY (sY y)⁻¹ y :=
  (continuous_inv_sY.integral_hasStrictDerivAt 0 y).hasDerivAt

lemma continuous_aY : Continuous aY :=
  continuous_iff_continuousAt.2 fun y => (hasDerivAt_aY y).continuousAt

lemma measurable_aY : Measurable aY := continuous_aY.measurable

lemma aY_zero : aY 0 = 0 := intervalIntegral.integral_same

lemma strictMono_aY : StrictMono aY :=
  strictMono_of_hasDerivAt_pos hasDerivAt_aY fun y => inv_pos.2 (sY_pos y)

lemma sq_div_two_le_aY {y : ℝ} (hy : 0 ≤ y) : y ^ 2 / 2 ≤ aY y := by
  have h : ∫ v in (0 : ℝ)..y, v ≤ aY y :=
    intervalIntegral.integral_mono_on hy (continuous_id.intervalIntegrable _ _)
      (continuous_inv_sY.intervalIntegrable 0 y) fun v _ => by rw [inv_sY]; exact le_gY v
  rw [integral_id] at h
  simpa using h

lemma exp_mul_le_aY {y : ℝ} (hy : 0 ≤ y) : Real.exp 1 * y ≤ aY y := by
  have h : ∫ _ in (0 : ℝ)..y, Real.exp 1 ≤ aY y :=
    intervalIntegral.integral_mono_on hy intervalIntegrable_const
      (continuous_inv_sY.intervalIntegrable 0 y) fun v _ => by
        rw [inv_sY]; exact exp_one_le_gY v
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
  linarith [mul_comm y (Real.exp 1)]

lemma aY_of_nonpos {y : ℝ} (hy : y ≤ 0) : aY y = Real.exp 1 * y := by
  have h : EqOn (fun v => (sY v)⁻¹) (fun _ => Real.exp 1) (uIcc 0 y) := by
    intro v hv
    rw [uIcc_of_ge hy] at hv
    simp only
    rw [inv_sY, gY, max_eq_right (by linarith [hv.2, Real.exp_pos 1]), Real.log_exp]
    ring
  unfold aY
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero, mul_comm]

lemma tendsto_aY_atTop : Tendsto aY atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop (Real.exp_pos 1))
  filter_upwards [eventually_ge_atTop 0] with y hy using exp_mul_le_aY hy

lemma tendsto_aY_atBot : Tendsto aY atBot atBot := by
  refine (tendsto_id.const_mul_atBot (Real.exp_pos 1)).congr' ?_
  filter_upwards [eventually_le_atBot 0] with y hy using (aY_of_nonpos hy).symm

lemma aY_surjective : Function.Surjective aY :=
  continuous_aY.surjective tendsto_aY_atTop tendsto_aY_atBot

lemma aY_pos_iff {y : ℝ} : 0 < aY y ↔ 0 < y := by
  have := strictMono_aY.lt_iff_lt (a := 0) (b := y)
  rwa [aY_zero] at this

lemma aY_nonneg_iff {y : ℝ} : 0 ≤ aY y ↔ 0 ≤ y := by
  have := strictMono_aY.le_iff_le (a := 0) (b := y)
  rwa [aY_zero] at this

lemma image_aY_Ioi : aY '' Ioi 0 = Ioi 0 := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact aY_pos_iff.2 hy
  · intro hx
    obtain ⟨y, rfl⟩ := aY_surjective x
    exact ⟨y, aY_pos_iff.1 hx, rfl⟩

lemma image_aY_Ioc (y : ℝ) : aY '' Ioc 0 y = Ioc 0 (aY y) := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨aY_pos_iff.2 hv.1, strictMono_aY.monotone hv.2⟩
  · intro hx
    obtain ⟨v, rfl⟩ := aY_surjective x
    exact ⟨v, ⟨aY_pos_iff.1 hx.1, strictMono_aY.le_iff_le.1 hx.2⟩, rfl⟩

/-! ### The law of `X = a(Y)` -/

/-- The law of `X = a(Y)`. -/
noncomputable def lawX : Measure ℝ := lawY.map aY

instance : IsProbabilityMeasure lawX := by unfold lawX; infer_instance

lemma cdf_lawX_aY (v : ℝ) : cdf lawX (aY v) = lawY.real (Iic v) := by
  rw [cdf_eq_real, lawX, map_measureReal_apply measurable_aY measurableSet_Iic]
  congr 1
  ext y
  simp [strictMono_aY.le_iff_le]

/-- `F̄_X(a(v)) = s(v)` for `v ≥ 0`. -/
lemma one_sub_cdf_lawX_aY {v : ℝ} (hv : 0 ≤ v) : 1 - cdf lawX (aY v) = sY v := by
  rw [cdf_lawX_aY, lawY_real_Iic hv]; ring

lemma ae_nonneg_lawX : ∀ᵐ x ∂lawX, 0 ≤ x := by
  rw [lawX]
  refine (ae_map_iff measurable_aY.aemeasurable ?_).2 ?_
  · exact measurableSet_Ici
  · filter_upwards [ae_nonneg_lawY] with y hy using aY_nonneg_iff.2 hy

/-- `K(a(y)) = y` for `y ≥ 0`. -/
lemma intSurvivalFn_lawX_aY {y : ℝ} (hy : 0 ≤ y) : intSurvivalFn (cdf lawX) (aY y) = y := by
  unfold intSurvivalFn
  rw [intervalIntegral.integral_of_le (aY_nonneg_iff.2 hy), ← image_aY_Ioc,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
      (fun x _ => (hasDerivAt_aY x).hasDerivWithinAt) strictMono_aY.injective.injOn]
  rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (1 : ℝ)) (fun v hv => ?_)]
  · rw [setIntegral_const, Real.volume_real_Ioc_of_le hy, smul_eq_mul, mul_one, sub_zero]
  · simp only [smul_eq_mul]
    rw [one_sub_cdf_lawX_aY hv.1.le, abs_of_pos (inv_pos.2 (sY_pos v)),
      inv_mul_cancel₀ (sY_pos v).ne']

lemma hasDerivAt_neg_inv_log {x : ℝ} (hx : Real.exp 1 ≤ x) :
    HasDerivAt (fun x => -(Real.log x)⁻¹) (sY x) x := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hl := one_le_log_of_ge hx
  have h := ((Real.hasDerivAt_log hx0.ne').inv (by linarith : Real.log x ≠ 0)).neg
  convert h using 1
  rw [sY_of_ge hx]
  field_simp

lemma tendsto_neg_inv_log : Tendsto (fun x => -(Real.log x)⁻¹) atTop (𝓝 0) := by
  have := (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).neg
  rwa [neg_zero] at this

lemma integrableOn_sY : IntegrableOn sY (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (Real.exp_pos 1).le]
  exact continuous_sY.integrableOn_Ioc.union (integrableOn_Ioi_deriv_of_nonneg'
    (fun x hx => hasDerivAt_neg_inv_log hx) (fun x _ => (sY_pos x).le) tendsto_neg_inv_log)

/-- `∫_0^∞ F̄_X² = ∫_0^∞ s < ∞`. -/
lemma integrableOn_fbar_sq_lawX :
    IntegrableOn (fun x => (1 - cdf lawX x) ^ 2) (Ioi 0) := by
  rw [← image_aY_Ioi, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun x _ => (hasDerivAt_aY x).hasDerivWithinAt) strictMono_aY.injective.injOn]
  refine integrableOn_sY.congr_fun (fun v hv => ?_) measurableSet_Ioi
  simp only [smul_eq_mul]
  rw [one_sub_cdf_lawX_aY (le_of_lt hv), abs_of_pos (inv_pos.2 (sY_pos v)), sq,
    ← mul_assoc, inv_mul_cancel₀ (sY_pos v).ne', one_mul]

/-- `E X = ∞`, since `a(y) ≥ y²/2` and `E[Y²] = ∞`. -/
lemma not_integrable_id_lawX : ¬ Integrable id lawX := by
  intro h
  rw [lawX, integrable_map_measure aestronglyMeasurable_id measurable_aY.aemeasurable] at h
  apply not_memLp_id_lawY
  rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
  refine (h.const_mul 2).mono' (by fun_prop) ?_
  filter_upwards [ae_nonneg_lawY] with y hy
  have := sq_div_two_le_aY hy
  simp only [id, Function.comp_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity)]
  linarith

/-! ### Truncated moments of `Y` -/

/-- `E(Y - b)₊ = ∫_b^∞ s = 1/log b` for `b ≥ e`. -/
lemma integral_max_sub_lawY (hY : Integrable id lawY) {b : ℝ} (hb : Real.exp 1 ≤ b) :
    ∫ y, max (y - b) 0 ∂lawY = (Real.log b)⁻¹ := by
  have hb0 : 0 < b := lt_of_lt_of_le (Real.exp_pos 1) hb
  have hint : Integrable (fun y : ℝ => max (y - b) 0) lawY :=
    (hY.sub (integrable_const b)).pos_part
  rw [hint.integral_eq_integral_meas_lt (Eventually.of_forall fun y => le_max_right _ _)]
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t => sY (b + t)) (fun t ht => ?_)]
  · have hd : ∀ t ∈ Ici (0 : ℝ),
        HasDerivAt (fun t => -(Real.log (b + t))⁻¹) (sY (b + t)) t := fun t ht =>
      HasDerivAt.comp_const_add b t (hasDerivAt_neg_inv_log (by
        have : (0 : ℝ) ≤ t := ht; linarith))
    have hl : Tendsto (fun t => -(Real.log (b + t))⁻¹) atTop (𝓝 0) :=
      tendsto_neg_inv_log.comp (tendsto_atTop_add_const_left _ b tendsto_id)
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun t _ => (sY_pos _).le) hl]
    simp
  · have ht0 : (0 : ℝ) < t := ht
    have hset : {a : ℝ | t < max (a - b) 0} = Ioi (b + t) := by
      ext a
      simp only [mem_ofPred_eq, mem_Ioi, lt_max_iff]
      constructor
      · rintro (h | h)
        · linarith
        · linarith
      · intro h; left; linarith
    simp only
    rw [hset, lawY_real_Ioi (by linarith)]

/-- `E[(Y ∧ b)²] ≤ c E Y + b² P(Y > c)`. -/
lemma integral_min_sq_le_lawY (hY : Integrable id lawY) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∫ y, min y b ^ 2 ∂lawY ≤ c * ∫ y, y ∂lawY + b ^ 2 * sY c := by
  have hlhs : Integrable (fun y : ℝ => min y b ^ 2) lawY := by
    refine (integrable_const (b ^ 2)).mono' (by fun_prop) ?_
    filter_upwards [ae_nonneg_lawY] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 := min_le_right y b
    have h2 : 0 ≤ min y b := le_min hy hb
    nlinarith
  have hind : Integrable (fun y : ℝ => (Ioi c).indicator (fun _ => b ^ 2) y) lawY :=
    (integrable_const _).indicator measurableSet_Ioi
  have hcy : Integrable (fun y : ℝ => c * y) lawY := hY.const_mul c
  have hrhs : Integrable (fun y : ℝ => c * y + (Ioi c).indicator (fun _ => b ^ 2) y) lawY :=
    hcy.add hind
  calc ∫ y, min y b ^ 2 ∂lawY
      ≤ ∫ y, (c * y + (Ioi c).indicator (fun _ => b ^ 2) y) ∂lawY := by
        refine integral_mono_ae hlhs hrhs ?_
        filter_upwards [ae_nonneg_lawY] with y hy
        have h2 : 0 ≤ min y b := le_min hy hb
        by_cases hyc : c < y
        · rw [indicator_of_mem (show y ∈ Ioi c from hyc)]
          have h1 := min_le_right y b
          nlinarith
        · rw [indicator_of_notMem (show y ∉ Ioi c from hyc)]
          have h1 := min_le_left y b
          push Not at hyc
          nlinarith
    _ = c * ∫ y, y ∂lawY + b ^ 2 * sY c := by
        rw [integral_add hcy hind, integral_const_mul,
          integral_indicator_const _ measurableSet_Ioi, lawY_real_Ioi hc, smul_eq_mul]
        ring

/-! ### Part (b): the normalized sum drifts to `-∞` -/

section PartB

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : ℕ → Ω → ℝ}

/-- The truncation estimate: for `b ≥ e`, `c ≥ 0`, `t > 0` with `t ≤ n/log b - M √n`,
`P(S_n > -M) ≤ n s(b) + n (c |E Y| + b² s(c)) / t²`. -/
theorem measureReal_normSum_gt_le (hξs : IIDSample lawY P ξ) (hint : Integrable (ξ 0) P) (M : ℝ) {n : ℕ} (hn : 0 < n) {b c t : ℝ}
    (hb : Real.exp 1 ≤ b) (hc : 0 ≤ c) (ht : 0 < t)
    (htb : t ≤ n * (Real.log b)⁻¹ - M * √(n : ℝ)) :
    P.real {ω | -M < normSum ξ (∫ ω, ξ 0 ω ∂P) n ω} ≤
      n * sY b + n * (c * |∫ ω, ξ 0 ω ∂P| + b ^ 2 * sY c) / t ^ 2 := by
  obtain ⟨hξ, hind, hid, hlaw⟩ := hξs
  set m := ∫ ω, ξ 0 ω ∂P with hmdef
  have hb0 : 0 < b := lt_of_lt_of_le (Real.exp_pos 1) hb
  have hlaw_i : ∀ i, P.map (ξ i) = lawY := fun i => (hid i).map_eq.trans hlaw
  have hY : Integrable id lawY := by
    rw [← hlaw]; exact (integrable_map_measure aestronglyMeasurable_id (hξ 0).aemeasurable).2 hint
  have hnn : ∀ i, ∀ᵐ ω ∂P, 0 ≤ ξ i ω := fun i =>
    ae_of_ae_map (hξ i).aemeasurable (by rw [hlaw_i]; exact ae_nonneg_lawY)
  have hm : m = ∫ y, y ∂lawY := by
    have := integral_map (μ := P) (hξ 0).aemeasurable (f := fun y : ℝ => y)
      aestronglyMeasurable_id
    rw [← hlaw, this]
  -- the truncated variables
  set T : ℕ → Ω → ℝ := fun i ω => min (ξ i ω) b with hTdef
  have hTm : ∀ i, Measurable (T i) := fun i => (hξ i).min measurable_const
  have hTL2 : ∀ i, MemLp (T i) 2 P := fun i => by
    refine MemLp.of_bound (hTm i).aestronglyMeasurable b ?_
    filter_upwards [hnn i] with ω hω
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [le_min hω hb0.le], min_le_right _ _⟩
  have hTid : ∀ i, IdentDistrib (T i) (T 0) P P := fun i =>
    (hid i).comp (measurable_id.min measurable_const)
  have hTind : iIndepFun T P :=
    hind.comp (fun _ x => min x b) (fun _ => measurable_id.min measurable_const)
  set S : Ω → ℝ := fun ω => ∑ i ∈ Finset.range n, T i ω with hSdef
  have hSfun : S = ∑ i ∈ Finset.range n, T i := by
    ext ω; simp [hSdef, Finset.sum_apply]
  -- the mean of the truncated sum
  have hT0 : ∫ ω, T 0 ω ∂P = m - (Real.log b)⁻¹ := by
    have h1 : ∫ ω, max (ξ 0 ω - b) 0 ∂P = (Real.log b)⁻¹ := by
      rw [← integral_max_sub_lawY hY hb, ← hlaw,
        integral_map (hξ 0).aemeasurable (by fun_prop)]
    have h2 : ∀ ω, T 0 ω = ξ 0 ω - max (ξ 0 ω - b) 0 := fun ω => by
      simp only [hTdef]
      rcases le_total (ξ 0 ω) b with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]; ring
      · rw [min_eq_right h, max_eq_left (by linarith)]; ring
    have hpp : Integrable (fun ω => max (ξ 0 ω - b) 0) P :=
      (hint.sub (integrable_const b)).pos_part
    rw [integral_congr_ae (Eventually.of_forall h2), integral_sub hint hpp, h1]
  have hES : ∫ ω, S ω ∂P = n * (m - (Real.log b)⁻¹) := by
    rw [hSdef, integral_finsetSum _ (fun i _ => (hTL2 i).integrable one_le_two),
      Finset.sum_congr rfl (fun i _ => (hTid i).integral_eq), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, hT0]
  -- the variance of the truncated sum
  have hVar : variance S P ≤ n * (c * |m| + b ^ 2 * sY c) := by
    rw [hSfun, IndepFun.variance_sum (fun i _ => hTL2 i)
      (fun i _ j _ hij => hTind.indepFun hij),
      Finset.sum_congr rfl (fun i _ => (hTid i).variance_eq), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
    calc variance (T 0) P ≤ P[T 0 ^ 2] := variance_le_expectation_sq (hTm 0).aestronglyMeasurable
      _ = ∫ y, min y b ^ 2 ∂lawY := by
          rw [← hlaw, integral_map (hξ 0).aemeasurable (by fun_prop)]
          rfl
      _ ≤ c * ∫ y, y ∂lawY + b ^ 2 * sY c := integral_min_sq_le_lawY hY hb0.le hc
      _ ≤ c * |m| + b ^ 2 * sY c := by
          rw [← hm]; gcongr; exact le_abs_self m
  have hS2 : MemLp S 2 P := memLp_finsetSum _ (fun i _ => hTL2 i)
  -- Chebyshev
  have hcheb : P.real {ω | t ≤ |S ω - ∫ ω, S ω ∂P|} ≤ variance S P / t ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (by positivity))
      (meas_ge_le_variance_div_sq hS2 ht)
  -- the union bound
  have hA : P.real (⋃ i ∈ Finset.range n, {ω | b < ξ i ω}) ≤ n * sY b := by
    refine (measureReal_biUnion_finset_le _ _).trans (le_of_eq ?_)
    have : ∀ i ∈ Finset.range n, P.real {ω | b < ξ i ω} = sY b := fun i _ => by
      rw [← lawY_real_Ioi hb0.le, ← hlaw_i i, map_measureReal_apply (hξ i) measurableSet_Ioi]
      rfl
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- the inclusion
  have hsub : {ω | -M < normSum ξ m n ω} ⊆
      (⋃ i ∈ Finset.range n, {ω | b < ξ i ω}) ∪ {ω | t ≤ |S ω - ∫ ω, S ω ∂P|} := by
    intro ω hω
    by_cases hgood : ∀ i ∈ Finset.range n, ξ i ω ≤ b
    · right
      have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
      have hω' : -M < (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (ξ i ω - m) := hω
      have h1 : -M * √(n : ℝ) < ∑ i ∈ Finset.range n, (ξ i ω - m) := by
        have := mul_lt_mul_of_pos_left hω' hsq
        rwa [← mul_assoc, mul_inv_cancel₀ hsq.ne', one_mul, mul_comm] at this
      have hSω : S ω = ∑ i ∈ Finset.range n, ξ i ω :=
        Finset.sum_congr rfl fun i hi => min_eq_left (hgood i hi)
      have hsum : ∑ i ∈ Finset.range n, (ξ i ω - m) = ∑ i ∈ Finset.range n, ξ i ω - n * m := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      show t ≤ |S ω - ∫ ω, S ω ∂P|
      rw [hES, hSω]
      refine le_trans ?_ (le_abs_self _)
      rw [hsum] at h1
      nlinarith
    · left
      push Not at hgood
      obtain ⟨i, hi, hlt⟩ := hgood
      exact mem_iUnion₂.2 ⟨i, hi, hlt⟩
  calc P.real {ω | -M < normSum ξ m n ω}
      ≤ P.real ((⋃ i ∈ Finset.range n, {ω | b < ξ i ω}) ∪
          {ω | t ≤ |S ω - ∫ ω, S ω ∂P|}) := measureReal_mono hsub
    _ ≤ P.real (⋃ i ∈ Finset.range n, {ω | b < ξ i ω}) +
          P.real {ω | t ≤ |S ω - ∫ ω, S ω ∂P|} := measureReal_union_le _ _
    _ ≤ n * sY b + variance S P / t ^ 2 := add_le_add hA hcheb
    _ ≤ n * sY b + n * (c * |m| + b ^ 2 * sY c) / t ^ 2 := by
        gcongr

/-- The algebra of the final bound, with `L = u²`, `b = x/u³`, `c = x/u⁵`, `t = x/(2u²)`. -/
lemma final_algebra {x u m sb sc : ℝ} (hx : 0 < x) (hu : 0 < u)
    (hsb : sb ≤ 4 / (x / u ^ 3 * (u ^ 2) ^ 2)) (hsc : sc ≤ 4 / (x / u ^ 5 * (u ^ 2) ^ 2)) :
    x * sb + x * (x / u ^ 5 * |m| + (x / u ^ 3) ^ 2 * sc) / (x / (2 * u ^ 2)) ^ 2 ≤
      (4 * |m| + 20) / u := by
  have e1 : x * (4 / (x / u ^ 3 * (u ^ 2) ^ 2)) = 4 / u := by
    field_simp
  have e2 : (x / u ^ 3) ^ 2 * (4 / (x / u ^ 5 * (u ^ 2) ^ 2)) = 4 * x / u ^ 5 := by
    field_simp
  have e3 : x * (x / u ^ 5 * |m| + 4 * x / u ^ 5) / (x / (2 * u ^ 2)) ^ 2 =
      4 * (|m| + 4) / u := by
    field_simp; ring
  have h1 : x * sb ≤ 4 / u := e1 ▸ mul_le_mul_of_nonneg_left hsb hx.le
  have h2 : (x / u ^ 3) ^ 2 * sc ≤ 4 * x / u ^ 5 :=
    e2 ▸ mul_le_mul_of_nonneg_left hsc (by positivity)
  have h3 : x * (x / u ^ 5 * |m| + (x / u ^ 3) ^ 2 * sc) / (x / (2 * u ^ 2)) ^ 2 ≤
      4 * (|m| + 4) / u := by
    rw [← e3]
    gcongr
  calc x * sb + x * (x / u ^ 5 * |m| + (x / u ^ 3) ^ 2 * sc) / (x / (2 * u ^ 2)) ^ 2
      ≤ 4 / u + 4 * (|m| + 4) / u := add_le_add h1 h3
    _ = (4 * |m| + 20) / u := by ring

lemma eventually_log_log_le : ∀ᶠ x : ℝ in atTop, 5 * Real.log (Real.log x) ≤ Real.log x := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h' : ∀ᶠ y : ℝ in atTop, 5 * Real.log y ≤ y := by
    filter_upwards [h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 5 by norm_num)),
      eventually_gt_atTop 0] with y hy hy0
    simp only [one_mul, add_zero, pow_one] at hy
    rw [div_lt_div_iff₀ hy0 (by norm_num)] at hy
    linarith
  exact Real.tendsto_log_atTop.eventually h'

lemma eventually_mul_log_le_sqrt (M : ℝ) :
    ∀ᶠ x : ℝ in atTop, 2 * |M| * Real.log x ≤ √x := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  filter_upwards [h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (4 * M ^ 2 + 1) by positivity)),
    eventually_gt_atTop 0] with x hx hx0
  simp only [one_mul, add_zero] at hx
  rw [div_lt_div_iff₀ hx0 (by positivity)] at hx
  have hsq : (2 * |M| * Real.log x) ^ 2 ≤ x := by
    have : (2 * |M| * Real.log x) ^ 2 = 4 * M ^ 2 * Real.log x ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]; ring
    rw [this]
    nlinarith [sq_nonneg M, sq_nonneg (Real.log x)]
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt hsq)

/-- **Part (b)**: `P(n^{-1/2} ∑_{i<n} (Y_i - E Y) > -M) → 0` for every `M`. -/
theorem tendsto_measureReal_normSum_gt (hξ : IIDSample lawY P ξ) (hint : Integrable (ξ 0) P) (M : ℝ) :
    Tendsto (fun n => P.real {ω | -M < normSum ξ (∫ ω, ξ 0 ω ∂P) n ω}) atTop (𝓝 0) := by
  set m := ∫ ω, ξ 0 ω ∂P with hmdef
  have hlogn : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => (4 * |m| + 20) / √(Real.log n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hlogn)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => measureReal_nonneg) ?_
  filter_upwards [hlogn.eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually eventually_log_log_le,
    tendsto_natCast_atTop_atTop.eventually (eventually_mul_log_le_sqrt M),
    eventually_ge_atTop 1] with n hL2 hLL hML hn1
  set x : ℝ := (n : ℝ) with hxdef
  set L := Real.log x with hLdef
  set u := √L with hudef
  have hx : 0 < x := by rw [hxdef]; exact_mod_cast hn1
  have hL0 : 0 < L := by linarith
  have hu : 0 < u := Real.sqrt_pos.2 hL0
  have huL : u ^ 2 = L := Real.sq_sqrt hL0.le
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hlogu : Real.log u = Real.log L / 2 := Real.log_sqrt hL0.le
  set b := x / u ^ 3 with hbdef
  set c := x / u ^ 5 with hcdef
  have hlb : Real.log b = L - 3 * (Real.log L / 2) := by
    rw [hbdef, Real.log_div hx.ne' (by positivity), Real.log_pow, hlogu]; push_cast; ring
  have hlc : Real.log c = L - 5 * (Real.log L / 2) := by
    rw [hcdef, Real.log_div hx.ne' (by positivity), Real.log_pow, hlogu]; push_cast; ring
  have hlb1 : L / 2 ≤ Real.log b := by rw [hlb]; linarith
  have hlb2 : Real.log b ≤ L := by rw [hlb]; linarith
  have hlc1 : L / 2 ≤ Real.log c := by rw [hlc]; linarith
  have he_le : ∀ y : ℝ, 0 < y → 1 ≤ Real.log y → Real.exp 1 ≤ y := fun y hy h => by
    calc Real.exp 1 ≤ Real.exp (Real.log y) := Real.exp_le_exp.2 h
      _ = y := Real.exp_log hy
  have hb : Real.exp 1 ≤ b := he_le b (by positivity) (by linarith)
  have hc : Real.exp 1 ≤ c := he_le c (by positivity) (by linarith)
  have hlbpos : 0 < Real.log b := by linarith
  set t := x / (2 * u ^ 2) with htdef
  have ht : 0 < t := by positivity
  have htb : t ≤ n * (Real.log b)⁻¹ - M * √(n : ℝ) := by
    rw [← hxdef]
    have h1 : x / L ≤ x * (Real.log b)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hlbpos hlb2) hx.le
    have h2 : M * √x ≤ x / (2 * L) := by
      have hsx : √x * √x = x := Real.mul_self_sqrt hx.le
      rw [le_div_iff₀ (by linarith)]
      have h3 : M * √x ≤ |M| * √x :=
        mul_le_mul_of_nonneg_right (le_abs_self M) (Real.sqrt_nonneg x)
      have h4 := mul_le_mul_of_nonneg_right hML (Real.sqrt_nonneg x)
      nlinarith [Real.sqrt_nonneg x]
    have h5 : t = x / (2 * L) := by rw [htdef, huL]
    have h6 : x / (2 * L) + x / (2 * L) = x / L := by field_simp; ring
    linarith
  have hmain := measureReal_normSum_gt_le hξ hint M hn1 hb
    (by positivity : (0 : ℝ) ≤ c) ht htb
  rw [← hxdef] at hmain
  refine le_trans hmain ?_
  have hsb : sY b ≤ 4 / (x / u ^ 3 * (u ^ 2) ^ 2) := by
    rw [huL]; exact sY_le_of_log hb hL0 hlb1
  have hsc : sY c ≤ 4 / (x / u ^ 5 * (u ^ 2) ^ 2) := by
    rw [huL]; exact sY_le_of_log hc hL0 hlc1
  exact final_algebra hx hu hsb hsc

end PartB

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ}

/-- **A one-sided law whose endpoint value is not tight.** For an i.i.d. sample from `lawX`:
(a) (W) holds, `E X₁ = ∞`, `K(X₁)` has the law of `Y` and `a(K(X₁)) = X₁` almost surely, and
`E[K(X₁)²] = ∞`; (b) `n^{-1/2} ∑_{i<n} (K(X_i) - E K(X₁)) → -∞` in probability; (c) for every
deterministic `c_n`, `U_n(1) - c_n` puts mass more than `η` outside `[-r, r]` for all large `n`,
for every `r > 0` and `η < 1/24`, so it is not tight. -/
theorem one_sided_endpoint (hX : IIDSample lawX P X) :
    CondW lawX ∧
      -- (a)
      ¬ Integrable (X 0) P ∧
      P.map (fun ω => intSurvivalFn (cdf lawX) (X 0 ω)) = lawY ∧
      (∀ᵐ ω ∂P, aY (intSurvivalFn (cdf lawX) (X 0 ω)) = X 0 ω) ∧
      ¬ MemLp (fun ω => intSurvivalFn (cdf lawX) (X 0 ω)) 2 P ∧
      -- (b)
      (∀ M : ℝ, Tendsto (fun n => P.real {ω | -M < normSum (fun i ω => intSurvivalFn (cdf lawX)
        (X i ω)) (∫ ω, intSurvivalFn (cdf lawX) (X 0 ω) ∂P) n ω}) atTop (𝓝 0)) ∧
      -- (c)
      ∀ (c : ℕ → ℝ) (r : ℝ), 0 < r → ∀ η < (1 / 24 : ℝ), ∀ᶠ n in atTop,
        η < P.real {ω | r < |primL1 (iqProcL1 lawX (fun i => X i ω) n) 1 - c n|} := by
  have hm0 := hX.measurable 0
  have hlaw : P.map (X 0) = lawX := hX.map_eq
  set K := intSurvivalFn (cdf lawX) with hKdef
  have hKc : Continuous K := continuous_intSurvivalFn_cdf lawX
  have hKm : Measurable K := hKc.measurable
  have hKa : ∀ y, 0 ≤ y → K (aY y) = y := fun y hy => intSurvivalFn_lawX_aY hy
  have hW : CondW lawX := by
    refine ⟨(integrable_zero ℝ ℝ lawX).congr ?_, integrableOn_fbar_sq_lawX⟩
    filter_upwards [ae_nonneg_lawX] with x hx
    simp only [Pi.zero_apply]
    exact (max_eq_right (by linarith)).symm
  have hlawK : P.map (fun ω => K (X 0 ω)) = lawY := by
    have hae : (K ∘ aY) =ᵐ[lawY] id := by
      filter_upwards [ae_nonneg_lawY] with y hy using hKa y hy
    rw [show (fun ω => K (X 0 ω)) = K ∘ X 0 from rfl, ← Measure.map_map hKm hm0, hlaw, lawX,
      Measure.map_map hKm measurable_aY, Measure.map_congr hae, Measure.map_id]
  have hK2 : ¬ MemLp (fun ω => K (X 0 ω)) 2 P := by
    intro h
    apply not_memLp_id_lawY
    rw [← hlawK]
    exact (memLp_map_measure_iff aestronglyMeasurable_id (hKm.comp hm0).aemeasurable).2 h
  have hKX : IIDSample lawY P (fun i ω => K (X i ω)) :=
    ⟨fun i => hKm.comp (hX.measurable i), hX.indep.comp (fun _ => K) (fun _ => hKm),
      fun i => (hX.identDistrib i).comp hKm, hlawK⟩
  have hKint : Integrable (fun ω => K (X 0 ω)) P := by
    have h : Integrable K (P.map (X 0)) := by rw [hlaw]; exact integrable_intSurvivalFn hW
    exact (integrable_map_measure hKm.aestronglyMeasurable hm0.aemeasurable).mp h
  refine ⟨hW, ?_, hlawK, ?_, hK2, ?_, ?_⟩
  · intro h
    apply not_integrable_id_lawX
    rw [← hlaw]
    exact (integrable_map_measure aestronglyMeasurable_id hm0.aemeasurable).mpr h
  · have h : ∀ᵐ x ∂lawX, aY (K x) = x := by
      rw [lawX]
      refine (ae_map_iff measurable_aY.aemeasurable ?_).2 ?_
      · exact measurableSet_eq_fun (measurable_aY.comp hKm) measurable_id
      · filter_upwards [ae_nonneg_lawY] with y hy
        rw [hKa y hy]
    have h' : ∀ᵐ x ∂(P.map (X 0)), aY (K x) = x := by rw [hlaw]; exact h
    exact ae_of_ae_map hm0.aemeasurable h'
  · intro M
    exact tendsto_measureReal_normSum_gt hKX hKint M
  · intro c r hr η hη
    exact two_sample hX hW hK2 c hr hη

end OneSided

end QuantileProcess.IntegratedQuantile
