/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.TailsDefs
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.PSeries

/-!
# Strictness of the ordering of the tail conditions

The chain (R1) ⇒ (R2) ⇒ (R3) ⇒ (C4) is strict: `(R2) ⇏ (R1)`, `(R3) ⇏ (R2)`, `(C4) ⇏ (R3)`.

* `(R2) ⇏ (R1)`: the discrete law `P(X = x_n) = 2^{-n}`, `x_n = 2^{3n/2} n^{-q}`, with
  `q = 5/4` (`exists_condC2_not_condC1`).
* `(R3) ⇏ (R2)` and `(C4) ⇏ (R3)`: the laws on `[0, ∞)` with survival function
  `F̄_β(x) = (1 + x)^{-2/3} (log (e + x))^{-β}`, `β = 1/2` and `β = 1/3`
  (`exists_condC3_not_condC2`, `exists_condC4_not_condC3`).

`F̄_β` is realized as the Stieltjes measure of `F_β = 1 - F̄_β(· ∨ 0)`. Moments are computed
with the layer-cake formula, which also gives `E[K(X₊)²] = 2 ∫_0^∞ K F̄²` for these laws
(`condC3_lawB_iff`). The asymptotic equivalences are replaced by explicit inequalities and by
comparison with `∫ dx / ((e + x) L(x)^γ)`, `L(x) = log (e + x)`, through the antiderivatives
`log L` (`γ = 1`) and `-2 L^{-1/2}` (`γ = 3/2`).
-/

namespace QuantileProcess.IntegratedQuantile

namespace TailsStrict

open Set Filter Topology MeasureTheory ProbabilityTheory Real QuantileProcess.Core
open scoped ENNReal

/-- `L(x) = log (e + x)`. -/
noncomputable def logE (x : ℝ) : ℝ := Real.log (Real.exp 1 + x)

/-- `F̄_β(x) = (1 + x)^{-2/3} L(x)^{-β}` (meant for `x ≥ 0`). -/
noncomputable def survB (β x : ℝ) : ℝ := (1 + x) ^ (-(2 / 3 : ℝ)) * logE x ^ (-β)

/-- The survival function on all of `ℝ`: `F̄_β(x ∨ 0)`. -/
noncomputable def survT (β x : ℝ) : ℝ := survB β (max x 0)

/-- The cdf `F_β = 1 - F̄_β(· ∨ 0)`. -/
noncomputable def cdfB (β x : ℝ) : ℝ := 1 - survT β x

lemma one_le_exp_one : (1 : ℝ) ≤ Real.exp 1 := by
  have := Real.add_one_le_exp (1 : ℝ); linarith

lemma one_le_logE {x : ℝ} (hx : 0 ≤ x) : 1 ≤ logE x := by
  unfold logE
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.exp 1 + x) :=
        Real.log_le_log (Real.exp_pos 1) (by linarith)

lemma logE_pos {x : ℝ} (hx : 0 ≤ x) : 0 < logE x := lt_of_lt_of_le one_pos (one_le_logE hx)

lemma logE_zero : logE 0 = 1 := by simp [logE]

lemma logE_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : logE x ≤ logE y :=
  Real.log_le_log (by have := Real.exp_pos 1; linarith) (by linarith)

lemma survB_zero (β : ℝ) : survB β 0 = 1 := by simp [survB, logE_zero]

lemma survB_pos (β : ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 < survB β x := by
  unfold survB
  have := logE_pos hx
  positivity

lemma survB_le_one {β x : ℝ} (hβ : 0 ≤ β) (hx : 0 ≤ x) : survB β x ≤ 1 := by
  unfold survB
  have h1 : (1 + x) ^ (-(2 / 3 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have h2 : logE x ^ (-β) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_logE hx) (by linarith)
  have h3 : 0 ≤ logE x ^ (-β) := (Real.rpow_pos_of_pos (logE_pos hx) _).le
  nlinarith

lemma survB_antitoneOn {β : ℝ} (hβ : 0 ≤ β) : AntitoneOn (survB β) (Ici 0) := by
  intro x hx y hy hxy
  simp only [mem_Ici] at hx hy
  unfold survB
  have h1 : (1 + y) ^ (-(2 / 3 : ℝ)) ≤ (1 + x) ^ (-(2 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
  have h2 : logE y ^ (-β) ≤ logE x ^ (-β) :=
    Real.rpow_le_rpow_of_nonpos (logE_pos hx) (logE_mono hx hxy) (by linarith)
  have h3 : 0 ≤ logE y ^ (-β) := (Real.rpow_pos_of_pos (logE_pos hy) _).le
  have h4 : 0 ≤ (1 + x) ^ (-(2 / 3 : ℝ)) := by positivity
  nlinarith

lemma survT_of_nonneg (β : ℝ) {x : ℝ} (hx : 0 ≤ x) : survT β x = survB β x := by
  simp [survT, max_eq_left hx]

lemma survT_of_nonpos (β : ℝ) {x : ℝ} (hx : x ≤ 0) : survT β x = 1 := by
  simp [survT, max_eq_right hx, survB_zero]

lemma survT_pos (β x : ℝ) : 0 < survT β x := survB_pos β (le_max_right x 0)

lemma survT_le_one {β : ℝ} (hβ : 0 ≤ β) (x : ℝ) : survT β x ≤ 1 :=
  survB_le_one hβ (le_max_right x 0)

lemma survT_antitone {β : ℝ} (hβ : 0 ≤ β) : Antitone (survT β) := fun x y hxy =>
  survB_antitoneOn hβ (le_max_right x 0) (le_max_right y 0) (max_le_max hxy le_rfl)

lemma continuous_survT (β : ℝ) : Continuous (survT β) := by
  have hm : Continuous fun x : ℝ => max x 0 := continuous_id.max continuous_const
  unfold survT survB logE
  refine Continuous.mul ?_ ?_
  · exact (continuous_const.add hm).rpow_const fun x => Or.inl
      (by have := le_max_right x 0; linarith : (0 : ℝ) < 1 + max x 0).ne'
  · refine Continuous.rpow_const ?_ fun x => Or.inl ?_
    · exact (continuous_const.add hm).log fun x =>
        (by have := le_max_right x 0; have := Real.exp_pos 1; linarith :
          (0 : ℝ) < Real.exp 1 + max x 0).ne'
    · exact (logE_pos (le_max_right x 0)).ne'

lemma tendsto_survT_atTop (β : ℝ) (hβ : 0 ≤ β) : Tendsto (survT β) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => (1 + x) ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
      (tendsto_atTop_add_const_left _ 1 tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · exact Eventually.of_forall fun x => (survT_pos β x).le
  · filter_upwards [eventually_ge_atTop 0] with x hx
    rw [survT_of_nonneg β hx]
    unfold survB
    have h2 : logE x ^ (-β) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_logE hx) (by linarith)
    have h4 : 0 ≤ (1 + x) ^ (-(2 / 3 : ℝ)) := by positivity
    nlinarith

/-- The Stieltjes function `F_{β ∨ 0}` (equal to `F_β` for `β ≥ 0`). -/
noncomputable def stB (β : ℝ) : StieltjesFunction ℝ where
  toFun := cdfB (max β 0)
  mono' := fun x y hxy => by
    unfold cdfB; linarith [survT_antitone (le_max_right β 0) hxy]
  right_continuous' := fun x =>
    (continuous_const.sub (continuous_survT _)).continuousAt.continuousWithinAt

lemma stB_apply {β : ℝ} (hβ : 0 ≤ β) (x : ℝ) : stB β x = cdfB β x := by
  change cdfB (max β 0) x = cdfB β x
  rw [max_eq_left hβ]

lemma tendsto_stB_atBot (β : ℝ) : Tendsto (stB β) atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot 0] with x hx
  change 0 = cdfB (max β 0) x
  simp [cdfB, survT_of_nonpos _ hx]

lemma tendsto_stB_atTop (β : ℝ) : Tendsto (stB β) atTop (𝓝 1) := by
  have := (tendsto_survT_atTop (max β 0) (le_max_right β 0)).const_sub 1
  rw [sub_zero] at this
  exact this

/-- The law `μ_β` of the counterexamples, with survival function `F̄_β(x ∨ 0)` for `β ≥ 0`
(and `μ_β = μ_0` for `β < 0`). -/
noncomputable def lawB (β : ℝ) : Measure ℝ := (stB β).measure

instance (β : ℝ) : IsProbabilityMeasure (lawB β) :=
  (stB β).isProbabilityMeasure (tendsto_stB_atBot β) (tendsto_stB_atTop β)

lemma cdf_lawB (β : ℝ) (hβ : 0 ≤ β) : cdf (lawB β) = cdfB β := by
  funext t
  have h := (stB β).measure_Iic (tendsto_stB_atBot β) t
  rw [cdf_eq_real, measureReal_def]
  change ((stB β).measure (Iic t)).toReal = _
  rw [h, stB_apply hβ, sub_zero, ENNReal.toReal_ofReal]
  unfold cdfB; linarith [survT_le_one hβ t]

lemma one_sub_cdf_lawB (β : ℝ) (hβ : 0 ≤ β) (t : ℝ) :
    1 - cdf (lawB β) t = survT β t := by
  rw [cdf_lawB β hβ]; unfold cdfB; ring

lemma lawB_lt_pos (β : ℝ) (hβ : 0 ≤ β) {t : ℝ} (ht : 0 < t) :
    lawB β {a : ℝ | t < max a 0} = ENNReal.ofReal (survT β t) := by
  have hset : {a : ℝ | t < max a 0} = Ioi t := by
    ext a; simp only [mem_ofPred_eq, mem_Ioi, lt_max_iff]
    constructor
    · rintro (h | h)
      · exact h
      · linarith
    · exact Or.inl
  rw [hset, lawB, (stB β).measure_Ioi (tendsto_stB_atTop β) t, stB_apply hβ]
  congr 1; unfold cdfB; ring

@[fun_prop]
lemma measurable_logE : Measurable logE :=
  Real.measurable_log.comp (measurable_const.add measurable_id)

@[fun_prop]
lemma measurable_survT (β : ℝ) : Measurable (survT β) := (continuous_survT β).measurable

/-! ### Integrability and lower integrals -/

lemma integrableOn_Ioi_iff_lintegral {g : ℝ → ℝ} {a : ℝ} (hg : Measurable g)
    (h0 : ∀ t ∈ Ioi a, 0 ≤ g t) :
    IntegrableOn g (Ioi a) ↔ ∫⁻ t in Ioi a, ENNReal.ofReal (g t) < ∞ := by
  rw [IntegrableOn, Integrable, hasFiniteIntegral_iff_ofReal
    (ae_restrict_of_forall_mem measurableSet_Ioi h0)]
  exact ⟨fun h => h.2, fun h => ⟨hg.aestronglyMeasurable, h⟩⟩

lemma integrable_iff_lintegral {f : ℝ → ℝ} {μ : Measure ℝ} (hf : Measurable f)
    (h0 : ∀ t, 0 ≤ f t) :
    Integrable f μ ↔ ∫⁻ t, ENNReal.ofReal (f t) ∂μ < ∞ := by
  rw [Integrable, hasFiniteIntegral_iff_ofReal (Eventually.of_forall h0)]
  exact ⟨fun h => h.2, fun h => ⟨hf.aestronglyMeasurable, h⟩⟩

lemma ofReal_mul_lt_top_iff {r : ℝ} (hr : 0 < r) {X : ℝ≥0∞} :
    ENNReal.ofReal r * X < ∞ ↔ X < ∞ := by
  constructor
  · intro h
    rcases ENNReal.mul_lt_top_iff.1 h with h | h | h
    · exact h.2
    · exact absurd h (ENNReal.ofReal_pos.2 hr).ne'
    · rw [h]; exact ENNReal.zero_lt_top
  · exact fun h => ENNReal.mul_lt_top ENNReal.ofReal_lt_top h

/-! ### Layer-cake formulas for `μ_β` -/

lemma lintegral_pow_lawB (β : ℝ) (hβ : 0 ≤ β) {r : ℝ} (hr : 0 < r) :
    ∫⁻ ω, ENNReal.ofReal ((max ω 0) ^ r) ∂(lawB β) =
      ENNReal.ofReal r * ∫⁻ t in Ioi 0, ENNReal.ofReal (survT β t * t ^ (r - 1)) := by
  have h := lintegral_rpow_eq_lintegral_meas_lt_mul (lawB β) (f := fun ω : ℝ => max ω 0)
    (Eventually.of_forall fun ω => le_max_right ω 0)
    (measurable_id.max measurable_const).aemeasurable hr
  beta_reduce at h
  rw [h]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [lawB_lt_pos β hβ ht, ENNReal.ofReal_mul (survT_pos β t).le]

/-- `E[X₊^r] < ∞` iff `∫_0^∞ t^{r-1} F̄(t) dt < ∞`. -/
lemma integrable_pow_lawB_iff (β : ℝ) (hβ : 0 ≤ β) {r : ℝ} (hr : 0 < r) :
    Integrable (fun ω : ℝ => (max ω 0) ^ r) (lawB β) ↔
      IntegrableOn (fun t => survT β t * t ^ (r - 1)) (Ioi 0) := by
  rw [integrable_iff_lintegral (show Measurable fun ω : ℝ => (max ω 0) ^ r by fun_prop)
      (fun ω => Real.rpow_nonneg (le_max_right _ _) _),
    integrableOn_Ioi_iff_lintegral
      (show Measurable fun t => survT β t * t ^ (r - 1) by fun_prop)
      (fun t ht => mul_nonneg (survT_pos β t).le (Real.rpow_nonneg (le_of_lt ht) _))]
  rw [lintegral_pow_lawB β hβ hr, ofReal_mul_lt_top_iff hr]

/-- `K = ∫_0^· F̄_β(· ∨ 0)`. -/
noncomputable def kB (β x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, survT β t

lemma intSurvivalFn_lawB (β : ℝ) (hβ : 0 ≤ β) : intSurvivalFn (cdf (lawB β)) = kB β := by
  funext x
  unfold intSurvivalFn kB
  congr 1
  funext t
  exact one_sub_cdf_lawB β hβ t

lemma hasDerivAt_kB (β x : ℝ) : HasDerivAt (kB β) (survT β x) x :=
  ((continuous_survT β).integral_hasStrictDerivAt 0 x).hasDerivAt

lemma continuous_kB (β : ℝ) : Continuous (kB β) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_kB β x).continuousAt

@[fun_prop]
lemma measurable_kB (β : ℝ) : Measurable (kB β) := (continuous_kB β).measurable

lemma kB_nonneg (β : ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ kB β x :=
  intervalIntegral.integral_nonneg hx fun u _ => (survT_pos β u).le

lemma kB_monotone (β : ℝ) : Monotone (kB β) :=
  monotone_of_hasDerivAt_nonneg (fun x => hasDerivAt_kB β x) fun x => (survT_pos β x).le

lemma kB_sq (β y : ℝ) : kB β y ^ 2 = ∫ t in (0 : ℝ)..y, 2 * kB β t * survT β t := by
  have hd : ∀ x, HasDerivAt (fun x => kB β x ^ 2) (2 * kB β x * survT β x) x := by
    intro x
    have h := (hasDerivAt_kB β x).mul (hasDerivAt_kB β x)
    convert h using 1
    · funext y; simp only [Pi.mul_apply]; ring
    · ring
  have hcont : Continuous fun t => 2 * kB β t * survT β t :=
    (continuous_const.mul (continuous_kB β)).mul (continuous_survT β)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hcont.intervalIntegrable _ _)]
  simp [kB]

/-- (R3) for `μ_β` is `∫_0^∞ 2 K F̄² < ∞` (the identity `E[K(X₊)²] = 2 ∫_0^∞ K F̄²`). -/
lemma condC3_lawB_iff (β : ℝ) (hβ : 0 ≤ β) :
    CondC3 (lawB β) ↔
      IntegrableOn (fun t => survT β t * (2 * kB β t * survT β t)) (Ioi 0) := by
  have hmeas : Measurable fun ω : ℝ => kB β (max ω 0) :=
    (measurable_kB β).comp (measurable_id.max measurable_const)
  have hcont : Continuous fun t => 2 * kB β t * survT β t :=
    (continuous_const.mul (continuous_kB β)).mul (continuous_survT β)
  rw [CondC3, intSurvivalFn_lawB β hβ]
  rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable,
    integrable_iff_lintegral (hmeas.pow_const 2) (fun ω => sq_nonneg _),
    integrableOn_Ioi_iff_lintegral (by fun_prop) (fun t ht => mul_nonneg (survT_pos β t).le
      (mul_nonneg (mul_nonneg zero_le_two (kB_nonneg β (le_of_lt ht))) (survT_pos β t).le))]
  have hlc := lintegral_comp_eq_lintegral_meas_lt_mul (lawB β) (f := fun ω : ℝ => max ω 0)
    (g := fun t => 2 * kB β t * survT β t)
    (Eventually.of_forall fun ω => le_max_right ω 0)
    (measurable_id.max measurable_const).aemeasurable
    (fun t _ => hcont.intervalIntegrable _ _)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      mul_nonneg (mul_nonneg zero_le_two (kB_nonneg β (le_of_lt ht))) (survT_pos β t).le)
  beta_reduce at hlc
  have e1 : ∫⁻ ω, ENNReal.ofReal (kB β (max ω 0) ^ 2) ∂lawB β =
      ∫⁻ ω, ENNReal.ofReal (∫ t in (0 : ℝ)..(max ω 0), 2 * kB β t * survT β t) ∂lawB β := by
    congr 1; funext ω; rw [kB_sq]
  have e2 : ∫⁻ t in Ioi 0, lawB β {a : ℝ | t < max a 0} *
        ENNReal.ofReal (2 * kB β t * survT β t) =
      ∫⁻ t in Ioi 0, ENNReal.ofReal (survT β t * (2 * kB β t * survT β t)) :=
    setLIntegral_congr_fun measurableSet_Ioi fun t ht => by
      rw [lawB_lt_pos β hβ ht, ENNReal.ofReal_mul (survT_pos β t).le]
  rw [e1, hlc, e2]

/-! ### Calculus facts for `L` -/

lemma hasDerivAt_logE {x : ℝ} (hx : 0 ≤ x) : HasDerivAt logE (Real.exp 1 + x)⁻¹ x := by
  have hpos : (0 : ℝ) < Real.exp 1 + x := by have := Real.exp_pos 1; linarith
  have h := ((hasDerivAt_id' x).const_add (Real.exp 1)).log hpos.ne'
  rw [one_div] at h
  exact h

lemma tendsto_logE_atTop : Tendsto logE atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ _ tendsto_id)

lemma not_integrableOn_Ioi_of_deriv {g g' : ℝ → ℝ} {a : ℝ}
    (hd : ∀ x ∈ Ici a, HasDerivAt g (g' x) x) (hpos : ∀ x ∈ Ioi a, 0 ≤ g' x)
    (hg : Tendsto g atTop atTop) : ¬ IntegrableOn g' (Ioi a) := by
  intro hi
  obtain ⟨x, hx1, hx2⟩ :=
    ((hg.eventually_gt_atTop (g a + ∫ t in Ioi a, g' t)).and (eventually_ge_atTop a)).exists
  have hcont : ContinuousOn g (Icc a x) := fun y hy =>
    (hd y hy.1).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable g' volume a x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx2).2 (hi.mono_set Ioc_subset_Ioi_self)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx2 hcont
    (fun y hy => hd y (le_of_lt hy.1)) hint
  rw [intervalIntegral.integral_of_le hx2] at hftc
  have hmono : ∫ t in Ioc a x, g' t ≤ ∫ t in Ioi a, g' t :=
    setIntegral_mono_set hi (ae_restrict_of_forall_mem measurableSet_Ioi hpos)
      Ioc_subset_Ioi_self.eventuallyLE
  linarith

/-- `∫_a^∞ dx / ((e + x) L(x)) = ∞`. -/
lemma not_integrableOn_inv_mul_inv_logE {a : ℝ} (ha : 0 ≤ a) :
    ¬ IntegrableOn (fun x => (Real.exp 1 + x)⁻¹ * (logE x)⁻¹) (Ioi a) := by
  refine not_integrableOn_Ioi_of_deriv (g := fun x => Real.log (logE x))
    (fun x hx => ?_) (fun x hx => ?_) ?_
  · have hx0 : 0 ≤ x := le_trans ha hx
    have h := (hasDerivAt_logE hx0).log (logE_pos hx0).ne'
    rw [div_eq_mul_inv] at h
    exact h
  · have hx0 : 0 ≤ x := le_trans ha (le_of_lt hx)
    have h1 : (0 : ℝ) ≤ Real.exp 1 + x := by have := Real.exp_pos 1; linarith
    exact mul_nonneg (inv_nonneg.2 h1) (inv_nonneg.2 (logE_pos hx0).le)
  · exact Real.tendsto_log_atTop.comp tendsto_logE_atTop

/-- `∫_0^∞ dx / ((e + x) L(x)^{3/2}) < ∞`. -/
lemma integrableOn_inv_mul_logE_rpow :
    IntegrableOn (fun x => (Real.exp 1 + x)⁻¹ * logE x ^ (-(3 / 2 : ℝ))) (Ioi 0) := by
  refine integrableOn_Ioi_deriv_of_nonneg' (g := fun x => -2 * logE x ^ (-(1 / 2 : ℝ)))
    (l := -2 * 0) (fun x hx => ?_) (fun x hx => ?_) ?_
  · have hx0 : 0 ≤ x := hx
    have h := ((hasDerivAt_logE hx0).rpow_const (p := -(1 / 2 : ℝ))
      (Or.inl (logE_pos hx0).ne')).const_mul (-2)
    convert h using 1
    rw [show (-(1 / 2 : ℝ) - 1) = -(3 / 2) by norm_num]; ring
  · have hx0 : 0 ≤ x := le_of_lt hx
    have h1 : (0 : ℝ) ≤ Real.exp 1 + x := by have := Real.exp_pos 1; linarith
    exact mul_nonneg (inv_nonneg.2 h1) (Real.rpow_nonneg (logE_pos hx0).le _)
  · exact ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_logE_atTop).const_mul (-2)

/-- `∫_0^∞ (1 + x)^{-4/3} dx < ∞`. -/
lemma integrableOn_one_add_rpow :
    IntegrableOn (fun x : ℝ => (1 + x) ^ (-(4 / 3 : ℝ))) (Ioi 0) := by
  refine integrableOn_Ioi_deriv_of_nonneg' (g := fun x => -3 * (1 + x) ^ (-(1 / 3 : ℝ)))
    (l := -3 * 0) (fun x hx => ?_) (fun x hx => ?_) ?_
  · have hx0 : (0 : ℝ) < 1 + x := by have : (0 : ℝ) ≤ x := hx; linarith
    have h := (((hasDerivAt_id' x).const_add 1).rpow_const (p := -(1 / 3 : ℝ))
      (Or.inl hx0.ne')).const_mul (-3)
    convert h using 1
    rw [show (-(1 / 3 : ℝ) - 1) = -(4 / 3) by norm_num]; ring
  · exact Real.rpow_nonneg (by have : (0 : ℝ) < x := hx; linarith) _
  · exact ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      (tendsto_atTop_add_const_left _ 1 tendsto_id)).const_mul (-3)

lemma survB_rpow (β : ℝ) {x : ℝ} (hx : 0 ≤ x) (p : ℝ) :
    survB β x ^ p = (1 + x) ^ (-(2 / 3 : ℝ) * p) * logE x ^ (-β * p) := by
  unfold survB
  rw [Real.mul_rpow (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (logE_pos hx).le _),
    ← Real.rpow_mul (by linarith), ← Real.rpow_mul (logE_pos hx).le]

lemma inv_one_add_le {x : ℝ} (hx : 0 ≤ x) :
    (1 + x)⁻¹ ≤ Real.exp 1 * (Real.exp 1 + x)⁻¹ := by
  have he := one_le_exp_one
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma inv_exp_add_le {x : ℝ} (hx : 0 ≤ x) : (Real.exp 1 + x)⁻¹ ≤ (1 + x)⁻¹ :=
  inv_anti₀ (by linarith) (by linarith [one_le_exp_one])

lemma inv_exp_add_mul_inv_logE_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (Real.exp 1 + x)⁻¹ * (logE x)⁻¹ :=
  mul_nonneg (inv_nonneg.2 (by linarith [Real.exp_pos 1])) (inv_nonneg.2 (logE_pos hx).le)

/-! ### (C4) for every `β ≥ 0` -/

/-- (C4) holds for every `β ≥ 0`: `F̄_β(t) ≤ (1 + t)^{-2/3}`. -/
theorem condC4_lawB (β : ℝ) (hβ : 0 ≤ β) : CondC4 (lawB β) := by
  intro r hr
  rw [integrable_pow_lawB_iff β hβ hr.1, ← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  have hmeas : Measurable fun t => survT β t * t ^ (r - 1) := by fun_prop
  refine IntegrableOn.union ?_ ?_
  · have hi : IntegrableOn (fun t : ℝ => t ^ (r - 1)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith [hr.1]))
    refine hi.mono' hmeas.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_)
    have h1 := survT_le_one hβ t
    have h2 := Real.rpow_nonneg ht.1.le (r - 1)
    rw [Real.norm_of_nonneg (mul_nonneg (survT_pos β t).le h2)]
    nlinarith
  · have hi : IntegrableOn (fun t : ℝ => t ^ (r - 5 / 3)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith [hr.2]) zero_lt_one
    refine hi.mono' hmeas.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
    have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
    rw [Real.norm_of_nonneg (mul_nonneg (survT_pos β t).le (Real.rpow_nonneg ht0.le _)),
      survT_of_nonneg β ht0.le]
    have h1 : survB β t ≤ t ^ (-(2 / 3 : ℝ)) := by
      unfold survB
      have a1 : (1 + t) ^ (-(2 / 3 : ℝ)) ≤ t ^ (-(2 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos ht0 (by linarith) (by norm_num)
      have a2 : logE t ^ (-β) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (one_le_logE ht0.le) (by linarith)
      have a3 : 0 ≤ logE t ^ (-β) := Real.rpow_nonneg (logE_pos ht0.le).le _
      have a4 : 0 ≤ (1 + t) ^ (-(2 / 3 : ℝ)) := Real.rpow_nonneg (by linarith) _
      nlinarith
    have h2 : t ^ (r - 5 / 3) = t ^ (-(2 / 3 : ℝ)) * t ^ (r - 1) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ht0.le _)

/-! ### (R1) fails for `β ≤ 1` -/

/-- (R1) fails for `β ≤ 1`: `t^{-1/3} F̄_β(t) ≥ 1 / ((e + t) L(t))`. -/
theorem not_condC1_lawB {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) : ¬ CondC1 (lawB β) := by
  intro h
  unfold CondC1 at h
  rw [integrable_pow_lawB_iff β hβ0 (by norm_num : (0 : ℝ) < 2 / 3)] at h
  apply not_integrableOn_inv_mul_inv_logE (le_refl (0 : ℝ))
  refine h.mono'
    (by fun_prop : Measurable fun x => (Real.exp 1 + x)⁻¹ * (logE x)⁻¹).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
  have ht0 : (0 : ℝ) < t := ht
  have hA : (0 : ℝ) < 1 + t := by linarith
  have hL := logE_pos ht0.le
  rw [Real.norm_of_nonneg (inv_exp_add_mul_inv_logE_nonneg ht0.le), survT_of_nonneg β ht0.le]
  unfold survB
  have h1 : (1 + t) ^ (-(1 / 3 : ℝ)) ≤ t ^ ((2 : ℝ) / 3 - 1) := by
    rw [show (2 : ℝ) / 3 - 1 = -(1 / 3) by norm_num]
    exact Real.rpow_le_rpow_of_nonpos ht0 (by linarith) (by norm_num)
  have h2 : (logE t)⁻¹ ≤ logE t ^ (-β) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_logE ht0.le) (by linarith)
  have h3 : (1 + t)⁻¹ = (1 + t) ^ (-(2 / 3 : ℝ)) * (1 + t) ^ (-(1 / 3 : ℝ)) := by
    rw [← Real.rpow_add hA, show (-(2 / 3 : ℝ) + -(1 / 3)) = -1 by norm_num, Real.rpow_neg_one]
  have p1 : 0 ≤ (1 + t) ^ (-(2 / 3 : ℝ)) := Real.rpow_nonneg hA.le _
  have p3 : 0 ≤ (logE t)⁻¹ := inv_nonneg.2 hL.le
  have p4 : 0 ≤ t ^ ((2 : ℝ) / 3 - 1) := Real.rpow_nonneg ht0.le _
  calc (Real.exp 1 + t)⁻¹ * (logE t)⁻¹ ≤ (1 + t)⁻¹ * (logE t)⁻¹ :=
        mul_le_mul_of_nonneg_right (inv_exp_add_le ht0.le) p3
    _ = (1 + t) ^ (-(2 / 3 : ℝ)) * (1 + t) ^ (-(1 / 3 : ℝ)) * (logE t)⁻¹ := by rw [h3]
    _ ≤ (1 + t) ^ (-(2 / 3 : ℝ)) * t ^ ((2 : ℝ) / 3 - 1) * logE t ^ (-β) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 p1) h2 p3 (mul_nonneg p1 p4)
    _ = (1 + t) ^ (-(2 / 3 : ℝ)) * logE t ^ (-β) * t ^ ((2 : ℝ) / 3 - 1) := by ring

/-- Under `β ≤ 1`, `E[X₊] = ∞`. -/
theorem not_integrable_posPart_lawB {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    ¬ Integrable (fun ω : ℝ => max ω 0) (lawB β) := by
  intro h
  apply not_condC1_lawB hβ0 hβ1
  refine ((integrable_const (1 : ℝ)).add h).mono'
    (by fun_prop : Measurable fun ω : ℝ => (max ω 0) ^ ((2 : ℝ) / 3)).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  have h0 : 0 ≤ max ω 0 := le_max_right _ _
  simp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg h0 _)]
  rcases le_total (max ω 0) 1 with h1 | h1
  · have := Real.rpow_le_one h0 h1 (by norm_num : (0 : ℝ) ≤ 2 / 3); linarith
  · have := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (2 : ℝ) / 3 ≤ 1)
    rw [Real.rpow_one] at this; linarith

/-- Under `β ≤ 1`, the mean is infinite: `X` is not integrable. -/
theorem not_integrable_lawB {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    ¬ Integrable id (lawB β) := fun h =>
  not_integrable_posPart_lawB hβ0 hβ1 h.pos_part

/-! ### (R2) holds for `β = 1` and fails for `β ≤ 2/3` -/

/-- (R2) holds for `β = 1`: `F̄_1^{3/2} = (1 + x)^{-1} L^{-3/2}`. -/
theorem condC2_lawB_one : CondC2 (lawB 1) := by
  unfold CondC2
  simp_rw [one_sub_cdf_lawB 1 zero_le_one]
  refine (integrableOn_inv_mul_logE_rpow.const_mul (Real.exp 1)).mono'
    (by fun_prop : Measurable fun x => survT 1 x ^ ((3 : ℝ) / 2)).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)
  have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
  have hL := logE_pos hx0
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (survT_pos 1 x).le _), survT_of_nonneg 1 hx0,
    survB_rpow 1 hx0, show (-(2 / 3 : ℝ) * (3 / 2)) = -1 by norm_num,
    show (-(1 : ℝ) * (3 / 2)) = -(3 / 2) by norm_num, Real.rpow_neg_one]
  have p := Real.rpow_nonneg hL.le (-(3 / 2 : ℝ))
  calc (1 + x)⁻¹ * logE x ^ (-(3 / 2 : ℝ))
      ≤ Real.exp 1 * (Real.exp 1 + x)⁻¹ * logE x ^ (-(3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (inv_one_add_le hx0) p
    _ = Real.exp 1 * ((Real.exp 1 + x)⁻¹ * logE x ^ (-(3 / 2 : ℝ))) := by ring

/-- (R2) fails for `β ≤ 2/3`: `F̄_β^{3/2} ≥ 1 / ((e + x) L(x))`. -/
theorem not_condC2_lawB {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ 2 / 3) :
    ¬ CondC2 (lawB β) := by
  intro h
  unfold CondC2 at h
  simp_rw [one_sub_cdf_lawB β hβ0] at h
  apply not_integrableOn_inv_mul_inv_logE (le_refl (0 : ℝ))
  refine h.mono'
    (by fun_prop : Measurable fun x => (Real.exp 1 + x)⁻¹ * (logE x)⁻¹).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)
  have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
  have hL := logE_pos hx0
  rw [Real.norm_of_nonneg (inv_exp_add_mul_inv_logE_nonneg hx0), survT_of_nonneg β hx0,
    survB_rpow β hx0, show (-(2 / 3 : ℝ) * (3 / 2)) = -1 by norm_num, Real.rpow_neg_one]
  have h2 : (logE x)⁻¹ ≤ logE x ^ (-β * (3 / 2)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_logE hx0) (by linarith)
  exact mul_le_mul (inv_exp_add_le hx0) h2 (inv_nonneg.2 hL.le) (inv_nonneg.2 (by linarith))

/-! ### (R3) fails for `β ≤ 1/3` -/

lemma kB_ge {β x : ℝ} (hβ : 0 ≤ β) (hx : 0 ≤ x) : x * survT β x ≤ kB β x := by
  have h := intervalIntegral.integral_mono_on hx (intervalIntegrable_const (μ := volume))
    ((continuous_survT β).intervalIntegrable 0 x) (fun t ht => survT_antitone hβ ht.2)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
  exact h

/-- (R3) fails for `β ≤ 1/3`: `K(x) ≥ x F̄(x)`, so `K F̄² ≥ x F̄³ ≥ 1 / (2 (e + x) L(x))`
for `x ≥ 1`. -/
theorem not_condC3_lawB {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 3) :
    ¬ CondC3 (lawB β) := by
  rw [condC3_lawB_iff β hβ0]
  intro h
  apply not_integrableOn_inv_mul_inv_logE (zero_le_one' ℝ)
  refine (h.mono_set (Ioi_subset_Ioi (zero_le_one' ℝ))).mono'
    (by fun_prop : Measurable fun x => (Real.exp 1 + x)⁻¹ * (logE x)⁻¹).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)
  have hx1 : (1 : ℝ) < x := hx
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hA : (0 : ℝ) < 1 + x := by linarith
  have hL := logE_pos hx0
  have hk := kB_ge hβ0 hx0
  rw [Real.norm_of_nonneg (inv_exp_add_mul_inv_logE_nonneg hx0)]
  rw [survT_of_nonneg β hx0] at hk ⊢
  have hS0 : 0 ≤ survB β x := (survB_pos β hx0).le
  have hS3 : survB β x ^ 3 = ((1 + x) ^ 2)⁻¹ * logE x ^ (-β * 3) := by
    rw [← Real.rpow_natCast, survB_rpow β hx0, Nat.cast_ofNat,
      show (-(2 / 3 : ℝ) * 3) = -2 by norm_num, Real.rpow_neg hA.le, Real.rpow_two]
  have hLb : (logE x)⁻¹ ≤ logE x ^ (-β * 3) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_logE hx0) (by linarith)
  have hAb : (1 + x)⁻¹ ≤ 2 * x * ((1 + x) ^ 2)⁻¹ := by
    have e : 2 * x * ((1 + x) ^ 2)⁻¹ - (1 + x)⁻¹ = (x - 1) / (1 + x) ^ 2 := by
      field_simp; ring
    have : 0 ≤ (x - 1) / (1 + x) ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
    linarith
  calc (Real.exp 1 + x)⁻¹ * (logE x)⁻¹ ≤ (1 + x)⁻¹ * (logE x)⁻¹ :=
        mul_le_mul_of_nonneg_right (inv_exp_add_le hx0) (inv_nonneg.2 hL.le)
    _ ≤ (2 * x * ((1 + x) ^ 2)⁻¹) * logE x ^ (-β * 3) :=
        mul_le_mul hAb hLb (inv_nonneg.2 hL.le)
          (mul_nonneg (mul_nonneg zero_le_two hx0) (inv_nonneg.2 (sq_nonneg _)))
    _ = 2 * x * survB β x ^ 3 := by rw [hS3]; ring
    _ ≤ survB β x * (2 * kB β x * survB β x) := by
        nlinarith [mul_nonneg (sq_nonneg (survB β x)) (sub_nonneg.2 hk)]

/-! ### (R3) holds for `β = 1/2` -/

/-- `G(x) = (1 + x)^{1/3} L(x)^{-1/2}`, which dominates `K/6` far out. -/
noncomputable def gB (x : ℝ) : ℝ := (1 + x) ^ (1 / 3 : ℝ) * logE x ^ (-(1 / 2 : ℝ))

/-- The derivative of `G`. -/
noncomputable def gBDeriv (x : ℝ) : ℝ :=
  1 * (1 / 3 : ℝ) * (1 + x) ^ ((1 / 3 : ℝ) - 1) * logE x ^ (-(1 / 2 : ℝ)) +
    (1 + x) ^ (1 / 3 : ℝ) * ((Real.exp 1 + x)⁻¹ * (-(1 / 2 : ℝ)) * logE x ^ (-(1 / 2 : ℝ) - 1))

lemma hasDerivAt_gB {x : ℝ} (hx : 0 ≤ x) : HasDerivAt gB (gBDeriv x) x := by
  have hA : (0 : ℝ) < 1 + x := by linarith
  exact (((hasDerivAt_id' x).const_add 1).rpow_const (p := (1 / 3 : ℝ)) (Or.inl hA.ne')).mul
    ((hasDerivAt_logE hx).rpow_const (p := -(1 / 2 : ℝ)) (Or.inl (logE_pos hx).ne'))

lemma gB_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gB x :=
  mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (logE_pos hx).le _)

lemma three_le_logE {x : ℝ} (hx : Real.exp 3 ≤ x) : 3 ≤ logE x := by
  unfold logE
  calc (3 : ℝ) = Real.log (Real.exp 3) := (Real.log_exp 3).symm
    _ ≤ Real.log (Real.exp 1 + x) :=
        Real.log_le_log (Real.exp_pos 3) (by linarith [Real.exp_pos 1])

lemma one_add_rpow_third {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ (1 / 3 : ℝ) = (1 + x) * (1 + x) ^ (-(2 / 3 : ℝ)) := by
  have hA : (0 : ℝ) < 1 + x := by linarith
  have h := Real.rpow_add hA 1 (-(2 / 3 : ℝ))
  rw [Real.rpow_one, show (1 : ℝ) + -(2 / 3) = 1 / 3 by norm_num] at h
  exact h

/-- For `x ≥ e³` (so `L(x) ≥ 3`), `F̄_{1/2}(x) ≤ 6 G'(x)`. -/
lemma survT_half_le {x : ℝ} (hx : Real.exp 3 ≤ x) : survT (1 / 2) x ≤ 6 * gBDeriv x := by
  have hx0 : 0 ≤ x := le_trans (Real.exp_pos 3).le hx
  have hA : (0 : ℝ) < 1 + x := by linarith
  have hL := logE_pos hx0
  have hL3 := three_le_logE hx
  rw [survT_of_nonneg _ hx0]
  unfold survB gBDeriv
  have e3 : logE x ^ (-(1 / 2 : ℝ) - 1) = logE x ^ (-(1 / 2 : ℝ)) * (logE x)⁻¹ := by
    rw [Real.rpow_sub hL, Real.rpow_one]; exact div_eq_mul_inv _ _
  rw [show (1 / 3 : ℝ) - 1 = -(2 / 3) by norm_num, one_add_rpow_third hx0, e3]
  have hu : (1 + x) * (Real.exp 1 + x)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by linarith [Real.exp_pos 1])]
    linarith [one_le_exp_one]
  have hv : (logE x)⁻¹ ≤ 1 / 3 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hL3
  have hv0 : 0 ≤ (logE x)⁻¹ := inv_nonneg.2 hL.le
  have huv : (1 + x) * (Real.exp 1 + x)⁻¹ * (logE x)⁻¹ ≤ 1 * (1 / 3) :=
    mul_le_mul hu hv hv0 zero_le_one
  have hp := Real.rpow_nonneg hA.le (-(2 / 3 : ℝ))
  have hq := Real.rpow_nonneg hL.le (-(1 / 2 : ℝ))
  nlinarith [mul_nonneg (mul_nonneg hp hq)
    (sub_nonneg.2 huv)]

/-- `K_{1/2} ≤ K_{1/2}(e³) + 6 G` on `[0, ∞)`. -/
lemma kB_half_le {x : ℝ} (hx : 0 ≤ x) :
    kB (1 / 2) x ≤ kB (1 / 2) (Real.exp 3) + 6 * gB x := by
  rcases le_total x (Real.exp 3) with h | h
  · have := kB_monotone (1 / 2) h
    have := gB_nonneg hx
    linarith
  · have hd : ∀ y ∈ Ici (Real.exp 3), HasDerivAt (fun y => 6 * gB y - kB (1 / 2) y)
        (6 * gBDeriv y - survT (1 / 2) y) y := by
      intro y hy
      have hy0 : 0 ≤ y := le_trans (Real.exp_pos 3).le hy
      exact ((hasDerivAt_gB hy0).const_mul 6).sub (hasDerivAt_kB _ y)
    have hmono : MonotoneOn (fun y => 6 * gB y - kB (1 / 2) y) (Ici (Real.exp 3)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun y => 6 * gBDeriv y - survT (1 / 2) y) (convex_Ici _)
        (fun y hy => (hd y hy).continuousAt.continuousWithinAt) (fun y hy => ?_)
        (fun y hy => ?_)
      · rw [interior_Ici] at hy ⊢
        exact (hd y (mem_Ici.2 (le_of_lt (mem_Ioi.1 hy)))).hasDerivWithinAt
      · rw [interior_Ici] at hy
        have := survT_half_le (le_of_lt hy)
        linarith
    have h1 := hmono (mem_Ici.2 le_rfl) h h
    have h2 := gB_nonneg (Real.exp_pos 3).le
    simp only at h1
    linarith

/-- (R3) holds for `β = 1/2`: `K F̄² ≤ C F̄² + 6 G F̄² ≤ C (1 + x)^{-4/3} + 6 (1 + x)^{-1}
L^{-3/2}`. -/
theorem condC3_lawB_half : CondC3 (lawB (1 / 2)) := by
  rw [condC3_lawB_iff (1 / 2) (by norm_num)]
  refine ((integrableOn_one_add_rpow.const_mul (2 * kB (1 / 2) (Real.exp 3))).add
      (integrableOn_inv_mul_logE_rpow.const_mul (12 * Real.exp 1))).mono'
    (by fun_prop : Measurable fun t =>
      survT (1 / 2) t * (2 * kB (1 / 2) t * survT (1 / 2) t)).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)
  have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
  have hA : (0 : ℝ) < 1 + x := by linarith
  have hL := logE_pos hx0
  have hk0 := kB_nonneg (1 / 2) hx0
  have hC := kB_nonneg (1 / 2) (Real.exp_pos 3).le
  have hk : kB (1 / 2) x ≤ kB (1 / 2) (Real.exp 3) +
      6 * ((1 + x) * (1 + x) ^ (-(2 / 3 : ℝ)) * logE x ^ (-(1 / 2 : ℝ))) := by
    have := kB_half_le hx0
    unfold gB at this
    rw [one_add_rpow_third hx0] at this
    exact this
  rw [Real.norm_of_nonneg (mul_nonneg (survT_pos _ x).le
    (mul_nonneg (mul_nonneg zero_le_two hk0) (survT_pos _ x).le)), survT_of_nonneg _ hx0]
  unfold survB
  simp only [Pi.add_apply]
  have hp2 : ((1 + x) ^ (-(2 / 3 : ℝ))) ^ 2 = (1 + x) ^ (-(4 / 3 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le,
      show -(2 / 3 : ℝ) * ((2 : ℕ) : ℝ) = -(4 / 3) by norm_num]
  have hp3 : (1 + x) * ((1 + x) ^ (-(2 / 3 : ℝ))) ^ 3 = (1 + x)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le,
      show -(2 / 3 : ℝ) * ((3 : ℕ) : ℝ) = -2 by norm_num, Real.rpow_neg hA.le, Real.rpow_two]
    field_simp
  have hq3 : (logE x ^ (-(1 / 2 : ℝ))) ^ 3 = logE x ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le,
      show -(1 / 2 : ℝ) * ((3 : ℕ) : ℝ) = -(3 / 2) by norm_num]
  have hq1 : logE x ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_logE hx0) (by norm_num)
  have hq0 : 0 ≤ logE x ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hL.le _
  have hr0 : 0 ≤ logE x ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hL.le _
  have hI := inv_one_add_le hx0
  set p := (1 + x) ^ (-(2 / 3 : ℝ)) with hp
  set q := logE x ^ (-(1 / 2 : ℝ)) with hq
  set k := kB (1 / 2) x with hkdef
  set C := kB (1 / 2) (Real.exp 3) with hCdef
  have hq2 : p ^ 2 * q ^ 2 ≤ p ^ 2 := by
    have : q ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg p]
  calc p * q * (2 * k * (p * q)) = 2 * k * (p ^ 2 * q ^ 2) := by ring
    _ ≤ 2 * (C + 6 * ((1 + x) * p * q)) * (p ^ 2 * q ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 2 * C * (p ^ 2 * q ^ 2) + 12 * ((1 + x) * p ^ 3) * q ^ 3 := by ring
    _ ≤ 2 * C * p ^ 2 + 12 * ((1 + x) * p ^ 3) * q ^ 3 := by
        have := mul_le_mul_of_nonneg_left hq2 (by linarith : (0 : ℝ) ≤ 2 * C)
        linarith
    _ = 2 * C * (1 + x) ^ (-(4 / 3 : ℝ)) + 12 * ((1 + x)⁻¹ * logE x ^ (-(3 / 2 : ℝ))) := by
        rw [hp2, hp3, hq3]; ring
    _ ≤ 2 * C * (1 + x) ^ (-(4 / 3 : ℝ)) +
        12 * Real.exp 1 * ((Real.exp 1 + x)⁻¹ * logE x ^ (-(3 / 2 : ℝ))) := by
        nlinarith [mul_le_mul_of_nonneg_right hI hr0]

/-! ### A discrete law: (R2) without (R1)

`P(X = x_n) = 2^{-n}` (`n ≥ 1`), `x_n = 2^{3n/2} n^{-q}` with `q = 5/4`, written as
`x_n = y_n^{3/2}`, `y_n = 2^n n^{-5/6}`. -/

/-- `y_n = 2^n n^{-5/6}` (`y_0 = 0`). -/
noncomputable def yD (n : ℕ) : ℝ := (2 : ℝ) ^ n * (n : ℝ) ^ (-(5 / 6 : ℝ))

/-- The support points `x_n = y_n^{3/2} = 2^{3n/2} n^{-5/4}` (`x_0 = 0`). -/
noncomputable def xD (n : ℕ) : ℝ := yD n ^ ((3 : ℝ) / 2)

lemma yD_nonneg (n : ℕ) : 0 ≤ yD n :=
  mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg n) _)

lemma xD_nonneg (n : ℕ) : 0 ≤ xD n := Real.rpow_nonneg (yD_nonneg n) _

lemma yD_zero : yD 0 = 0 := by
  rw [yD, Nat.cast_zero, Real.zero_rpow (by norm_num), mul_zero]

lemma xD_zero : xD 0 = 0 := by
  rw [xD, yD_zero, Real.zero_rpow (by norm_num)]

lemma yD_le_succ (n : ℕ) : yD n ≤ yD (n + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [yD_zero]; exact yD_nonneg 1
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    unfold yD
    push_cast
    have h1 : (2 * (n : ℝ)) ^ (-(5 / 6 : ℝ)) ≤ ((n : ℝ) + 1) ^ (-(5 / 6 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
    have h2 : (2 * (n : ℝ)) ^ (-(5 / 6 : ℝ)) = 2 ^ (-(5 / 6 : ℝ)) * (n : ℝ) ^ (-(5 / 6 : ℝ)) :=
      Real.mul_rpow (by norm_num) (by linarith)
    have h3 : (2 : ℝ)⁻¹ ≤ 2 ^ (-(5 / 6 : ℝ)) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h4 : 0 ≤ (n : ℝ) ^ (-(5 / 6 : ℝ)) := Real.rpow_nonneg (by linarith) _
    have h5 : (0 : ℝ) < 2 ^ n := by positivity
    have h6 : (n : ℝ) ^ (-(5 / 6 : ℝ)) ≤ 2 * ((n : ℝ) + 1) ^ (-(5 / 6 : ℝ)) := by
      have := mul_le_mul_of_nonneg_right h3 h4
      rw [← h2] at this
      have h7 : (2 : ℝ)⁻¹ * (n : ℝ) ^ (-(5 / 6 : ℝ)) * 2 = (n : ℝ) ^ (-(5 / 6 : ℝ)) := by
        field_simp
      linarith
    have := mul_le_mul_of_nonneg_left h6 h5.le
    rw [pow_succ]
    linarith

lemma yD_mono : Monotone yD := monotone_nat_of_le_succ yD_le_succ

lemma xD_mono : Monotone xD := fun a b h =>
  Real.rpow_le_rpow (yD_nonneg a) (yD_mono h) (by norm_num)

lemma exists_lt_xD (t : ℝ) : ∃ n, t < xD n := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * max t 1)
  refine ⟨2 * m, ?_⟩
  have ht1 := le_max_left t 1
  have h11 := le_max_right t 1
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have h2m : (1 : ℝ) ≤ 2 * m := by linarith
  have a1 : (2 * (m : ℝ))⁻¹ ≤ (2 * (m : ℝ)) ^ (-(5 / 6 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le h2m (by norm_num)
  have a0 : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self.le
  have a2 : (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * m) := by
    rw [pow_mul']
    exact pow_le_pow_left₀ (Nat.cast_nonneg m) a0 2
  have hy : (m : ℝ) / 2 ≤ yD (2 * m) := by
    unfold yD
    push_cast
    have e : (m : ℝ) / 2 = (m : ℝ) ^ 2 * (2 * (m : ℝ))⁻¹ := by
      field_simp
    rw [e]
    exact mul_le_mul a2 a1 (inv_nonneg.2 (by linarith)) (by positivity)
  have hy1 : 1 ≤ yD (2 * m) := by linarith
  have hxy : yD (2 * m) ≤ xD (2 * m) := by
    unfold xD
    calc yD (2 * m) = yD (2 * m) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ yD (2 * m) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num)
  linarith

/-- The discrete law `P(X = x_n) = 2^{-n}`, `x_n = 2^{3n/2} n^{-5/4}`, `n ≥ 1`. -/
noncomputable def lawD : Measure ℝ :=
  Measure.sum fun k : ℕ => ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) • Measure.dirac (xD (k + 1))

lemma lawD_apply {s : Set ℝ} (hs : MeasurableSet s) :
    lawD s = ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) * s.indicator 1 (xD (k + 1)) := by
  rw [lawD, Measure.sum_apply _ hs]
  congr 1
  funext k
  rw [Measure.smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]

lemma tsum_two_inv_tail (j : ℕ) :
    ∑' k : ℕ, (if j ≤ k then (2⁻¹ : ℝ≥0∞) ^ (k + 1) else 0) = 2⁻¹ ^ j := by
  have h := Summable.sum_add_tsum_nat_add'
    (f := fun k : ℕ => if j ≤ k then (2⁻¹ : ℝ≥0∞) ^ (k + 1) else 0) (k := j) ENNReal.summable
  beta_reduce at h
  rw [← h]
  have h1 : ∑ i ∈ Finset.range j, (if j ≤ i then (2⁻¹ : ℝ≥0∞) ^ (i + 1) else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [not_le.2 (Finset.mem_range.1 hi)]
  have h2 : ∑' i : ℕ, (if j ≤ i + j then (2⁻¹ : ℝ≥0∞) ^ (i + j + 1) else 0) =
      ∑' i : ℕ, 2⁻¹ ^ j * 2⁻¹ ^ (i + 1) := by
    congr 1
    funext i
    simp only [Nat.le_add_left, ↓reduceIte]
    ring
  rw [h1, h2, zero_add, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one,
    ENNReal.one_sub_inv_two, inv_inv, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
    mul_one]

instance : IsProbabilityMeasure lawD := by
  constructor
  rw [lawD_apply MeasurableSet.univ]
  have h := tsum_two_inv_tail 0
  simp only [zero_le, ↓reduceIte, pow_zero] at h
  simpa using h

lemma lawD_Ioi_le {j : ℕ} {t : ℝ} (ht : xD j ≤ t) : lawD (Ioi t) ≤ (2⁻¹ : ℝ≥0∞) ^ j := by
  rw [lawD_apply measurableSet_Ioi, ← tsum_two_inv_tail j]
  refine ENNReal.tsum_le_tsum fun k => ?_
  by_cases hm : xD (k + 1) ∈ Ioi t
  · have hjk : j ≤ k := by
      by_contra hjk
      have := xD_mono (show k + 1 ≤ j by omega)
      exact absurd (lt_of_lt_of_le (mem_Ioi.1 hm) (le_trans this ht)) (lt_irrefl _)
    simp [hm, hjk]
  · simp [hm]

lemma one_sub_cdf_lawD (t : ℝ) : 1 - cdf lawD t = lawD.real (Ioi t) := by
  have h : cdf lawD t = lawD.real (Iic t) := cdf_eq_real _ _
  rw [h, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]

lemma lawD_real_Ioi_le {j : ℕ} {t : ℝ} (ht : xD j ≤ t) : lawD.real (Ioi t) ≤ (2⁻¹ : ℝ) ^ j := by
  rw [measureReal_def]
  have := ENNReal.toReal_mono (by simp : (2⁻¹ : ℝ≥0∞) ^ j ≠ ⊤) (lawD_Ioi_le ht)
  simpa using this

lemma two_inv_pow_rpow_mul_xD (j : ℕ) :
    ((2⁻¹ : ℝ) ^ j) ^ ((3 : ℝ) / 2) * xD (j + 1) =
      2 ^ ((3 : ℝ) / 2) * ((j : ℝ) + 1) ^ (-(5 / 4 : ℝ)) := by
  have hj : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
  have h0 : (2⁻¹ : ℝ) ^ j * 2 ^ j = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
  have h1 : (2⁻¹ : ℝ) ^ j * yD (j + 1) = 2 * ((j : ℝ) + 1) ^ (-(5 / 6 : ℝ)) := by
    unfold yD
    push_cast
    calc (2⁻¹ : ℝ) ^ j * (2 ^ (j + 1) * ((j : ℝ) + 1) ^ (-(5 / 6 : ℝ)))
        = ((2⁻¹ : ℝ) ^ j * 2 ^ j) * 2 * ((j : ℝ) + 1) ^ (-(5 / 6 : ℝ)) := by ring
      _ = 2 * ((j : ℝ) + 1) ^ (-(5 / 6 : ℝ)) := by rw [h0, one_mul]
  unfold xD
  rw [← Real.mul_rpow (by positivity) (yD_nonneg _), h1,
    Real.mul_rpow (by norm_num) (Real.rpow_nonneg hj _), ← Real.rpow_mul hj,
    show -(5 / 6 : ℝ) * (3 / 2) = -(5 / 4) by norm_num]

lemma lintegral_piece_lawD (j : ℕ) :
    ∫⁻ t in Ico (xD j) (xD (j + 1)), ENNReal.ofReal (lawD.real (Ioi t) ^ ((3 : ℝ) / 2)) ≤
      ENNReal.ofReal (2 ^ ((3 : ℝ) / 2) * ((j : ℝ) + 1) ^ (-(5 / 4 : ℝ))) := by
  have hc : 0 ≤ ((2⁻¹ : ℝ) ^ j) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  calc ∫⁻ t in Ico (xD j) (xD (j + 1)), ENNReal.ofReal (lawD.real (Ioi t) ^ ((3 : ℝ) / 2))
      ≤ ∫⁻ _ in Ico (xD j) (xD (j + 1)), ENNReal.ofReal (((2⁻¹ : ℝ) ^ j) ^ ((3 : ℝ) / 2)) :=
        setLIntegral_mono measurable_const fun t ht => ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow measureReal_nonneg (lawD_real_Ioi_le ht.1) (by norm_num))
    _ = ENNReal.ofReal (((2⁻¹ : ℝ) ^ j) ^ ((3 : ℝ) / 2)) * ENNReal.ofReal (xD (j + 1) - xD j) := by
        rw [setLIntegral_const, Real.volume_Ico]
    _ ≤ ENNReal.ofReal (((2⁻¹ : ℝ) ^ j) ^ ((3 : ℝ) / 2) * xD (j + 1)) := by
        rw [← ENNReal.ofReal_mul hc]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (by linarith [xD_nonneg j]) hc)
    _ = ENNReal.ofReal (2 ^ ((3 : ℝ) / 2) * ((j : ℝ) + 1) ^ (-(5 / 4 : ℝ))) := by
        rw [two_inv_pow_rpow_mul_xD]

/-- (R2) holds for the discrete law. -/
theorem condC2_lawD : CondC2 lawD := by
  unfold CondC2
  simp_rw [one_sub_cdf_lawD]
  have hmeas : Measurable fun t : ℝ => lawD.real (Ioi t) ^ ((3 : ℝ) / 2) :=
    (Antitone.measurable fun a b h => measureReal_mono (Ioi_subset_Ioi h)).pow_const _
  rw [integrableOn_Ioi_iff_lintegral hmeas fun t _ => Real.rpow_nonneg measureReal_nonneg _]
  have hcover : Ioi (0 : ℝ) ⊆ ⋃ j : ℕ, Ico (xD j) (xD (j + 1)) := by
    intro t ht
    classical
    have hex : ∃ n, t < xD n := exists_lt_xD t
    have hn : t < xD (Nat.find hex) := Nat.find_spec hex
    have hn0 : Nat.find hex ≠ 0 := by
      intro h0
      rw [h0, xD_zero] at hn
      exact absurd (mem_Ioi.1 ht) (not_lt.2 hn.le)
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    refine mem_iUnion.2 ⟨j, ?_, ?_⟩
    · exact not_lt.1 (Nat.find_min hex (show j < Nat.find hex by omega))
    · rw [hj] at hn; exact hn
  have hs : Summable fun j : ℕ => 2 ^ ((3 : ℝ) / 2) * ((j : ℝ) + 1) ^ (-(5 / 4 : ℝ)) := by
    have h1 := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-(5 / 4 : ℝ))) 1).2
      (Real.summable_nat_rpow.2 (by norm_num))
    exact (h1.congr fun n => by push_cast; rfl).mul_left _
  calc ∫⁻ t in Ioi 0, ENNReal.ofReal (lawD.real (Ioi t) ^ ((3 : ℝ) / 2))
      ≤ ∫⁻ t in ⋃ j : ℕ, Ico (xD j) (xD (j + 1)),
          ENNReal.ofReal (lawD.real (Ioi t) ^ ((3 : ℝ) / 2)) := lintegral_mono_set hcover
    _ ≤ ∑' j : ℕ, ∫⁻ t in Ico (xD j) (xD (j + 1)),
          ENNReal.ofReal (lawD.real (Ioi t) ^ ((3 : ℝ) / 2)) := lintegral_iUnion_le _ _
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (2 ^ ((3 : ℝ) / 2) * ((j : ℝ) + 1) ^ (-(5 / 4 : ℝ))) :=
        ENNReal.tsum_le_tsum lintegral_piece_lawD
    _ = ENNReal.ofReal (∑' j : ℕ, 2 ^ ((3 : ℝ) / 2) * ((j : ℝ) + 1) ^ (-(5 / 4 : ℝ))) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hs).symm
    _ < ∞ := ENNReal.ofReal_lt_top

/-- (R1) fails for the discrete law: `E[X^{2/3}] = ∑ 2^{-n} x_n^{2/3} = ∑ n^{-5/6} = ∞`. -/
theorem not_condC1_lawD : ¬ CondC1 lawD := by
  intro h
  unfold CondC1 at h
  have hlt := h.lintegral_lt_top
  rw [lawD, lintegral_sum_measure] at hlt
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul] at hlt
  have hterm : ∀ k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) *
      ENNReal.ofReal (max (xD (k + 1)) 0 ^ ((2 : ℝ) / 3)) =
      ENNReal.ofReal (((k : ℝ) + 1) ^ (-(5 / 6 : ℝ))) := by
    intro k
    have e1 : (2⁻¹ : ℝ≥0∞) ^ (k + 1) = ENNReal.ofReal ((2⁻¹ : ℝ) ^ (k + 1)) := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp
    have e2 : max (xD (k + 1)) 0 ^ ((2 : ℝ) / 3) = yD (k + 1) := by
      rw [max_eq_left (xD_nonneg _), xD, ← Real.rpow_mul (yD_nonneg _),
        show (3 : ℝ) / 2 * (2 / 3) = 1 by norm_num, Real.rpow_one]
    rw [e1, e2, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold yD
    push_cast
    have h0 : (2⁻¹ : ℝ) ^ (k + 1) * 2 ^ (k + 1) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
    calc (2⁻¹ : ℝ) ^ (k + 1) * (2 ^ (k + 1) * ((k : ℝ) + 1) ^ (-(5 / 6 : ℝ)))
        = ((2⁻¹ : ℝ) ^ (k + 1) * 2 ^ (k + 1)) * ((k : ℝ) + 1) ^ (-(5 / 6 : ℝ)) := by ring
      _ = ((k : ℝ) + 1) ^ (-(5 / 6 : ℝ)) := by rw [h0, one_mul]
  simp only [hterm] at hlt
  have h2 : Summable fun k : ℕ => ((k : ℝ) + 1) ^ (-(5 / 6 : ℝ)) :=
    (ENNReal.summable_toReal hlt.ne).congr fun k =>
      ENNReal.toReal_ofReal (Real.rpow_nonneg (by positivity) _)
  have h3 : Summable fun n : ℕ => (((n + 1 : ℕ) : ℝ)) ^ (-(5 / 6 : ℝ)) :=
    h2.congr fun n => by push_cast; rfl
  have h4 := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-(5 / 6 : ℝ))) 1).1 h3
  exact absurd (Real.summable_nat_rpow.1 h4) (by norm_num)

end TailsStrict

open Set MeasureTheory ProbabilityTheory TailsStrict

/-! ### The three non-implications -/

/-- `(R2) ⇏ (R1)`: the discrete law `P(X = 2^{3n/2} n^{-5/4}) = 2^{-n}`, `n ≥ 1`. -/
theorem exists_condC2_not_condC1 :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ CondC2 μ ∧ ¬ CondC1 μ :=
  ⟨lawD, inferInstance, condC2_lawD, not_condC1_lawD⟩

/-- `(R3) ⇏ (R2)`: the law `μ_{1/2}`. -/
theorem exists_condC3_not_condC2 :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ CondC3 μ ∧ ¬ CondC2 μ :=
  ⟨lawB (1 / 2), inferInstance, condC3_lawB_half, not_condC2_lawB (by norm_num) (by norm_num)⟩

/-- `(C4) ⇏ (R3)`: the law `μ_{1/3}`. -/
theorem exists_condC4_not_condC3 :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ CondC4 μ ∧ ¬ CondC3 μ :=
  ⟨lawB (1 / 3), inferInstance, condC4_lawB _ (by norm_num), not_condC3_lawB (by norm_num) le_rfl⟩

end QuantileProcess.IntegratedQuantile
