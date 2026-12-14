/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.TailsDefs
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Tail lemmas and the ordering of the tail conditions

For a cdf `F` with survival function `F̄ = 1 - F` and `K = intSurvivalFn F`, `K(x) = ∫_0^x F̄`:

* `three_halves`: for `Ḡ ≥ 0` nonincreasing on `[0, ∞)` with `∫_0^∞ Ḡ^{3/2} < ∞`,
  `x^{2/3} Ḡ(x) → 0` and `x^{-1/3} ∫_0^x Ḡ → 0`.
* `k_square`: for a random variable `X₀` with law `P.map X₀`,
  `E[K(X₊)²] = 2 ∫_0^∞ K F̄²` (in `ℝ≥0∞`), and if this is finite then `x^{2/3} F̄(x) → 0`,
  `x^{-1/3} K(x) → 0`, `x^{1/3} ∫_x^∞ F̄² → 0` and `∫_0^∞ F̄² < ∞`.
* `condC1_imp_condC2`, `condC2_imp_condC3`, `condC3_imp_condC4`: the chain of implications
  (R1) ⇒ (R2) ⇒ (R3) ⇒ (C4) for a probability law `μ` on `ℝ`.

The moment identities `E[X₊^p] = p ∫_0^∞ x^{p-1} F̄(x) dx` and `E[K(X₊)²] = 2 ∫_0^∞ K F̄²` are
obtained from the layer-cake formula `lintegral_comp_eq_lintegral_meas_lt_mul`.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

/-! ### Real-variable tools -/

/-- `∫_{x/2}^x f → 0` as `x → ∞` for `f` integrable on `(0, ∞)`. -/
theorem tendsto_integral_half_window {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    Tendsto (fun x => ∫ t in x / 2..x, f t) atTop (𝓝 0) := by
  have h1 := intervalIntegral_tendsto_integral_Ioi 0 hf tendsto_id
  have h2 := intervalIntegral_tendsto_integral_Ioi 0 hf
    (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have h3 := h1.sub h2
  rw [sub_self] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hi : ∀ b, 0 ≤ b → IntervalIntegrable f volume 0 b := fun b hb =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr (hf.mono_set Ioc_subset_Ioi_self)
  exact intervalIntegral.integral_interval_sub_left (hi x hx.le) (hi (x / 2) (by positivity))

/-- A lower bound on a window integral by a constant lower bound of the integrand. -/
theorem half_mul_le_integral_window {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) {x c : ℝ}
    (hx : 0 < x) (h : ∀ t ∈ Icc (x / 2) x, c ≤ f t) : x / 2 * c ≤ ∫ t in x / 2..x, f t := by
  have hle : x / 2 ≤ x := by linarith
  have hi : IntervalIntegrable f volume (x / 2) x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr
      (hf.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by positivity))))
  have := intervalIntegral.integral_mono_on hle intervalIntegrable_const hi h
  rwa [intervalIntegral.integral_const, smul_eq_mul, show x - x / 2 = x / 2 by ring] at this

/-- From `t^{2/3} y ≤ ε` to `y ≤ ε t^{-2/3}`. -/
theorem le_mul_rpow_of_rpow_mul_le {t y ε : ℝ} (ht : 0 < t) (h : t ^ ((2 : ℝ) / 3) * y ≤ ε) :
    y ≤ ε * t ^ (-(2 : ℝ) / 3) := by
  have e : t ^ (-(2 : ℝ) / 3) * t ^ ((2 : ℝ) / 3) = 1 := by
    rw [← Real.rpow_add ht]; norm_num
  calc y = t ^ (-(2 : ℝ) / 3) * (t ^ ((2 : ℝ) / 3) * y) := by rw [← mul_assoc, e, one_mul]
    _ ≤ t ^ (-(2 : ℝ) / 3) * ε := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg ht.le _)
    _ = ε * t ^ (-(2 : ℝ) / 3) := mul_comm _ _

/-- If `G ≥ 0` on `[0, ∞)` and `x^{2/3} G(x) → 0`, then `x^{-1/3} ∫_0^x G → 0`. -/
theorem tendsto_rpow_neg_third_mul_integral {G : ℝ → ℝ} (hnn : ∀ x, 0 ≤ x → 0 ≤ G x)
    (hii : ∀ x, 0 ≤ x → IntervalIntegrable G volume 0 x)
    (h : Tendsto (fun x => x ^ ((2 : ℝ) / 3) * G x) atTop (𝓝 0)) :
    Tendsto (fun x => x ^ (-(1 : ℝ) / 3) * ∫ t in (0 : ℝ)..x, G t) atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [eventually_ge_atTop 0] with x hx
    exact ha.trans_le (mul_nonneg (Real.rpow_nonneg hx _)
      (intervalIntegral.integral_nonneg hx fun t ht => hnn t ht.1))
  · set ε := a / 6 with hεdef
    have hε : 0 < ε := by positivity
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp ((tendsto_order.mp h).2 ε hε)
    set M := max M₀ 1 with hMdef
    have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
    set C := ∫ t in (0 : ℝ)..M, G t with hCdef
    have hC : Tendsto (fun x : ℝ => x ^ (-(1 : ℝ) / 3) * C) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).mul_const C
      rw [zero_mul] at this
      refine this.congr' (Eventually.of_forall fun x => ?_)
      simp only [neg_div]
    filter_upwards [(tendsto_order.mp hC).2 (a / 2) (by positivity), eventually_ge_atTop M]
      with x hx1 hxM
    have hx : 0 < x := hM.trans_le hxM
    have hsplit : ∫ t in (0 : ℝ)..x, G t = C + ∫ t in M..x, G t := by
      rw [← intervalIntegral.integral_interval_sub_left (hii x hx.le) (hii M hM.le)]
      ring
    have hGMx : IntervalIntegrable G volume M x := (hii M hM.le).symm.trans (hii x hx.le)
    have hbound : ∀ t ∈ Icc M x, G t ≤ ε * t ^ (-(2 : ℝ) / 3) := fun t ht =>
      le_mul_rpow_of_rpow_mul_le (hM.trans_le ht.1)
        (hM₀ t ((le_max_left _ _).trans ht.1)).le
    have hint : ∫ t in M..x, G t ≤ ε * (3 * x ^ ((1 : ℝ) / 3)) := by
      calc ∫ t in M..x, G t ≤ ∫ t in M..x, ε * t ^ (-(2 : ℝ) / 3) :=
            intervalIntegral.integral_mono_on hxM hGMx
              ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul ε) hbound
        _ = ε * ((x ^ ((1 : ℝ) / 3) - M ^ ((1 : ℝ) / 3)) / (1 / 3)) := by
            rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
              show -(2 : ℝ) / 3 + 1 = 1 / 3 by norm_num]
        _ ≤ ε * (3 * x ^ ((1 : ℝ) / 3)) := by
            apply mul_le_mul_of_nonneg_left _ hε.le
            have := Real.rpow_nonneg hM.le ((1 : ℝ) / 3)
            have e : (x ^ ((1 : ℝ) / 3) - M ^ ((1 : ℝ) / 3)) / (1 / 3) =
                3 * (x ^ ((1 : ℝ) / 3) - M ^ ((1 : ℝ) / 3)) := by ring
            rw [e]; linarith
    have hxx : x ^ (-(1 : ℝ) / 3) * x ^ ((1 : ℝ) / 3) = 1 := by
      rw [← Real.rpow_add hx]; norm_num
    have hpos : 0 ≤ x ^ (-(1 : ℝ) / 3) := Real.rpow_nonneg hx.le _
    calc x ^ (-(1 : ℝ) / 3) * ∫ t in (0 : ℝ)..x, G t
        = x ^ (-(1 : ℝ) / 3) * C + x ^ (-(1 : ℝ) / 3) * ∫ t in M..x, G t := by
          rw [hsplit]; ring
      _ ≤ x ^ (-(1 : ℝ) / 3) * C + x ^ (-(1 : ℝ) / 3) * (ε * (3 * x ^ ((1 : ℝ) / 3))) := by
          gcongr
      _ = x ^ (-(1 : ℝ) / 3) * C + 3 * ε := by
          rw [show x ^ (-(1 : ℝ) / 3) * (ε * (3 * x ^ ((1 : ℝ) / 3))) =
            3 * ε * (x ^ (-(1 : ℝ) / 3) * x ^ ((1 : ℝ) / 3)) by ring, hxx, mul_one]
      _ < a := by rw [hεdef]; linarith

/-! ### The three-halves lemma -/

/-- Let `Ḡ` be nonnegative and nonincreasing on `[0, ∞)` with
`∫_0^∞ Ḡ^{3/2} < ∞`. Then `x^{2/3} Ḡ(x) → 0` and `x^{-1/3} ∫_0^x Ḡ → 0` as `x → ∞`. -/
theorem three_halves {G : ℝ → ℝ} (hmono : AntitoneOn G (Ici 0)) (hnn : ∀ x, 0 ≤ x → 0 ≤ G x)
    (hint : IntegrableOn (fun x => G x ^ ((3 : ℝ) / 2)) (Ioi 0)) :
    Tendsto (fun x => x ^ ((2 : ℝ) / 3) * G x) atTop (𝓝 0) ∧
      Tendsto (fun x => x ^ (-(1 : ℝ) / 3) * ∫ t in (0 : ℝ)..x, G t) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x => x ^ ((2 : ℝ) / 3) * G x) atTop (𝓝 0) := by
    -- `x Ḡ(x)^{3/2} ≤ 2 ∫_{x/2}^x Ḡ^{3/2} → 0`
    have hw := (tendsto_integral_half_window hint).const_mul 2
    rw [mul_zero] at hw
    have hh : Tendsto (fun x => x * G x ^ ((3 : ℝ) / 2)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hw ?_ ?_
      · filter_upwards [eventually_ge_atTop 0] with x hx
        exact mul_nonneg hx (Real.rpow_nonneg (hnn x hx) _)
      · filter_upwards [eventually_gt_atTop 0] with x hx
        have := half_mul_le_integral_window hint hx (c := G x ^ ((3 : ℝ) / 2)) fun t ht => by
          have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
          exact Real.rpow_le_rpow (hnn x hx.le)
            (hmono (mem_Ici.mpr ht0) (mem_Ici.mpr hx.le) ht.2) (by norm_num)
        linarith
    have hr := hh.rpow_const (p := (2 : ℝ) / 3) (Or.inr (by norm_num))
    rw [Real.zero_rpow (by norm_num)] at hr
    refine hr.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [Real.mul_rpow hx (Real.rpow_nonneg (hnn x hx) _), ← Real.rpow_mul (hnn x hx)]
    norm_num
  refine ⟨h1, tendsto_rpow_neg_third_mul_integral hnn (fun x hx => ?_) h1⟩
  refine AntitoneOn.intervalIntegrable (hmono.mono ?_)
  rw [uIcc_of_le hx]
  exact Icc_subset_Ici_self

/-! ### Properties of `F̄ = 1 - F` and `K` for a cdf `F` -/

section CDF

variable {F : ℝ → ℝ}

theorem _root_.QuantileProcess.Core.IsCDF.fbar_nonneg (hF : IsCDF F) (x : ℝ) : 0 ≤ 1 - F x :=
  sub_nonneg.mpr (hF.le_one x)

theorem _root_.QuantileProcess.Core.IsCDF.fbar_le_one (hF : IsCDF F) (x : ℝ) : 1 - F x ≤ 1 := by
  linarith [hF.nonneg x]

theorem _root_.QuantileProcess.Core.IsCDF.antitone_fbar (hF : IsCDF F) : Antitone fun x => 1 - F x :=
  fun _ _ hab => sub_le_sub_left (hF.mono hab) 1

theorem _root_.QuantileProcess.Core.IsCDF.measurable_fbar (hF : IsCDF F) : Measurable fun x => 1 - F x :=
  hF.antitone_fbar.measurable

theorem _root_.QuantileProcess.Core.IsCDF.intervalIntegrable_fbar (hF : IsCDF F) (a b : ℝ) :
    IntervalIntegrable (fun x => 1 - F x) volume a b :=
  hF.antitone_fbar.intervalIntegrable

theorem _root_.QuantileProcess.Core.IsCDF.continuous_intSurvivalFn (hF : IsCDF F) : Continuous (intSurvivalFn F) :=
  intervalIntegral.continuous_primitive (fun a b => hF.intervalIntegrable_fbar a b) 0

theorem _root_.QuantileProcess.Core.IsCDF.intSurvivalFn_nonneg (hF : IsCDF F) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ intSurvivalFn F x :=
  intervalIntegral.integral_nonneg hx fun t _ => hF.fbar_nonneg t

/-- `K(x) ≥ x F̄(x)` for `x ≥ 0`. -/
theorem _root_.QuantileProcess.Core.IsCDF.mul_fbar_le_intSurvivalFn (hF : IsCDF F) {x : ℝ} (hx : 0 ≤ x) :
    x * (1 - F x) ≤ intSurvivalFn F x := by
  have h := intervalIntegral.integral_mono_on hx intervalIntegrable_const
    (hF.intervalIntegrable_fbar 0 x) (fun t ht => hF.antitone_fbar ht.2)
  rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h

/-- `K(z)² = 2 ∫_0^z K F̄` for `z ≥ 0`. -/
theorem _root_.QuantileProcess.Core.IsCDF.intSurvivalFn_sq_eq (hF : IsCDF F) {z : ℝ} (hz : 0 ≤ z) :
    intSurvivalFn F z ^ 2 = ∫ t in (0 : ℝ)..z, 2 * (intSurvivalFn F t * (1 - F t)) := by
  have hK := hF.continuous_intSurvivalFn
  have hd : ∀ x, HasDerivWithinAt (intSurvivalFn F) (1 - F x) (Ioi x) x := by
    intro x
    have := intervalIntegral.integral_hasDerivWithinAt_right (hF.intervalIntegrable_fbar 0 x)
      (s := Ici x) (t := Ioi x)
      hF.measurable_fbar.stronglyMeasurable.stronglyMeasurableAtFilter
      ((continuousWithinAt_const.sub (hF.rightCts x)).mono Ioi_subset_Ici_self)
    exact this.mono Ioi_subset_Ici_self
  have h2 : ∫ t in (0 : ℝ)..z, 2 * (intSurvivalFn F t * (1 - F t)) =
      intSurvivalFn F z * intSurvivalFn F z - intSurvivalFn F 0 * intSurvivalFn F 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hz
      (hK.mul hK).continuousOn (fun x _ => ?_) ?_
    · convert (hd x).mul (hd x) using 1
      ring
    · exact ((hF.intervalIntegrable_fbar 0 z).continuousOn_mul hK.continuousOn).const_mul 2
  have h0 : intSurvivalFn F 0 = 0 := intervalIntegral.integral_same
  rw [h2, h0]
  ring

/-- The tail limits of the `K F̄²` lemma, for a cdf `F` with `∫_0^∞ K F̄² < ∞`. -/
theorem _root_.QuantileProcess.Core.IsCDF.tendsto_of_integrableOn_intSurvivalFn_sq (hF : IsCDF F)
    (h : IntegrableOn (fun x => intSurvivalFn F x * (1 - F x) ^ 2) (Ioi 0)) :
    Tendsto (fun x => x ^ ((2 : ℝ) / 3) * (1 - F x)) atTop (𝓝 0) ∧
      Tendsto (fun x => x ^ (-(1 : ℝ) / 3) * intSurvivalFn F x) atTop (𝓝 0) ∧
      Tendsto (fun x => x ^ ((1 : ℝ) / 3) * ∫ t in Ioi x, (1 - F t) ^ 2) atTop (𝓝 0) ∧
      IntegrableOn (fun x => (1 - F x) ^ 2) (Ioi 0) := by
  have hb := hF.fbar_nonneg
  -- `x^{2/3} F̄(x) → 0`, from `x² F̄(x)³ ≤ 4 ∫_{x/2}^x K F̄²`
  have ha : Tendsto (fun x => x ^ ((2 : ℝ) / 3) * (1 - F x)) atTop (𝓝 0) := by
    have hw := (tendsto_integral_half_window h).const_mul 4
    rw [mul_zero] at hw
    have hh : Tendsto (fun x => x ^ 2 * (1 - F x) ^ 3) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hw ?_ ?_
      · filter_upwards [eventually_ge_atTop 0] with x hx
        exact mul_nonneg (pow_nonneg hx 2) (pow_nonneg (hb x) 3)
      · filter_upwards [eventually_gt_atTop 0] with x hx
        have := half_mul_le_integral_window h hx (c := x / 2 * (1 - F x) ^ 3) fun t ht => by
          have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
          have hft : 1 - F x ≤ 1 - F t := hF.antitone_fbar ht.2
          have hK : x / 2 * (1 - F x) ≤ intSurvivalFn F t :=
            le_trans (mul_le_mul ht.1 hft (hb x) ht0) (hF.mul_fbar_le_intSurvivalFn ht0)
          have hsq : (1 - F x) ^ 2 ≤ (1 - F t) ^ 2 := pow_le_pow_left₀ (hb x) hft 2
          calc x / 2 * (1 - F x) ^ 3 = (x / 2 * (1 - F x)) * (1 - F x) ^ 2 := by ring
            _ ≤ intSurvivalFn F t * (1 - F t) ^ 2 :=
                mul_le_mul hK hsq (pow_nonneg (hb x) 2) (hF.intSurvivalFn_nonneg ht0)
        nlinarith
    have hr := hh.rpow_const (p := (1 : ℝ) / 3) (Or.inr (by norm_num))
    rw [Real.zero_rpow (by norm_num)] at hr
    refine hr.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [Real.mul_rpow (pow_nonneg hx 2) (pow_nonneg (hb x) 3), ← Real.rpow_natCast x 2,
      ← Real.rpow_natCast (1 - F x) 3, ← Real.rpow_mul hx, ← Real.rpow_mul (hb x)]
    norm_num
  have hK : Tendsto (fun x => x ^ (-(1 : ℝ) / 3) * intSurvivalFn F x) atTop (𝓝 0) :=
    tendsto_rpow_neg_third_mul_integral (fun x _ => hb x)
      (fun x _ => hF.intervalIntegrable_fbar 0 x) ha
  -- the pointwise bound `F̄(t)² ≤ δ t^{-4/3}` where `t^{2/3} F̄(t) ≤ δ ≤ 1`
  have hsqb : ∀ t δ, 0 < t → δ ≤ 1 → t ^ ((2 : ℝ) / 3) * (1 - F t) ≤ δ →
      (1 - F t) ^ 2 ≤ δ * t ^ (-(4 : ℝ) / 3) := by
    intro t δ ht hδ1 hδ
    have h1 := le_mul_rpow_of_rpow_mul_le ht hδ
    have hδ0 : 0 ≤ δ := le_trans (mul_nonneg (Real.rpow_nonneg ht.le _) (hb t)) hδ
    have h2 : (1 - F t) ^ 2 ≤ (δ * t ^ (-(2 : ℝ) / 3)) ^ 2 := pow_le_pow_left₀ (hb t) h1 2
    have e : (t ^ (-(2 : ℝ) / 3)) ^ 2 = t ^ (-(4 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num
    rw [mul_pow, e] at h2
    have h3 : δ ^ 2 ≤ δ := by nlinarith
    calc (1 - F t) ^ 2 ≤ δ ^ 2 * t ^ (-(4 : ℝ) / 3) := h2
      _ ≤ δ * t ^ (-(4 : ℝ) / 3) := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg ht.le _)
  have hmeas : Measurable fun x => (1 - F x) ^ 2 := hF.measurable_fbar.pow_const 2
  -- integrability of `F̄²` on `(0, ∞)`
  have hd : IntegrableOn (fun x => (1 - F x) ^ 2) (Ioi 0) := by
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp ((tendsto_order.mp ha).2 1 one_pos)
    set M := max M₀ 1 with hMdef
    have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
    rw [← Ioc_union_Ioi_eq_Ioi hM.le]
    refine IntegrableOn.union ?_ ?_
    · refine Integrable.mono' (g := fun _ => (1 : ℝ))
        ((continuous_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
        hmeas.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioc fun t _ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (hb t) (hF.fbar_le_one t)
    · refine Integrable.mono'
        ((integrableOn_Ioi_rpow_of_lt (a := -(4 : ℝ) / 3) (by norm_num) hM).const_mul 1)
        hmeas.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have ht : M < t := ht
      exact hsqb t 1 (hM.trans ht) le_rfl (hM₀ t ((le_max_left _ _).trans ht.le)).le
  refine ⟨ha, hK, ?_, hd⟩
  -- `x^{1/3} ∫_x^∞ F̄² → 0`
  rw [tendsto_order]
  refine ⟨fun a ha' => ?_, fun a ha' => ?_⟩
  · filter_upwards [eventually_ge_atTop 0] with x hx
    exact ha'.trans_le (mul_nonneg (Real.rpow_nonneg hx _)
      (setIntegral_nonneg measurableSet_Ioi fun t _ => sq_nonneg _))
  · set δ := min 1 (a / 6) with hδdef
    have hδ : 0 < δ := lt_min one_pos (by positivity)
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδa : δ ≤ a / 6 := min_le_right _ _
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp ((tendsto_order.mp ha).2 δ hδ)
    set M := max M₀ 1 with hMdef
    have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
    filter_upwards [eventually_ge_atTop M] with x hxM
    have hx : 0 < x := hM.trans_le hxM
    have hI : ∫ t in Ioi x, (1 - F t) ^ 2 ≤ ∫ t in Ioi x, δ * t ^ (-(4 : ℝ) / 3) :=
      setIntegral_mono_on (hd.mono_set (Ioi_subset_Ioi hx.le))
        ((integrableOn_Ioi_rpow_of_lt (by norm_num) hx).const_mul δ) measurableSet_Ioi
        fun t ht => hsqb t δ (hx.trans ht) hδ1
          (hM₀ t ((le_max_left _ _).trans (hxM.trans (le_of_lt ht)))).le
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hx,
      show -(4 : ℝ) / 3 + 1 = -(1 : ℝ) / 3 by norm_num] at hI
    have hxx : x ^ ((1 : ℝ) / 3) * x ^ (-(1 : ℝ) / 3) = 1 := by
      rw [← Real.rpow_add hx]; norm_num
    have hpos : 0 ≤ x ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hx.le _
    calc x ^ ((1 : ℝ) / 3) * ∫ t in Ioi x, (1 - F t) ^ 2
        ≤ x ^ ((1 : ℝ) / 3) * (δ * (-x ^ (-(1 : ℝ) / 3) / (-(1 : ℝ) / 3))) :=
          mul_le_mul_of_nonneg_left hI hpos
      _ = 3 * δ * (x ^ ((1 : ℝ) / 3) * x ^ (-(1 : ℝ) / 3)) := by ring
      _ = 3 * δ := by rw [hxx, mul_one]
      _ < a := by linarith

/-- (R1) ⇒ (R2), analytic form: `∫_0^∞ x^{-1/3} F̄ < ∞` implies `∫_0^∞ F̄^{3/2} < ∞`. -/
theorem _root_.QuantileProcess.Core.IsCDF.integrableOn_three_halves (hF : IsCDF F)
    (hI : IntegrableOn (fun t => t ^ (-(1 : ℝ) / 3) * (1 - F t)) (Ioi 0)) :
    IntegrableOn (fun t => (1 - F t) ^ ((3 : ℝ) / 2)) (Ioi 0) := by
  have hb := hF.fbar_nonneg
  -- `x^{2/3} F̄(x) ≤ 2 ∫_{x/2}^x t^{-1/3} F̄(t) → 0`
  have hlim : Tendsto (fun x => x ^ ((2 : ℝ) / 3) * (1 - F x)) atTop (𝓝 0) := by
    have hw := (tendsto_integral_half_window hI).const_mul 2
    rw [mul_zero] at hw
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hw ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with x hx
      exact mul_nonneg (Real.rpow_nonneg hx _) (hb x)
    · filter_upwards [eventually_gt_atTop 0] with x hx
      have := half_mul_le_integral_window hI hx (c := x ^ (-(1 : ℝ) / 3) * (1 - F x))
        fun t ht => by
          have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht.1
          exact mul_le_mul (Real.rpow_le_rpow_of_nonpos ht0 ht.2 (by norm_num))
            (hF.antitone_fbar ht.2) (hb x) (Real.rpow_nonneg ht0.le _)
      have e : x / 2 * (x ^ (-(1 : ℝ) / 3) * (1 - F x)) = x ^ ((2 : ℝ) / 3) * (1 - F x) / 2 := by
        rw [show (2 : ℝ) / 3 = 1 + -(1 : ℝ) / 3 by norm_num, Real.rpow_add hx, Real.rpow_one]
        ring
      linarith
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 1 one_pos)
  set M := max M₀ 1 with hMdef
  have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hmeas : Measurable fun t => (1 - F t) ^ ((3 : ℝ) / 2) := hF.measurable_fbar.pow_const _
  rw [← Ioc_union_Ioi_eq_Ioi hM.le]
  refine IntegrableOn.union ?_ ?_
  · refine Integrable.mono' (g := fun _ => (1 : ℝ))
      ((continuous_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
      hmeas.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioc fun t _ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hb t) _)]
    exact Real.rpow_le_one (hb t) (hF.fbar_le_one t) (by norm_num)
  · refine Integrable.mono' (hI.mono_set (Ioi_subset_Ioi hM.le))
      hmeas.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
    have ht : M < t := ht
    have ht0 : 0 < t := hM.trans ht
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hb t) _)]
    have h1 : 1 - F t ≤ 1 * t ^ (-(2 : ℝ) / 3) :=
      le_mul_rpow_of_rpow_mul_le ht0 (hM₀ t ((le_max_left _ _).trans ht.le)).le
    rw [one_mul] at h1
    have h2 : (1 - F t) ^ ((1 : ℝ) / 2) ≤ t ^ (-(1 : ℝ) / 3) := by
      calc (1 - F t) ^ ((1 : ℝ) / 2) ≤ (t ^ (-(2 : ℝ) / 3)) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow (hb t) h1 (by norm_num)
        _ = t ^ (-(1 : ℝ) / 3) := by rw [← Real.rpow_mul ht0.le]; norm_num
    have e3 : (1 - F t) ^ ((3 : ℝ) / 2) = (1 - F t) ^ ((1 : ℝ) / 2) * (1 - F t) := by
      rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.rpow_add' (hb t) (by norm_num),
        Real.rpow_one]
    rw [e3]
    exact mul_le_mul_of_nonneg_right h2 (hb t)

/-- (R2) ⇒ (R3), analytic form: `K F̄² ≤ M F̄^{3/2}` with `M = ∫_0^∞ F̄^{3/2}`. -/
theorem _root_.QuantileProcess.Core.IsCDF.integrableOn_intSurvivalFn_sq (hF : IsCDF F)
    (h2 : IntegrableOn (fun t => (1 - F t) ^ ((3 : ℝ) / 2)) (Ioi 0)) :
    IntegrableOn (fun x => intSurvivalFn F x * (1 - F x) ^ 2) (Ioi 0) := by
  have hb := hF.fbar_nonneg
  set M := ∫ x in Ioi 0, (1 - F x) ^ ((3 : ℝ) / 2) with hMdef
  have key : ∀ x, 0 < x → intSurvivalFn F x * (1 - F x) ^ 2 ≤ M * (1 - F x) ^ ((3 : ℝ) / 2) := by
    intro x hx
    have hii3 : IntervalIntegrable (fun t => (1 - F t) ^ ((3 : ℝ) / 2)) volume 0 x :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mpr (h2.mono_set Ioc_subset_Ioi_self)
    have hKx : intSurvivalFn F x * (1 - F x) ^ ((1 : ℝ) / 2) ≤ M := by
      calc intSurvivalFn F x * (1 - F x) ^ ((1 : ℝ) / 2)
          = ∫ t in (0 : ℝ)..x, (1 - F t) * (1 - F x) ^ ((1 : ℝ) / 2) :=
            (intervalIntegral.integral_mul_const _ _).symm
        _ ≤ ∫ t in (0 : ℝ)..x, (1 - F t) ^ ((3 : ℝ) / 2) := by
            refine intervalIntegral.integral_mono_on hx.le
              ((hF.intervalIntegrable_fbar 0 x).mul_const _) hii3 fun t ht => ?_
            rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add' (hb t) (by norm_num),
              Real.rpow_one]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (hb x) (hF.antitone_fbar ht.2) (by norm_num)) (hb t)
        _ = ∫ t in Ioc 0 x, (1 - F t) ^ ((3 : ℝ) / 2) := intervalIntegral.integral_of_le hx.le
        _ ≤ M := setIntegral_mono_set h2
            (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ => Real.rpow_nonneg (hb t) _)
            Ioc_subset_Ioi_self.eventuallyLE
    calc intSurvivalFn F x * (1 - F x) ^ 2
        = (intSurvivalFn F x * (1 - F x) ^ ((1 : ℝ) / 2)) * (1 - F x) ^ ((3 : ℝ) / 2) := by
          rw [mul_assoc, ← Real.rpow_add' (hb x) (by norm_num),
            show (1 : ℝ) / 2 + 3 / 2 = 2 by norm_num, Real.rpow_two]
      _ ≤ M * (1 - F x) ^ ((3 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hKx (Real.rpow_nonneg (hb x) _)
  have hmeas : Measurable fun x => intSurvivalFn F x * (1 - F x) ^ 2 :=
    hF.continuous_intSurvivalFn.measurable.mul (hF.measurable_fbar.pow_const 2)
  refine Integrable.mono' (h2.const_mul M) hmeas.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)
  have hx : 0 < x := hx
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hF.intSurvivalFn_nonneg hx.le) (sq_nonneg _))]
  exact key x hx

/-- Pointwise Young-type bound: `t^{r-1} y ≤ t y³ + t^{3r/2 - 2}` for `t > 0`, `y ≥ 0`. -/
theorem rpow_mul_le_add {t y r : ℝ} (ht : 0 < t) (hy : 0 ≤ y) :
    t ^ (r - 1) * y ≤ t * y ^ 3 + t ^ (3 * r / 2 - 2) := by
  rcases le_or_gt y (t ^ (r / 2 - 1)) with h | h
  · have h1 : t ^ (r - 1) * y ≤ t ^ (r - 1) * t ^ (r / 2 - 1) :=
      mul_le_mul_of_nonneg_left h (Real.rpow_nonneg ht.le _)
    rw [← Real.rpow_add ht, show r - 1 + (r / 2 - 1) = 3 * r / 2 - 2 by ring] at h1
    have : 0 ≤ t * y ^ 3 := by positivity
    linarith
  · have ha : 0 ≤ t ^ (r / 2 - 1) := Real.rpow_nonneg ht.le _
    have hsq : t ^ (r - 2) ≤ y ^ 2 := by
      have e : (t ^ (r / 2 - 1)) ^ 2 = t ^ (r - 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
        congr 1
        push_cast
        ring
      rw [← e]
      exact pow_le_pow_left₀ ha h.le 2
    have e : t ^ (r - 1) = t * t ^ (r - 2) := by
      rw [show r - 1 = 1 + (r - 2) by ring, Real.rpow_add ht, Real.rpow_one]
    have h1 : t ^ (r - 1) * y ≤ t * y ^ 3 := by
      rw [e, show t * y ^ 3 = t * y ^ 2 * y by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq ht.le) hy
    have : 0 ≤ t ^ (3 * r / 2 - 2) := Real.rpow_nonneg ht.le _
    linarith

/-- (R3) ⇒ (C4), analytic form: `∫_0^∞ K F̄² < ∞` implies `∫_0^∞ t^{r-1} F̄ < ∞` for
`r ∈ (0, 2/3)`. -/
theorem _root_.QuantileProcess.Core.IsCDF.integrableOn_rpow_fbar (hF : IsCDF F)
    (h3 : IntegrableOn (fun x => intSurvivalFn F x * (1 - F x) ^ 2) (Ioi 0)) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) (2 / 3)) :
    IntegrableOn (fun t => t ^ (r - 1) * (1 - F t)) (Ioi 0) := by
  have hb := hF.fbar_nonneg
  have hmeas : Measurable fun t : ℝ => t ^ (r - 1) * (1 - F t) :=
    (measurable_id.pow_const _).mul hF.measurable_fbar
  have hx3 : IntegrableOn (fun x => x * (1 - F x) ^ 3) (Ioi 0) := by
    refine Integrable.mono' h3
      (measurable_id.mul (hF.measurable_fbar.pow_const 3)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)
    have hx : 0 < x := hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx.le (pow_nonneg (hb x) 3))]
    calc x * (1 - F x) ^ 3 = (x * (1 - F x)) * (1 - F x) ^ 2 := by ring
      _ ≤ intSurvivalFn F x * (1 - F x) ^ 2 :=
          mul_le_mul_of_nonneg_right (hF.mul_fbar_le_intSurvivalFn hx.le) (sq_nonneg _)
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have h0 : IntegrableOn (fun t : ℝ => t ^ (r - 1)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith [hr.1]))
    refine Integrable.mono' h0 hmeas.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (hb t))]
    exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1.le _) (hF.fbar_le_one t)
  · refine Integrable.mono' ((hx3.mono_set (Ioi_subset_Ioi zero_le_one)).add
      (integrableOn_Ioi_rpow_of_lt (a := 3 * r / 2 - 2) (by linarith [hr.2]) one_pos))
      hmeas.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
    have ht : (0 : ℝ) < t := one_pos.trans ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (hb t))]
    exact rpow_mul_le_add ht (hb t)

end CDF

/-! ### Moment identities for the cdf `F = cdf (P.map X₀)` of a random variable -/

section Sample

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → ℝ}

/-- `P(X₀ > t) = F̄(t)`. -/
theorem measure_lt_eq_ofReal_fbar (hm : Measurable X₀) (t : ℝ) :
    P {ω | t < X₀ ω} = ENNReal.ofReal (1 - cdf (P.map X₀) t) := by
  have hs : MeasurableSet {ω | X₀ ω ≤ t} := measurableSet_le hm measurable_const
  have e : {ω | t < X₀ ω} = {ω | X₀ ω ≤ t}ᶜ := by
    ext ω; simp [not_le]
  rw [e, prob_compl_eq_one_sub hs, cdf_map_eq_measureReal hm, measureReal_def,
    ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- `P(X₊ > t) = F̄(t)` for `t > 0`. -/
theorem measure_lt_max_eq_ofReal_fbar (hm : Measurable X₀) {t : ℝ} (ht : 0 < t) :
    P {ω | t < max (X₀ ω) 0} = ENNReal.ofReal (1 - cdf (P.map X₀) t) := by
  have e : {ω | t < max (X₀ ω) 0} = {ω | t < X₀ ω} := by
    ext ω; simp [lt_max_iff, not_lt.mpr ht.le]
  rw [e, measure_lt_eq_ofReal_fbar hm]

/-- `E[X₊^p] = p ∫_0^∞ t^{p-1} F̄(t) dt` for `p > 0`, in `ℝ≥0∞`. -/
theorem lintegral_rpow_pos_part (hm : Measurable X₀) {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, ENNReal.ofReal (max (X₀ ω) 0 ^ p) ∂P =
      ENNReal.ofReal p * ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (p - 1) * (1 - cdf (P.map X₀) t)) := by
  have hF : IsCDF (cdf (P.map X₀)) := isCDF_cdf _
  have hg : ∀ z : ℝ, 0 ≤ z → ∫ t in (0 : ℝ)..z, p * t ^ (p - 1) = z ^ p := by
    intro z _
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
      sub_add_cancel, Real.zero_rpow hp.ne', sub_zero]
    field_simp
  have hlc := lintegral_comp_eq_lintegral_meas_lt_mul P (f := fun ω => max (X₀ ω) 0)
    (g := fun t => p * t ^ (p - 1)) (ae_of_all _ fun ω => le_max_right _ _)
    (hm.max measurable_const).aemeasurable
    (fun t _ => (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul p)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      mul_nonneg hp.le (Real.rpow_nonneg (le_of_lt ht) _))
  calc ∫⁻ ω, ENNReal.ofReal (max (X₀ ω) 0 ^ p) ∂P
      = ∫⁻ ω, ENNReal.ofReal (∫ t in (0 : ℝ)..max (X₀ ω) 0, p * t ^ (p - 1)) ∂P :=
        lintegral_congr fun ω => by rw [hg _ (le_max_right _ _)]
    _ = ∫⁻ t in Ioi 0, P {a | t < max (X₀ a) 0} * ENNReal.ofReal (p * t ^ (p - 1)) := hlc
    _ = ∫⁻ t in Ioi 0, ENNReal.ofReal p *
          ENNReal.ofReal (t ^ (p - 1) * (1 - cdf (P.map X₀) t)) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        rw [measure_lt_max_eq_ofReal_fbar hm ht, ← ENNReal.ofReal_mul (hF.fbar_nonneg t),
          ← ENNReal.ofReal_mul hp.le]
        congr 1
        ring
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- `E[X₊^p] < ∞` iff `∫_0^∞ t^{p-1} F̄(t) dt < ∞`, for `p > 0`. -/
theorem integrable_rpow_pos_part_iff (hm : Measurable X₀) {p : ℝ} (hp : 0 < p) :
    Integrable (fun ω => max (X₀ ω) 0 ^ p) P ↔
      IntegrableOn (fun t => t ^ (p - 1) * (1 - cdf (P.map X₀) t)) (Ioi 0) := by
  have hF : IsCDF (cdf (P.map X₀)) := isCDF_cdf _
  have hmeas : Measurable fun t : ℝ => t ^ (p - 1) * (1 - cdf (P.map X₀) t) :=
    (measurable_id.pow_const _).mul hF.measurable_fbar
  rw [IntegrableOn,
    ← lintegral_ofReal_ne_top_iff_integrable
      ((hm.max measurable_const).pow_const p).aestronglyMeasurable
      (ae_of_all _ fun ω => Real.rpow_nonneg (le_max_right _ _) _),
    ← lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
        mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (hF.fbar_nonneg t)),
    lintegral_rpow_pos_part hm hp]
  constructor
  · intro h h'
    apply h
    rw [h']
    exact ENNReal.mul_top (ENNReal.ofReal_pos.mpr hp).ne'
  · intro h
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h

/-- The identity `E[K(X₊)²] = 2 ∫_0^∞ K F̄²`, in `ℝ≥0∞`. -/
theorem lintegral_intSurvivalFn_sq (hm : Measurable X₀) :
    ∫⁻ ω, ENNReal.ofReal (intSurvivalFn (cdf (P.map X₀)) (max (X₀ ω) 0) ^ 2) ∂P =
      2 * ∫⁻ x in Ioi 0, ENNReal.ofReal (intSurvivalFn (cdf (P.map X₀)) x * (1 - cdf (P.map X₀) x) ^ 2) := by
  have hF : IsCDF (cdf (P.map X₀)) := isCDF_cdf _
  have hlc := lintegral_comp_eq_lintegral_meas_lt_mul P (f := fun ω => max (X₀ ω) 0)
    (g := fun t => 2 * (intSurvivalFn (cdf (P.map X₀)) t * (1 - cdf (P.map X₀) t)))
    (ae_of_all _ fun ω => le_max_right _ _) (hm.max measurable_const).aemeasurable
    (fun t _ => ((hF.intervalIntegrable_fbar 0 t).continuousOn_mul
      hF.continuous_intSurvivalFn.continuousOn).const_mul 2)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      mul_nonneg zero_le_two (mul_nonneg (hF.intSurvivalFn_nonneg (le_of_lt ht)) (hF.fbar_nonneg t)))
  calc ∫⁻ ω, ENNReal.ofReal (intSurvivalFn (cdf (P.map X₀)) (max (X₀ ω) 0) ^ 2) ∂P
      = ∫⁻ ω, ENNReal.ofReal (∫ t in (0 : ℝ)..max (X₀ ω) 0,
          2 * (intSurvivalFn (cdf (P.map X₀)) t * (1 - cdf (P.map X₀) t))) ∂P :=
        lintegral_congr fun ω => by rw [hF.intSurvivalFn_sq_eq (le_max_right _ _)]
    _ = ∫⁻ t in Ioi 0, P {a | t < max (X₀ a) 0} *
          ENNReal.ofReal (2 * (intSurvivalFn (cdf (P.map X₀)) t * (1 - cdf (P.map X₀) t))) := hlc
    _ = ∫⁻ x in Ioi 0, 2 *
          ENNReal.ofReal (intSurvivalFn (cdf (P.map X₀)) x * (1 - cdf (P.map X₀) x) ^ 2) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        rw [measure_lt_max_eq_ofReal_fbar hm ht, ← ENNReal.ofReal_mul (hF.fbar_nonneg t),
          ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
        congr 1
        ring
    _ = _ := lintegral_const_mul' _ _ (by simp)

/-- `E[K(X₊)²] < ∞` iff `∫_0^∞ K F̄² < ∞`. -/
theorem lintegral_intSurvivalFn_sq_ne_top_iff (hm : Measurable X₀) :
    ∫⁻ ω, ENNReal.ofReal (intSurvivalFn (cdf (P.map X₀)) (max (X₀ ω) 0) ^ 2) ∂P ≠ ∞ ↔
      IntegrableOn (fun x => intSurvivalFn (cdf (P.map X₀)) x * (1 - cdf (P.map X₀) x) ^ 2) (Ioi 0) := by
  have hF : IsCDF (cdf (P.map X₀)) := isCDF_cdf _
  have hmeas : Measurable fun x => intSurvivalFn (cdf (P.map X₀)) x * (1 - cdf (P.map X₀) x) ^ 2 :=
    hF.continuous_intSurvivalFn.measurable.mul (hF.measurable_fbar.pow_const 2)
  rw [IntegrableOn, ← lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
        mul_nonneg (hF.intSurvivalFn_nonneg (le_of_lt ht)) (sq_nonneg _)),
    lintegral_intSurvivalFn_sq hm]
  constructor
  · intro h h'
    apply h
    rw [h']
    exact ENNReal.mul_top two_ne_zero
  · intro h
    exact ENNReal.mul_ne_top (by simp) h

/-- (R3) in analytic form, for a random variable: `E[K(X₊)²] < ∞` iff `∫_0^∞ K F̄² < ∞`. -/
theorem condC3_map_iff_integrableOn (hm : Measurable X₀) :
    CondC3 (P.map X₀) ↔
      IntegrableOn (fun x => intSurvivalFn (cdf (P.map X₀)) x * (1 - cdf (P.map X₀) x) ^ 2)
        (Ioi 0) := by
  have hF : IsCDF (cdf (P.map X₀)) := isCDF_cdf _
  have hKm : Measurable fun ω => intSurvivalFn (cdf (P.map X₀)) (max (X₀ ω) 0) :=
    hF.continuous_intSurvivalFn.measurable.comp (hm.max measurable_const)
  rw [condC3_map_iff hm, memLp_two_iff_integrable_sq hKm.aestronglyMeasurable,
    ← lintegral_ofReal_ne_top_iff_integrable (hKm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => sq_nonneg _),
    lintegral_intSurvivalFn_sq_ne_top_iff hm]

/-- `E[K(X₊)²] = 2 ∫_0^∞ K(x) F̄(x)² dx` (in `ℝ≥0∞`). If this is finite, then
`x^{2/3} F̄(x) → 0`, `x^{-1/3} K(x) → 0` and `x^{1/3} ∫_x^∞ F̄² → 0` as `x → ∞`, and
`∫_0^∞ F̄² < ∞`. -/
theorem k_square (hm : Measurable X₀) :
    ∫⁻ ω, ENNReal.ofReal (intSurvivalFn (cdf (P.map X₀)) (max (X₀ ω) 0) ^ 2) ∂P =
        2 * ∫⁻ x in Ioi 0, ENNReal.ofReal (intSurvivalFn (cdf (P.map X₀)) x * (1 - cdf (P.map X₀) x) ^ 2) ∧
      (∫⁻ ω, ENNReal.ofReal (intSurvivalFn (cdf (P.map X₀)) (max (X₀ ω) 0) ^ 2) ∂P ≠ ∞ →
        Tendsto (fun x => x ^ ((2 : ℝ) / 3) * (1 - cdf (P.map X₀) x)) atTop (𝓝 0) ∧
        Tendsto (fun x => x ^ (-(1 : ℝ) / 3) * intSurvivalFn (cdf (P.map X₀)) x) atTop (𝓝 0) ∧
        Tendsto (fun x => x ^ ((1 : ℝ) / 3) * ∫ t in Ioi x, (1 - cdf (P.map X₀) t) ^ 2) atTop
          (𝓝 0) ∧
        IntegrableOn (fun x => (1 - cdf (P.map X₀) x) ^ 2) (Ioi 0)) :=
  ⟨lintegral_intSurvivalFn_sq hm, fun h =>
    (isCDF_cdf (P.map X₀)).tendsto_of_integrableOn_intSurvivalFn_sq ((lintegral_intSurvivalFn_sq_ne_top_iff hm).mp h)⟩

end Sample

/-! ### The chain (R1) ⇒ (R2) ⇒ (R3) ⇒ (C4) -/

section Law

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- (R3) in analytic form: `E[K(X₊)²] < ∞` iff `∫_0^∞ K F̄² < ∞`. -/
theorem condC3_iff :
    CondC3 μ ↔ IntegrableOn (fun x => intSurvivalFn (cdf μ) x * (1 - cdf μ x) ^ 2) (Ioi 0) := by
  simpa only [Measure.map_id] using condC3_map_iff_integrableOn (P := μ) measurable_id

/-- (R1) ⇒ (R2). -/
theorem condC1_imp_condC2 : CondC1 μ → CondC2 μ := by
  intro h1
  have hI := (integrable_rpow_pos_part_iff (P := μ) measurable_id
    (by norm_num : (0 : ℝ) < 2 / 3)).mp h1
  rw [show (2 : ℝ) / 3 - 1 = -(1 : ℝ) / 3 by norm_num, Measure.map_id] at hI
  exact (isCDF_cdf μ).integrableOn_three_halves hI

/-- (R2) ⇒ (R3). -/
theorem condC2_imp_condC3 : CondC2 μ → CondC3 μ := fun h2 =>
  condC3_iff.mpr ((isCDF_cdf μ).integrableOn_intSurvivalFn_sq h2)

/-- (R3) ⇒ (C4). -/
theorem condC3_imp_condC4 : CondC3 μ → CondC4 μ := fun h3 r hr => by
  have h := (isCDF_cdf μ).integrableOn_rpow_fbar (condC3_iff.mp h3) hr
  rw [← Measure.map_id (μ := μ)] at h
  exact (integrable_rpow_pos_part_iff (P := μ) measurable_id hr.1).mpr h

end Law

end QuantileProcess.IntegratedQuantile
