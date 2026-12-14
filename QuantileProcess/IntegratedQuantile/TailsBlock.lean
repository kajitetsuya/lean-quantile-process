/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.TailsAlexLinear

/-!
# Block variables

For `0 ≤ a ≤ c ≤ 1` and a cdf `F` with quantile function `Q`,
`g_{a,c}(x) = ∫_a^c (x ∧ Q(u) - 0 ∧ Q(u)) du` (`blockFun`). It is nondecreasing and continuous
in `x`, `|g_{a,c}| ≤ 2|K|` with `K = intSurvivalFn F`, and `g_{a,c} = g_{0,c} - g_{0,a}`.

* `variance_blockFun_ge`: for a probability law `μ` with cdf `F`, `0 < a ≤ c < 1` and any `m`,
  `Var_μ g_{a,c} ≥ min(F(m), 1 - c) ((c - a)(Q(a) - m)₊)² / 4` (`variance_blockFun_comp_ge` is the
  same bound for `g_{a,c}(X₀)` with `X₀ ~ μ`). The proof compares the events `{X₀ ≤ m}` and
  `{X₀ ≥ Q(c)}`, on which `g_{a,c}(X₀)` differs by at least `(c - a)(Q(a) - m)₊`, with the mean of
  `g_{a,c}(X₀)`.
* `condC2_of_summable`: with `a_k = 1 - 2^{-k}`, if `∑_k 2^{-3k/2} (Q(a_k) - m)₊ < ∞` then (R2)
  holds, since `∫_0^1 Q(u)₊ √(1 - u) du = (2/3) ∫_0^∞ F̄^{3/2}`.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

/-- The block function `g_{a,c}(x) = ∫_a^c (x ∧ Q(u) - 0 ∧ Q(u)) du`. -/
noncomputable def blockFun (F : ℝ → ℝ) (a c x : ℝ) : ℝ :=
  ∫ v in Ioo a c, (min x (quantileFn F v) - min 0 (quantileFn F v))

section Deterministic

variable {F : ℝ → ℝ}

/-- `x ↦ x ∧ q - 0 ∧ q` is `1`-Lipschitz. -/
private theorem abs_min_sub_min_le (x y q : ℝ) :
    |(min y q - min 0 q) - (min x q - min 0 q)| ≤ |y - x| := by
  rw [abs_le]
  simp only [min_def]
  split_ifs <;> constructor <;> linarith [le_abs_self (y - x), neg_abs_le (y - x)]

/-- The block integrand is integrable on `(a, c) ⊆ (0, 1)`. -/
theorem integrableOn_blockIntegrand (hF : IsCDF F) (x : ℝ) {a c : ℝ} (ha : 0 ≤ a) (hc : c ≤ 1) :
    IntegrableOn (fun v => min x (quantileFn F v) - min 0 (quantileFn F v)) (Ioo a c) := by
  have hQ : AEMeasurable (quantileFn F) (volume.restrict (Ioo a c)) :=
    hF.aemeasurable_quantileFn.mono_set (Ioo_subset_Ioo ha hc)
  have hm' : AEMeasurable (fun v => min x (quantileFn F v) - min 0 (quantileFn F v))
      (volume.restrict (Ioo a c)) :=
    ((aemeasurable_const : AEMeasurable (fun _ : ℝ => x) _).min hQ).sub
      ((aemeasurable_const : AEMeasurable (fun _ : ℝ => (0 : ℝ)) _).min hQ)
  refine Integrable.of_bound hm'.aestronglyMeasurable |x| (ae_of_all _ fun v => ?_)
  rw [Real.norm_eq_abs]
  exact abs_min_sub_min_zero_le_abs _ _

private theorem blockFun_eq_intervalIntegral (F : ℝ → ℝ) {a c : ℝ} (hac : a ≤ c) (x : ℝ) :
    blockFun F a c x = ∫ v in a..c, (min x (quantileFn F v) - min 0 (quantileFn F v)) := by
  rw [intervalIntegral.integral_of_le hac, integral_Ioc_eq_integral_Ioo]
  rfl

theorem blockFun_eq_sub (hF : IsCDF F) {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (hc : c ≤ 1)
    (x : ℝ) : blockFun F a c x = blockFun F 0 c x - blockFun F 0 a x := by
  have hi : ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 → IntervalIntegrable
      (fun v => min x (quantileFn F v) - min 0 (quantileFn F v)) volume 0 s := fun hs0 hs1 =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs0).mpr
      ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr (integrableOn_blockIntegrand hF x le_rfl hs1))
  rw [blockFun_eq_intervalIntegral F hac, blockFun_eq_intervalIntegral F (ha.trans hac),
    blockFun_eq_intervalIntegral F ha,
    intervalIntegral.integral_interval_sub_left (hi (ha.trans hac) hc) (hi ha (hac.trans hc))]

/-- `|g_{0,u}(x)| ≤ |K(x)|` for `0 ≤ u ≤ 1`. -/
private theorem abs_blockFun_zero_le (hF : IsCDF F) {u : ℝ} (hu : u ≤ 1) (x : ℝ) :
    |blockFun F 0 u x| ≤ |intSurvivalFn F x| := by
  rw [blockFun, integral_min_quantile_eq hF x hu, intSurvivalFn]
  have hle : ∀ t, max (u - F t) 0 ≤ 1 - F t := fun t =>
    max_le (by linarith [hu]) (hF.fbar_nonneg t)
  have hint : ∀ a b, IntervalIntegrable (fun t => max (u - F t) 0) volume a b := fun a b =>
    (show Antitone fun t => max (u - F t) 0 from fun s t hst =>
      max_le_max (by linarith [hF.mono hst]) le_rfl).intervalIntegrable
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hx fun t _ => le_max_right _ _),
      abs_of_nonneg (intervalIntegral.integral_nonneg hx fun t _ => hF.fbar_nonneg t)]
    exact intervalIntegral.integral_mono_on hx (hint 0 x) (hF.intervalIntegrable_fbar 0 x)
      fun t _ => hle t
  · rw [intervalIntegral.integral_symm x 0, intervalIntegral.integral_symm x 0, abs_neg, abs_neg,
      abs_of_nonneg (intervalIntegral.integral_nonneg hx fun t _ => le_max_right _ _),
      abs_of_nonneg (intervalIntegral.integral_nonneg hx fun t _ => hF.fbar_nonneg t)]
    exact intervalIntegral.integral_mono_on hx (hint x 0) (hF.intervalIntegrable_fbar x 0)
      fun t _ => hle t

theorem abs_blockFun_le (hF : IsCDF F) {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (hc : c ≤ 1)
    (x : ℝ) : |blockFun F a c x| ≤ 2 * |intSurvivalFn F x| := by
  rw [blockFun_eq_sub hF ha hac hc]
  have h1 := abs_blockFun_zero_le hF hc x
  have h2 := abs_blockFun_zero_le hF (hac.trans hc) x
  rw [abs_le]
  constructor <;>
    linarith [neg_abs_le (blockFun F 0 c x), le_abs_self (blockFun F 0 c x),
      neg_abs_le (blockFun F 0 a x), le_abs_self (blockFun F 0 a x)]

theorem monotone_blockFun (hF : IsCDF F) {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (hc : c ≤ 1) :
    Monotone (blockFun F a c) := by
  have _ := hac
  intro x y hxy
  exact setIntegral_mono_on (integrableOn_blockIntegrand hF x ha hc)
    (integrableOn_blockIntegrand hF y ha hc) measurableSet_Ioo fun v _ =>
      sub_le_sub_right (min_le_min hxy le_rfl) _

theorem continuous_blockFun (hF : IsCDF F) {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (hc : c ≤ 1) :
    Continuous (blockFun F a c) := by
  refine LipschitzWith.continuous (K := Real.toNNReal (c - a))
    (LipschitzWith.of_dist_le_mul fun y x => ?_)
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (sub_nonneg.mpr hac), blockFun, blockFun,
    ← integral_sub (integrableOn_blockIntegrand hF y ha hc)
      (integrableOn_blockIntegrand hF x ha hc)]
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo a c) (C := |y - x|)
    (f := fun v => (min y (quantileFn F v) - min 0 (quantileFn F v)) -
      (min x (quantileFn F v) - min 0 (quantileFn F v)))
    measure_Ioo_lt_top fun v _ => by
      rw [Real.norm_eq_abs]
      exact abs_min_sub_min_le x y _
  rw [Real.norm_eq_abs, Real.volume_real_Ioo_of_le hac] at h
  linarith

/-- If `x ≤ m` and `x' ≥ Q(c)`, then `g_{a,c}(x') - g_{a,c}(x) ≥ (c - a)(Q(a) - m)₊`. -/
theorem blockFun_sub_ge (hF : IsCDF F) {a c m x x' : ℝ} (ha : 0 < a) (hac : a ≤ c) (hc : c < 1)
    (hx : x ≤ m) (hx' : quantileFn F c ≤ x') :
    (c - a) * max (quantileFn F a - m) 0 ≤ blockFun F a c x' - blockFun F a c x := by
  have ha1 : a ∈ Ioo (0 : ℝ) 1 := ⟨ha, hac.trans_lt hc⟩
  have hc1 : c ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_le hac, hc⟩
  have hI' := integrableOn_blockIntegrand hF x' ha.le hc.le
  have hI := integrableOn_blockIntegrand hF x ha.le hc.le
  rw [blockFun, blockFun, ← integral_sub hI' hI]
  calc (c - a) * max (quantileFn F a - m) 0
      = max (quantileFn F a - m) 0 * volume.real (Ioo a c) := by
        rw [Real.volume_real_Ioo_of_le hac, mul_comm]
    _ ≤ ∫ v in Ioo a c, ((min x' (quantileFn F v) - min 0 (quantileFn F v)) -
          (min x (quantileFn F v) - min 0 (quantileFn F v))) := by
        refine setIntegral_ge_of_const_le_real measurableSet_Ioo measure_Ioo_lt_top.ne
          (fun v hv => ?_) (hI'.sub hI)
        have hv1 : v ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans hv.1, hv.2.trans hc⟩
        have hqa : quantileFn F a ≤ quantileFn F v := hF.monotoneOn_quantile ha1 hv1 hv.1.le
        have hqc : quantileFn F v ≤ quantileFn F c := hF.monotoneOn_quantile hv1 hc1 hv.2.le
        have h1 : min x' (quantileFn F v) = quantileFn F v := min_eq_right (hqc.trans hx')
        have h2 : min x (quantileFn F v) ≤ min m (quantileFn F v) := min_le_min hx le_rfl
        have h3 : max (quantileFn F a - m) 0 ≤ quantileFn F v - min m (quantileFn F v) := by
          rcases le_total m (quantileFn F v) with h | h
          · rw [min_eq_left h]; exact max_le (by linarith) (by linarith)
          · rw [min_eq_right h]; exact max_le (by linarith) (by linarith)
        rw [h1]
        linarith

/-- `F̄(x)^{3/2} ≤ 4 ∫_{F(x)}^1 √(1 - v) dv`, in `ℝ≥0∞`. -/
private theorem ofReal_fbar_rpow_le (hF : IsCDF F) (x : ℝ) :
    ENNReal.ofReal ((1 - F x) ^ ((3 : ℝ) / 2)) ≤
      4 * ∫⁻ v in Ioi (F x), ENNReal.ofReal √(1 - v) ∂(volume.restrict (Ioo 0 1)) := by
  have hwm : Measurable fun v : ℝ => ENNReal.ofReal √(1 - v) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).measurable
  obtain ⟨s, hsdef⟩ : ∃ s, 1 - F x = s := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hsdef ▸ hF.fbar_nonneg x
  have hFx0 := hF.nonneg x
  rw [hsdef]
  have hsub : Ioo (F x) (F x + s / 2) ⊆ Ioi (F x) ∩ Ioo 0 1 := fun v hv =>
    ⟨hv.1, hFx0.trans_lt hv.1, by linarith [hv.2]⟩
  have hlow : ENNReal.ofReal √(s / 2) * ENNReal.ofReal (s / 2) ≤
      ∫⁻ v in Ioi (F x), ENNReal.ofReal √(1 - v) ∂(volume.restrict (Ioo 0 1)) := by
    rw [Measure.restrict_restrict measurableSet_Ioi]
    calc ENNReal.ofReal √(s / 2) * ENNReal.ofReal (s / 2)
        = ∫⁻ _ in Ioo (F x) (F x + s / 2), ENNReal.ofReal √(s / 2) := by
          rw [setLIntegral_const, Real.volume_Ioo]
          congr 2
          ring
      _ ≤ ∫⁻ v in Ioo (F x) (F x + s / 2), ENNReal.ofReal √(1 - v) :=
          setLIntegral_mono hwm fun v hv =>
            ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (by linarith [hv.2]))
      _ ≤ ∫⁻ v in Ioi (F x) ∩ Ioo 0 1, ENNReal.ofReal √(1 - v) := lintegral_mono_set hsub
  have hreal : s ^ ((3 : ℝ) / 2) ≤ 4 * (√(s / 2) * (s / 2)) := by
    have e1 : s ^ ((3 : ℝ) / 2) = s * √s := by
      rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
        Real.rpow_add' hs0 (by norm_num), Real.rpow_one]
    have e2 : √s ≤ 2 * √(s / 2) := by
      calc √s ≤ √(4 * (s / 2)) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 * √(s / 2) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
    rw [e1]
    have := mul_le_mul_of_nonneg_left e2 hs0
    nlinarith [Real.sqrt_nonneg (s / 2)]
  calc ENNReal.ofReal (s ^ ((3 : ℝ) / 2)) ≤ ENNReal.ofReal (4 * (√(s / 2) * (s / 2))) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = 4 * (ENNReal.ofReal √(s / 2) * ENNReal.ofReal (s / 2)) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (Real.sqrt_nonneg _),
          ENNReal.ofReal_ofNat]
    _ ≤ 4 * ∫⁻ v in Ioi (F x), ENNReal.ofReal √(1 - v) ∂(volume.restrict (Ioo 0 1)) := by
        gcongr

/-- Dyadic blocks: `∑_k 2^{-3k/2} (Q(a_k) - m)₊ < ∞` gives `∫_0^1 √(1 - v) Q(v)₊ dv < ∞`. -/
private theorem lintegral_sqrt_mul_quantile_lt_top (hF : IsCDF F) (m : ℝ)
    (hs : Summable fun k : ℕ => (1 / 2 : ℝ) ^ k * √((1 / 2 : ℝ) ^ k) *
      max (quantileFn F (1 - (1 / 2) ^ k) - m) 0) :
    ∫⁻ v, ENNReal.ofReal √(1 - v) * ENNReal.ofReal (max (quantileFn F v) 0)
      ∂(volume.restrict (Ioo 0 1)) < ∞ := by
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℝ, ∀ k, A k = 1 - (1 / 2 : ℝ) ^ k := ⟨_, fun k => rfl⟩
  obtain ⟨cst, hcst⟩ : ∃ cst : ℕ → ℝ, ∀ k,
      cst k = √((1 / 2 : ℝ) ^ k) * max (quantileFn F (A (k + 1)) - m) 0 := ⟨_, fun k => rfl⟩
  have hcst0 : ∀ k, 0 ≤ cst k := fun k => by
    rw [hcst]; exact mul_nonneg (Real.sqrt_nonneg _) (le_max_right _ _)
  have hA1 : ∀ k, A (k + 1) ∈ Ioo (0 : ℝ) 1 := fun k => by
    rw [hA]
    have h1 : (1 / 2 : ℝ) ^ (k + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have h2 : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
    exact ⟨by linarith, by linarith⟩
  -- pointwise bound on `(0, 1)`
  have hpt : ∀ v ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal √(1 - v) * ENNReal.ofReal (max (quantileFn F v) 0) ≤
        ENNReal.ofReal (max m 0) +
          ∑' k, (Ico (A k) (A (k + 1))).indicator (fun _ => ENNReal.ofReal (cst k)) v := by
    intro v hv
    obtain ⟨k, hk1, hk2⟩ : ∃ k, A k ≤ v ∧ v < A (k + 1) := by
      have hex : ∃ n : ℕ, v < A n := by
        obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hv.2)
          (by norm_num : (1 / 2 : ℝ) < 1)
        exact ⟨n, by rw [hA]; linarith⟩
      classical
      have hn := Nat.find_spec hex
      have hn0 : Nat.find hex ≠ 0 := by
        intro h
        rw [h, hA, pow_zero] at hn
        linarith [hv.1]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      refine ⟨k, not_lt.mp (Nat.find_min hex (show k < Nat.find hex by omega)), ?_⟩
      rw [hk] at hn
      exact hn
    have hq : quantileFn F v ≤ quantileFn F (A (k + 1)) :=
      hF.monotoneOn_quantile hv (hA1 k) hk2.le
    have hsq : √(1 - v) ≤ √((1 / 2 : ℝ) ^ k) :=
      Real.sqrt_le_sqrt (by rw [hA] at hk1; linarith)
    have hsq1 : √(1 - v) ≤ 1 :=
      (Real.sqrt_le_sqrt (by linarith [hv.1] : 1 - v ≤ 1)).trans_eq Real.sqrt_one
    have hsq0 := Real.sqrt_nonneg (1 - v)
    have hreal : √(1 - v) * max (quantileFn F v) 0 ≤ max m 0 + cst k := by
      rw [hcst]
      have e1 : max (quantileFn F v) 0 ≤ max m 0 + max (quantileFn F v - m) 0 :=
        max_le (by linarith [le_max_left m 0, le_max_left (quantileFn F v - m) 0])
          (by positivity)
      have e2 : max (quantileFn F v - m) 0 ≤ max (quantileFn F (A (k + 1)) - m) 0 :=
        max_le_max (by linarith) le_rfl
      have e3 := mul_le_mul_of_nonneg_left (e1.trans (add_le_add le_rfl e2)) hsq0
      have e4 := mul_le_mul_of_nonneg_right hsq1 (le_max_right m 0)
      have e5 := mul_le_mul_of_nonneg_right hsq
        (le_max_right (quantileFn F (A (k + 1)) - m) 0)
      nlinarith
    calc ENNReal.ofReal √(1 - v) * ENNReal.ofReal (max (quantileFn F v) 0)
        = ENNReal.ofReal (√(1 - v) * max (quantileFn F v) 0) :=
          (ENNReal.ofReal_mul hsq0).symm
      _ ≤ ENNReal.ofReal (max m 0 + cst k) := ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal (max m 0) + ENNReal.ofReal (cst k) :=
          ENNReal.ofReal_add (le_max_right _ _) (hcst0 k)
      _ ≤ ENNReal.ofReal (max m 0) +
            ∑' k, (Ico (A k) (A (k + 1))).indicator (fun _ => ENNReal.ofReal (cst k)) v := by
          refine add_le_add le_rfl (le_trans (le_of_eq ?_) (ENNReal.le_tsum k))
          rw [indicator_of_mem (show v ∈ Ico (A k) (A (k + 1)) from ⟨hk1, hk2⟩)]
  -- summability of the block bounds
  have hfs : Summable fun k => cst k * (1 / 2 : ℝ) ^ (k + 1) := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (hcst0 k) (by positivity))
      (fun k => ?_) (((summable_nat_add_iff 1).mpr hs).mul_left 2)
    show cst k * (1 / 2 : ℝ) ^ (k + 1) ≤ 2 * ((1 / 2 : ℝ) ^ (k + 1) * √((1 / 2 : ℝ) ^ (k + 1)) *
      max (quantileFn F (1 - (1 / 2) ^ (k + 1)) - m) 0)
    rw [hcst, hA]
    have hsqrt : √((1 / 2 : ℝ) ^ k) ≤ 2 * √((1 / 2 : ℝ) ^ (k + 1)) := by
      calc √((1 / 2 : ℝ) ^ k) = √(4 * (1 / 2 : ℝ) ^ (k + 1) / 2) := by
            congr 1; rw [pow_succ]; ring
        _ ≤ √(4 * (1 / 2 : ℝ) ^ (k + 1)) := Real.sqrt_le_sqrt (by
            have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
            linarith)
        _ = 2 * √((1 / 2 : ℝ) ^ (k + 1)) := by
            rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
    have hD := le_max_right (quantileFn F (1 - (1 / 2 : ℝ) ^ (k + 1)) - m) 0
    have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
    have := mul_le_mul_of_nonneg_right hsqrt (mul_nonneg hD hp)
    nlinarith
  calc ∫⁻ v, ENNReal.ofReal √(1 - v) * ENNReal.ofReal (max (quantileFn F v) 0)
        ∂(volume.restrict (Ioo 0 1))
      ≤ ∫⁻ v, (ENNReal.ofReal (max m 0) +
          ∑' k, (Ico (A k) (A (k + 1))).indicator (fun _ => ENNReal.ofReal (cst k)) v)
          ∂(volume.restrict (Ioo 0 1)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv using hpt v hv
    _ = ENNReal.ofReal (max m 0) * volume.restrict (Ioo (0 : ℝ) 1) univ +
          ∑' k, ENNReal.ofReal (cst k) *
            volume.restrict (Ioo (0 : ℝ) 1) (Ico (A k) (A (k + 1))) := by
        rw [lintegral_add_left measurable_const, lintegral_const,
          lintegral_tsum fun k => (measurable_const.indicator measurableSet_Ico).aemeasurable]
        congr 1
        exact tsum_congr fun k => lintegral_indicator_const measurableSet_Ico _
    _ ≤ ENNReal.ofReal (max m 0) * 1 +
          ∑' k, ENNReal.ofReal (cst k) * ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) := by
        refine add_le_add ?_ (ENNReal.tsum_le_tsum fun k => ?_)
        · gcongr
          rw [Measure.restrict_apply_univ, Real.volume_Ioo]
          simp
        · gcongr
          refine (Measure.restrict_apply_le _ _).trans (le_of_eq ?_)
          rw [Real.volume_Ico, hA, hA]
          congr 1
          rw [pow_succ]
          ring
    _ < ∞ := by
        refine ENNReal.add_lt_top.mpr ⟨by simp, ?_⟩
        calc ∑' k, ENNReal.ofReal (cst k) * ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1))
            = ∑' k, ENNReal.ofReal (cst k * (1 / 2 : ℝ) ^ (k + 1)) :=
              tsum_congr fun k => (ENNReal.ofReal_mul (hcst0 k)).symm
          _ = ENNReal.ofReal (∑' k, cst k * (1 / 2 : ℝ) ^ (k + 1)) :=
              (ENNReal.ofReal_tsum_of_nonneg
                (fun k => mul_nonneg (hcst0 k) (by positivity)) hfs).symm
          _ < ∞ := ENNReal.ofReal_lt_top

end Deterministic

section Random

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X₀ : Ω → ℝ}

/-- If `(Y - t)² ≥ k` on a measurable set `S`, then `E(Y - t)² ≥ P(S) k`. -/
private theorem le_integral_sq_of_forall_mem {Y : Ω → ℝ} (hY : MemLp Y 2 P) (t : ℝ) {S : Set Ω}
    (hS : MeasurableSet S) {k : ℝ} (hSk : ∀ ω ∈ S, k ≤ (Y ω - t) ^ 2) :
    P.real S * k ≤ ∫ ω, (Y ω - t) ^ 2 ∂P := by
  rw [← smul_eq_mul, ← integral_indicator_const k hS]
  refine integral_mono ((integrable_const k).indicator hS)
    (hY.sub (memLp_const t)).integrable_sq fun ω => ?_
  by_cases hω : ω ∈ S
  · rw [indicator_of_mem hω]
    exact hSk ω hω
  · rw [indicator_of_notMem hω]
    exact sq_nonneg _

/-- `P(X₀ ≥ Q(c)) ≥ 1 - c` for `c ∈ (0, 1)`. -/
private theorem one_sub_le_probReal_quantile_le (hm : Measurable X₀) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    1 - c ≤ P.real {ω | quantileFn (cdf (P.map X₀)) c ≤ X₀ ω} := by
  have hF := isCDF_cdf (P.map X₀)
  have hlt : P {ω | X₀ ω < quantileFn (cdf (P.map X₀)) c} ≤ ENNReal.ofReal c := by
    have hU : {ω | X₀ ω < quantileFn (cdf (P.map X₀)) c} =
        ⋃ n : ℕ, {ω | X₀ ω ≤ quantileFn (cdf (P.map X₀)) c - 1 / ((n : ℝ) + 1)} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · intro h
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
        linarith
    have hmono : Monotone fun n : ℕ =>
        {ω | X₀ ω ≤ quantileFn (cdf (P.map X₀)) c - 1 / ((n : ℝ) + 1)} := by
      intro n k hnk ω hω
      simp only [mem_ofPred_eq] at hω ⊢
      have : 1 / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := Nat.one_div_le_one_div hnk
      linarith
    rw [hU]
    refine le_of_tendsto' (tendsto_measure_iUnion_atTop hmono) fun n => ?_
    simp only [Function.comp_apply]
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
    have hlt' : cdf (P.map X₀) (quantileFn (cdf (P.map X₀)) c - 1 / ((n : ℝ) + 1)) < c :=
      hF.apply_lt_of_lt_quantile hc (by linarith)
    calc P {ω | X₀ ω ≤ quantileFn (cdf (P.map X₀)) c - 1 / ((n : ℝ) + 1)}
        = ENNReal.ofReal (cdf (P.map X₀) (quantileFn (cdf (P.map X₀)) c - 1 / ((n : ℝ) + 1))) := by
          rw [cdf_map_eq_measureReal hm, measureReal_def,
            ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ ENNReal.ofReal c := ENNReal.ofReal_le_ofReal hlt'.le
  have hlt' : P.real {ω | X₀ ω < quantileFn (cdf (P.map X₀)) c} ≤ c :=
    ENNReal.toReal_le_of_le_ofReal hc.1.le hlt
  have hcompl : {ω | quantileFn (cdf (P.map X₀)) c ≤ X₀ ω} =
      {ω | X₀ ω < quantileFn (cdf (P.map X₀)) c}ᶜ := by
    ext ω
    simp [not_lt]
  rw [hcompl, probReal_compl_eq_one_sub (measurableSet_lt hm measurable_const)]
  linarith

/-- **The variance bound** for `g_{a,c}(X₀)`, `F` the cdf of `X₀`: for `0 < a ≤ c < 1` and any
`m`, `Var g_{a,c}(X₀) ≥ min(F(m), 1 - c) ((c - a)(Q(a) - m)₊)² / 4`. -/
theorem variance_blockFun_comp_ge (hm : Measurable X₀) {a c m : ℝ} (ha : 0 < a) (hac : a ≤ c)
    (hc : c < 1) (h2 : MemLp (fun ω => blockFun (cdf (P.map X₀)) a c (X₀ ω)) 2 P) :
    min (cdf (P.map X₀) m) (1 - c) *
        ((c - a) * max (quantileFn (cdf (P.map X₀)) a - m) 0) ^ 2 / 4 ≤
      Var[fun ω => blockFun (cdf (P.map X₀)) a c (X₀ ω); P] := by
  have hF := isCDF_cdf (P.map X₀)
  have hc1 : c ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_le hac, hc⟩
  have hgmono := monotone_blockFun hF ha.le hac hc.le
  have hYm : Measurable fun ω => blockFun (cdf (P.map X₀)) a c (X₀ ω) :=
    (continuous_blockFun hF ha.le hac hc.le).measurable.comp hm
  obtain ⟨d, hd⟩ : ∃ d, (c - a) * max (quantileFn (cdf (P.map X₀)) a - m) 0 = d := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := hd ▸ mul_nonneg (by linarith) (le_max_right _ _)
  rw [hd, variance_eq_integral hYm.aemeasurable]
  -- the events `A = {X₀ ≤ m}` and `B = {X₀ ≥ Q(c)}`
  have hA : ∀ ω ∈ {ω | X₀ ω ≤ m},
      blockFun (cdf (P.map X₀)) a c (X₀ ω) ≤ blockFun (cdf (P.map X₀)) a c m :=
    fun ω hω => hgmono hω
  have hB : ∀ ω ∈ {ω | quantileFn (cdf (P.map X₀)) c ≤ X₀ ω},
      blockFun (cdf (P.map X₀)) a c m + d ≤ blockFun (cdf (P.map X₀)) a c (X₀ ω) := fun ω hω => by
    have := blockFun_sub_ge hF ha hac hc (le_refl m) hω
    rw [hd] at this
    linarith
  have hPB := one_sub_le_probReal_quantile_le (P := P) hm hc1
  have hPA : P.real {ω | X₀ ω ≤ m} = cdf (P.map X₀) m := (cdf_map_eq_measureReal hm m).symm
  have hk : (0 : ℝ) ≤ d ^ 2 / 4 := by positivity
  have key : ∀ t : ℝ, min (cdf (P.map X₀) m) (1 - c) * d ^ 2 / 4 ≤
      ∫ ω, (blockFun (cdf (P.map X₀)) a c (X₀ ω) - t) ^ 2 ∂P := by
    intro t
    rcases le_or_gt (blockFun (cdf (P.map X₀)) a c m + d / 2) t with ht | ht
    · have h := le_integral_sq_of_forall_mem h2 t (k := d ^ 2 / 4)
        (measurableSet_le hm measurable_const)
        fun ω hω => by
          have h1 : d / 2 ≤ t - blockFun (cdf (P.map X₀)) a c (X₀ ω) := by linarith [hA ω hω]
          have := pow_le_pow_left₀ (by linarith) h1 2
          nlinarith
      rw [hPA] at h
      have := mul_le_mul_of_nonneg_right (min_le_left (cdf (P.map X₀) m) (1 - c)) hk
      linarith
    · have h := le_integral_sq_of_forall_mem h2 t (k := d ^ 2 / 4)
        (measurableSet_le measurable_const hm)
        fun ω hω => by
          have h1 : d / 2 ≤ blockFun (cdf (P.map X₀)) a c (X₀ ω) - t := by linarith [hB ω hω]
          have := pow_le_pow_left₀ (by linarith) h1 2
          nlinarith
      have h3 := mul_le_mul_of_nonneg_right (min_le_right (cdf (P.map X₀) m) (1 - c)) hk
      have h4 := mul_le_mul_of_nonneg_right hPB hk
      linarith
  exact key _

end Random

section Law

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- **The variance bound.** For a probability law `μ` with cdf `F` and quantile function `Q`,
`0 < a ≤ c < 1` and any `m`, `Var_μ g_{a,c} ≥ min(F(m), 1 - c) ((c - a)(Q(a) - m)₊)² / 4`. -/
theorem variance_blockFun_ge {a c m : ℝ} (ha : 0 < a) (hac : a ≤ c) (hc : c < 1)
    (h2 : MemLp (blockFun (cdf μ) a c) 2 μ) :
    min (cdf μ m) (1 - c) * ((c - a) * max (quantileFn (cdf μ) a - m) 0) ^ 2 / 4 ≤
      Var[blockFun (cdf μ) a c; μ] := by
  have e : μ.map id = μ := Measure.map_id
  have h := variance_blockFun_comp_ge (P := μ) (X₀ := id) measurable_id (m := m) ha hac hc
    (by rw [e]; exact h2)
  rw [e] at h
  exact h

/-- **Summable dyadic block bounds give (R2).** With `a_k = 1 - 2^{-k}`, if
`∑_k 2^{-3k/2} (Q(a_k) - m)₊ < ∞` for some `m`, then `∫_0^∞ F̄^{3/2} < ∞`. -/
theorem condC2_of_summable (m : ℝ)
    (hs : Summable fun k : ℕ => (1 / 2 : ℝ) ^ k * √((1 / 2 : ℝ) ^ k) *
      max (quantileFn (cdf μ) (1 - (1 / 2) ^ k) - m) 0) :
    CondC2 μ := by
  have hF := isCDF_cdf μ
  have hwm : Measurable fun v : ℝ => ENNReal.ofReal √(1 - v) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).measurable
  have hlayer : ∫⁻ v, ENNReal.ofReal √(1 - v) *
        ENNReal.ofReal (max (quantileFn (cdf μ) v) 0) ∂(volume.restrict (Ioo 0 1)) =
      ∫⁻ x in Ioi 0, ∫⁻ v in Ioi (cdf μ x), ENNReal.ofReal √(1 - v)
        ∂(volume.restrict (Ioo 0 1)) :=
    lintegral_mul_quantile_pos hF.mono.measurable (qGalois_cdf μ) _
      (ae_restrict_mem measurableSet_Ioo) hwm
  have h1 := lintegral_sqrt_mul_quantile_lt_top hF m hs
  have h2 : ∀ x, ENNReal.ofReal ((1 - cdf μ x) ^ ((3 : ℝ) / 2)) ≤
      4 * ∫⁻ v in Ioi (cdf μ x), ENNReal.ofReal √(1 - v) ∂(volume.restrict (Ioo 0 1)) :=
    fun x => ofReal_fbar_rpow_le hF x
  have hmeas : Measurable fun x => (1 - cdf μ x) ^ ((3 : ℝ) / 2) :=
    hF.measurable_fbar.pow_const _
  refine ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun x => Real.rpow_nonneg (hF.fbar_nonneg x) _)).mpr ?_⟩
  calc ∫⁻ x in Ioi 0, ENNReal.ofReal ((1 - cdf μ x) ^ ((3 : ℝ) / 2))
      ≤ ∫⁻ x in Ioi 0, 4 * ∫⁻ v in Ioi (cdf μ x), ENNReal.ofReal √(1 - v)
          ∂(volume.restrict (Ioo 0 1)) := lintegral_mono fun x => h2 x
    _ = 4 * ∫⁻ x in Ioi 0, ∫⁻ v in Ioi (cdf μ x), ENNReal.ofReal √(1 - v)
          ∂(volume.restrict (Ioo 0 1)) := lintegral_const_mul' _ _ (by simp)
    _ < ∞ := by
        rw [← hlayer]
        exact ENNReal.mul_lt_top (by simp) h1

end Law

end QuantileProcess.IntegratedQuantile
