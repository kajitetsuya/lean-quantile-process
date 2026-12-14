/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.TailsRemarks

/-!
# A law with an infinite `2/3` moment and convergence in `L¹(0, 1)`: the law

For `q ∈ (1, 3/2)`, the law `P(X = x_k) = 2^{-k}`, `x_k = 2^{3k/2} k^{-q}`, `k ≥ 1` (`lawQ q`).

* The support points increase (`strictMono_xq`), so `X > 0`.
* `E[X^{2/3}] = ∑_k k^{-2q/3} = ∞` (`not_integrable_rpow_lawQ`) and `E X = ∑_k 2^{k/2} k^{-q} = ∞`
  (`not_integrable_lawQ`).
* `E[X₋²] = 0` (`leftSecondMoment_lawQ`) and `∫_0^∞ F̄^{3/2} ≤ x_1 + ∑_k Δ_k 2^{-3k/2} < ∞` with
  `Δ_k = x_{k+1} - x_k` (`condC2_lawQ`; only this bound is proved, not an equality), so (L) and
  (R2) hold.
* The cdf: `F(t) = ∑_{k : x_k ≤ t} 2^{-k}` (`cdf_lawQ`); in particular `F(x_k) = c_k = 1 - 2^{-k}`
  (`cdf_lawQ_xq`).

The law is indexed from `0`: `lawQ q = ∑_{k ≥ 0} 2^{-(k+1)} δ_{x_{k+1}}`.
-/

namespace QuantileProcess.IntegratedQuantile

namespace NoTwoThirds

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

/-- The support points `x_k = 2^{3k/2} k^{-q}`. -/
noncomputable def xq (q : ℝ) (k : ℕ) : ℝ := (2 : ℝ) ^ ((3 : ℝ) / 2 * k) * (k : ℝ) ^ (-q)

/-- The law `P(X = x_k) = 2^{-k}`, `k ≥ 1`. -/
noncomputable def lawQ (q : ℝ) : Measure ℝ :=
  Measure.sum fun k : ℕ => ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) • Measure.dirac (xq q (k + 1))

lemma noTwoThirds_nonneg (q : ℝ) (n : ℕ) : 0 ≤ xq q n :=
  mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg n) _)

lemma noTwoThirds_pos (q : ℝ) {n : ℕ} (hn : 0 < n) : 0 < xq q n :=
  mul_pos (by positivity) (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)

lemma noTwoThirds_zero {q : ℝ} (hq : q ≠ 0) : xq q 0 = 0 := by
  rw [xq, Nat.cast_zero, Real.zero_rpow (neg_ne_zero.2 hq), mul_zero]

lemma one_le_xq_one (q : ℝ) : 1 ≤ xq q 1 := by
  rw [xq, Nat.cast_one, Real.one_rpow, mul_one, mul_one]
  exact Real.one_le_rpow (by norm_num) (by norm_num)

lemma noTwoThirds_succ (q : ℝ) (n : ℕ) :
    xq q (n + 1) = 2 ^ ((3 : ℝ) / 2) * 2 ^ ((3 : ℝ) / 2 * n) * ((n : ℝ) + 1) ^ (-q) := by
  rw [xq]
  push_cast
  rw [mul_add, mul_one, Real.rpow_add two_pos]
  ring

/-- For `q > 0`, `x_{n+1} ≥ 2^{3/2 - q} x_n` (`n ≥ 1`). -/
lemma rpow_mul_xq_le_succ {q : ℝ} (hq : 0 < q) {n : ℕ} (hn : 0 < n) :
    2 ^ ((3 : ℝ) / 2 - q) * xq q n ≤ xq q (n + 1) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (2 : ℝ) ^ (-q) * (n : ℝ) ^ (-q) ≤ ((n : ℝ) + 1) ^ (-q) := by
    rw [← Real.mul_rpow (by norm_num) (by linarith)]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  have h2 : (0 : ℝ) ≤ 2 ^ ((3 : ℝ) / 2) * 2 ^ ((3 : ℝ) / 2 * n) := by positivity
  rw [noTwoThirds_succ, xq, sub_eq_add_neg, Real.rpow_add two_pos]
  calc 2 ^ ((3 : ℝ) / 2) * 2 ^ (-q) * (2 ^ ((3 : ℝ) / 2 * n) * (n : ℝ) ^ (-q))
      = 2 ^ ((3 : ℝ) / 2) * 2 ^ ((3 : ℝ) / 2 * n) * (2 ^ (-q) * (n : ℝ) ^ (-q)) := by ring
    _ ≤ 2 ^ ((3 : ℝ) / 2) * 2 ^ ((3 : ℝ) / 2 * n) * ((n : ℝ) + 1) ^ (-q) :=
        mul_le_mul_of_nonneg_left h1 h2

lemma noTwoThirds_lt_succ {q : ℝ} (hq : q < 3 / 2) {n : ℕ} (hn : 0 < n) : xq q n < xq q (n + 1) := by
  rcases le_or_gt q 0 with hq0 | hq0
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (n : ℝ) ^ (-q) ≤ ((n : ℝ) + 1) ^ (-q) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    have h2 : 1 < (2 : ℝ) ^ ((3 : ℝ) / 2) := Real.one_lt_rpow (by norm_num) (by norm_num)
    have h3 : 0 < ((n : ℝ) + 1) ^ (-q) := Real.rpow_pos_of_pos (by linarith) _
    have h4 : (0 : ℝ) < 2 ^ ((3 : ℝ) / 2 * n) := by positivity
    rw [noTwoThirds_succ, xq]
    calc 2 ^ ((3 : ℝ) / 2 * n) * (n : ℝ) ^ (-q)
        < 2 ^ ((3 : ℝ) / 2 * n) * (2 ^ ((3 : ℝ) / 2) * ((n : ℝ) + 1) ^ (-q)) :=
          mul_lt_mul_of_pos_left (by nlinarith) h4
      _ = _ := by ring
  · have h1 : 1 < (2 : ℝ) ^ ((3 : ℝ) / 2 - q) := Real.one_lt_rpow (by norm_num) (by linarith)
    have h2 := noTwoThirds_pos q hn
    nlinarith [rpow_mul_xq_le_succ hq0 hn]

lemma monotone_xq {q : ℝ} (hq1 : 1 < q) (hq2 : q < 3 / 2) : Monotone (xq q) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [noTwoThirds_zero (by linarith)]
    exact (noTwoThirds_pos q one_pos).le
  · exact (noTwoThirds_lt_succ hq2 hn).le

lemma exists_lt_xq {q : ℝ} (hq1 : 0 < q) (hq2 : q < 3 / 2) (t : ℝ) : ∃ n, t < xq q n := by
  set r : ℝ := 2 ^ ((3 : ℝ) / 2 - q)
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) (by linarith)
  have hk : ∀ k : ℕ, r ^ k * xq q 1 ≤ xq q (k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc r ^ (k + 1) * xq q 1 = r * (r ^ k * xq q 1) := by ring
        _ ≤ r * xq q (k + 1) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ xq q (k + 1 + 1) := rpow_mul_xq_le_succ hq1 (Nat.succ_pos k)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt t hr
  refine ⟨n + 1, lt_of_lt_of_le hn (le_trans ?_ (hk n))⟩
  have := one_le_xq_one q
  have : 0 ≤ r ^ n := by positivity
  nlinarith

lemma lawQ_apply (q : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    lawQ q s = ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) * s.indicator 1 (xq q (k + 1)) := by
  rw [lawQ, Measure.sum_apply _ hs]
  congr 1
  funext k
  rw [Measure.smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]

instance (q : ℝ) : IsProbabilityMeasure (lawQ q) := by
  constructor
  rw [lawQ_apply q MeasurableSet.univ]
  have h := TailsStrict.tsum_two_inv_tail 0
  simp only [zero_le, ↓reduceIte, pow_zero] at h
  simpa using h

theorem strictMono_xq {q : ℝ} (hq : q < 3 / 2) : StrictMono fun k : ℕ => xq q (k + 1) :=
  strictMono_nat_of_lt_succ fun k => noTwoThirds_lt_succ hq (Nat.succ_pos k)

theorem ae_pos_lawQ (q : ℝ) : ∀ᵐ x ∂(lawQ q), 0 < x := by
  rw [ae_iff]
  have h : {x : ℝ | ¬ 0 < x} = Iic 0 := by ext x; simp
  rw [h, lawQ_apply q measurableSet_Iic]
  refine ENNReal.tsum_eq_zero.2 fun k => ?_
  have : xq q (k + 1) ∉ Iic 0 := by
    simpa using noTwoThirds_pos q (Nat.succ_pos k)
  simp [this]

theorem cdf_lawQ (q t : ℝ) :
    cdf (lawQ q) t = ∑' k : ℕ, if xq q (k + 1) ≤ t then (1 / 2 : ℝ) ^ (k + 1) else 0 := by
  have h : cdf (lawQ q) t = (lawQ q).real (Iic t) := cdf_eq_real _ _
  rw [h, measureReal_def, lawQ_apply q measurableSet_Iic,
    ENNReal.tsum_toReal_eq fun k => by
      by_cases hk : xq q (k + 1) ∈ Iic t <;> simp [hk]]
  congr 1
  funext k
  by_cases hk : xq q (k + 1) ≤ t
  · simp [hk]
  · simp [hk]

lemma lawQ_Ioi_xq {q : ℝ} (hq : q < 3 / 2) (k : ℕ) :
    lawQ q (Ioi (xq q (k + 1))) = (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
  rw [lawQ_apply q measurableSet_Ioi, ← TailsStrict.tsum_two_inv_tail (k + 1)]
  congr 1
  funext j
  have hiff : xq q (j + 1) ∈ Ioi (xq q (k + 1)) ↔ k + 1 ≤ j := by
    rw [mem_Ioi, (strictMono_xq hq).lt_iff_lt]
    omega
  by_cases hj : k + 1 ≤ j
  · simp [hiff.2 hj, hj]
  · have : xq q (j + 1) ∉ Ioi (xq q (k + 1)) := fun h => hj (hiff.1 h)
    simp [this, hj]

lemma one_sub_cdf_lawQ (q t : ℝ) : 1 - cdf (lawQ q) t = (lawQ q).real (Ioi t) := by
  have h : cdf (lawQ q) t = (lawQ q).real (Iic t) := cdf_eq_real _ _
  rw [h, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]

theorem cdf_lawQ_xq {q : ℝ} (hq : q < 3 / 2) (k : ℕ) :
    cdf (lawQ q) (xq q (k + 1)) = 1 - (1 / 2) ^ (k + 1) := by
  have h := one_sub_cdf_lawQ q (xq q (k + 1))
  rw [measureReal_def, lawQ_Ioi_xq hq] at h
  simp only [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at h
  rw [one_div]
  linarith

lemma noTwoThirds_rpow_two_thirds (q : ℝ) (n : ℕ) :
    xq q n ^ ((2 : ℝ) / 3) = 2 ^ n * (n : ℝ) ^ (-q * (2 / 3)) := by
  unfold xq
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (Nat.cast_nonneg _),
    show (3 : ℝ) / 2 * n * (2 / 3) = n by ring, Real.rpow_natCast]

lemma two_inv_pow_eq_ofReal (n : ℕ) :
    (2⁻¹ : ℝ≥0∞) ^ n = ENNReal.ofReal ((2⁻¹ : ℝ) ^ n) := by
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
  simp

theorem not_integrable_rpow_lawQ {q : ℝ} (hq : q < 3 / 2) :
    ¬ Integrable (fun x : ℝ => x ^ ((2 : ℝ) / 3)) (lawQ q) := by
  intro h
  have hlt := h.lintegral_lt_top
  rw [lawQ, lintegral_sum_measure] at hlt
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul] at hlt
  have hterm : ∀ k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) * ENNReal.ofReal (xq q (k + 1) ^ ((2 : ℝ) / 3)) =
      ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ (-q * (2 / 3))) := by
    intro k
    rw [two_inv_pow_eq_ofReal, ← ENNReal.ofReal_mul (by positivity), noTwoThirds_rpow_two_thirds]
    congr 1
    have h0 : (2⁻¹ : ℝ) ^ (k + 1) * 2 ^ (k + 1) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
    rw [← mul_assoc, h0, one_mul]
  simp only [hterm] at hlt
  have h2 : Summable fun k : ℕ => (((k + 1 : ℕ) : ℝ)) ^ (-q * (2 / 3)) :=
    (ENNReal.summable_toReal hlt.ne).congr fun k =>
      ENNReal.toReal_ofReal (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have h4 := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-q * (2 / 3))) 1).1 h2
  have := Real.summable_nat_rpow.1 h4
  linarith

lemma two_inv_pow_mul_xq_mul (q : ℝ) {n : ℕ} (hn : 0 < n) :
    (2⁻¹ : ℝ) ^ n * xq q n * ((n : ℝ) ^ q * Real.exp (-(Real.log 2 / 2) * n)) = 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hinv : (n : ℝ) ^ (-q) * (n : ℝ) ^ q = 1 := by
    rw [Real.rpow_neg hn'.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hn' _).ne']
  have e1 : (2⁻¹ : ℝ) ^ n = Real.exp (-Real.log 2 * n) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), Real.log_inv]
  unfold xq
  rw [e1, Real.rpow_def_of_pos two_pos]
  calc Real.exp (-Real.log 2 * n) * (Real.exp (Real.log 2 * (3 / 2 * n)) * (n : ℝ) ^ (-q)) *
        ((n : ℝ) ^ q * Real.exp (-(Real.log 2 / 2) * n))
      = Real.exp (-Real.log 2 * n + Real.log 2 * (3 / 2 * n) + -(Real.log 2 / 2) * n) *
          ((n : ℝ) ^ (-q) * (n : ℝ) ^ q) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ = 1 := by
        rw [show -Real.log 2 * n + Real.log 2 * (3 / 2 * n) + -(Real.log 2 / 2) * n = 0 by ring,
          Real.exp_zero, hinv, one_mul]

theorem not_integrable_lawQ (q : ℝ) : ¬ Integrable id (lawQ q) := by
  intro h
  have hlt := h.lintegral_lt_top
  rw [lawQ, lintegral_sum_measure] at hlt
  simp only [lintegral_smul_measure, lintegral_dirac, id, smul_eq_mul] at hlt
  have hterm : ∀ k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) * ENNReal.ofReal (xq q (k + 1)) =
      ENNReal.ofReal ((2⁻¹ : ℝ) ^ (k + 1) * xq q (k + 1)) := by
    intro k
    rw [two_inv_pow_eq_ofReal, ← ENNReal.ofReal_mul (by positivity)]
  simp only [hterm] at hlt
  set g : ℕ → ℝ := fun n => (2⁻¹ : ℝ) ^ n * xq q n
  have h2 : Summable fun k : ℕ => g (k + 1) :=
    (ENNReal.summable_toReal hlt.ne).congr fun k =>
      ENNReal.toReal_ofReal (mul_nonneg (by positivity) (noTwoThirds_nonneg q _))
  have hg : Tendsto g atTop (𝓝 0) := ((summable_nat_add_iff 1).1 h2).tendsto_atTop_zero
  have hc : Tendsto (fun n : ℕ => (n : ℝ) ^ q * Real.exp (-(Real.log 2 / 2) * n)) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero q _
      (by positivity)).comp tendsto_natCast_atTop_atTop
  have h0 := hg.mul hc
  rw [mul_zero] at h0
  have h1 : Tendsto (fun n : ℕ => g n * ((n : ℝ) ^ q * Real.exp (-(Real.log 2 / 2) * n)))
      atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (eventually_atTop.2
      ⟨1, fun n hn => (two_inv_pow_mul_xq_mul q hn).symm⟩)
  exact one_ne_zero (tendsto_nhds_unique h1 h0)

theorem leftSecondMoment_lawQ (q : ℝ) : LeftSecondMoment (lawQ q) := by
  unfold LeftSecondMoment
  refine MemLp.ae_eq ?_ (MemLp.zero' (μ := lawQ q) (p := 2))
  filter_upwards [ae_pos_lawQ q] with x hx
  simp [hx.le]

lemma lawQ_Ioi_le {q : ℝ} (hmono : Monotone (xq q)) {j : ℕ} {t : ℝ} (ht : xq q j ≤ t) :
    lawQ q (Ioi t) ≤ (2⁻¹ : ℝ≥0∞) ^ j := by
  rw [lawQ_apply q measurableSet_Ioi, ← TailsStrict.tsum_two_inv_tail j]
  refine ENNReal.tsum_le_tsum fun k => ?_
  by_cases hm : xq q (k + 1) ∈ Ioi t
  · have hjk : j ≤ k := by
      by_contra hjk
      have := hmono (show k + 1 ≤ j by omega)
      exact absurd (lt_of_lt_of_le (mem_Ioi.1 hm) (le_trans this ht)) (lt_irrefl _)
    simp [hm, hjk]
  · simp [hm]

lemma lawQ_real_Ioi_le {q : ℝ} (hmono : Monotone (xq q)) {j : ℕ} {t : ℝ} (ht : xq q j ≤ t) :
    (lawQ q).real (Ioi t) ≤ (2⁻¹ : ℝ) ^ j := by
  rw [measureReal_def]
  have := ENNReal.toReal_mono (by simp : (2⁻¹ : ℝ≥0∞) ^ j ≠ ⊤) (lawQ_Ioi_le hmono ht)
  simpa using this

lemma two_inv_pow_rpow_mul_xq (q : ℝ) (j : ℕ) :
    ((2⁻¹ : ℝ) ^ j) ^ ((3 : ℝ) / 2) * xq q (j + 1) =
      2 ^ ((3 : ℝ) / 2) * ((j : ℝ) + 1) ^ (-q) := by
  have h0 : ((2⁻¹ : ℝ) ^ j) ^ ((3 : ℝ) / 2) * 2 ^ ((3 : ℝ) / 2 * j) = 1 := by
    rw [inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), mul_comm (j : ℝ)]
    exact inv_mul_cancel₀ (by positivity)
  rw [noTwoThirds_succ]
  calc ((2⁻¹ : ℝ) ^ j) ^ ((3 : ℝ) / 2) *
        (2 ^ ((3 : ℝ) / 2) * 2 ^ ((3 : ℝ) / 2 * j) * ((j : ℝ) + 1) ^ (-q))
      = (((2⁻¹ : ℝ) ^ j) ^ ((3 : ℝ) / 2) * 2 ^ ((3 : ℝ) / 2 * j)) *
          (2 ^ ((3 : ℝ) / 2) * ((j : ℝ) + 1) ^ (-q)) := by ring
    _ = _ := by rw [h0, one_mul]

lemma lintegral_piece_lawQ {q : ℝ} (hmono : Monotone (xq q)) (j : ℕ) :
    ∫⁻ t in Ico (xq q j) (xq q (j + 1)), ENNReal.ofReal ((lawQ q).real (Ioi t) ^ ((3 : ℝ) / 2)) ≤
      ENNReal.ofReal (2 ^ ((3 : ℝ) / 2) * ((j : ℝ) + 1) ^ (-q)) := by
  have hc : 0 ≤ ((2⁻¹ : ℝ) ^ j) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  calc ∫⁻ t in Ico (xq q j) (xq q (j + 1)), ENNReal.ofReal ((lawQ q).real (Ioi t) ^ ((3 : ℝ) / 2))
      ≤ ∫⁻ _ in Ico (xq q j) (xq q (j + 1)), ENNReal.ofReal (((2⁻¹ : ℝ) ^ j) ^ ((3 : ℝ) / 2)) :=
        setLIntegral_mono measurable_const fun t ht => ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow measureReal_nonneg (lawQ_real_Ioi_le hmono ht.1) (by norm_num))
    _ = ENNReal.ofReal (((2⁻¹ : ℝ) ^ j) ^ ((3 : ℝ) / 2)) *
          ENNReal.ofReal (xq q (j + 1) - xq q j) := by
        rw [setLIntegral_const, Real.volume_Ico]
    _ ≤ ENNReal.ofReal (((2⁻¹ : ℝ) ^ j) ^ ((3 : ℝ) / 2) * xq q (j + 1)) := by
        rw [← ENNReal.ofReal_mul hc]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (by linarith [noTwoThirds_nonneg q j]) hc)
    _ = ENNReal.ofReal (2 ^ ((3 : ℝ) / 2) * ((j : ℝ) + 1) ^ (-q)) := by
        rw [two_inv_pow_rpow_mul_xq]

theorem condC2_lawQ {q : ℝ} (hq1 : 1 < q) (hq2 : q < 3 / 2) : CondC2 (lawQ q) := by
  have hmono := monotone_xq hq1 hq2
  unfold CondC2
  simp_rw [one_sub_cdf_lawQ]
  have hmeas : Measurable fun t : ℝ => (lawQ q).real (Ioi t) ^ ((3 : ℝ) / 2) :=
    (Antitone.measurable fun a b h => measureReal_mono (Ioi_subset_Ioi h)).pow_const _
  rw [TailsStrict.integrableOn_Ioi_iff_lintegral hmeas fun t _ => Real.rpow_nonneg measureReal_nonneg _]
  have hcover : Ioi (0 : ℝ) ⊆ ⋃ j : ℕ, Ico (xq q j) (xq q (j + 1)) := by
    intro t ht
    classical
    have hex : ∃ n, t < xq q n := exists_lt_xq (by linarith) hq2 t
    have hn : t < xq q (Nat.find hex) := Nat.find_spec hex
    have hn0 : Nat.find hex ≠ 0 := by
      intro h0
      rw [h0, noTwoThirds_zero (by linarith)] at hn
      exact absurd (mem_Ioi.1 ht) (not_lt.2 hn.le)
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    refine mem_iUnion.2 ⟨j, ?_, ?_⟩
    · exact not_lt.1 (Nat.find_min hex (show j < Nat.find hex by omega))
    · rw [hj] at hn; exact hn
  have hs : Summable fun j : ℕ => 2 ^ ((3 : ℝ) / 2) * ((j : ℝ) + 1) ^ (-q) := by
    have h1 := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-q)) 1).2
      (Real.summable_nat_rpow.2 (by linarith))
    exact (h1.congr fun n => by push_cast; rfl).mul_left _
  calc ∫⁻ t in Ioi 0, ENNReal.ofReal ((lawQ q).real (Ioi t) ^ ((3 : ℝ) / 2))
      ≤ ∫⁻ t in ⋃ j : ℕ, Ico (xq q j) (xq q (j + 1)),
          ENNReal.ofReal ((lawQ q).real (Ioi t) ^ ((3 : ℝ) / 2)) := lintegral_mono_set hcover
    _ ≤ ∑' j : ℕ, ∫⁻ t in Ico (xq q j) (xq q (j + 1)),
          ENNReal.ofReal ((lawQ q).real (Ioi t) ^ ((3 : ℝ) / 2)) := lintegral_iUnion_le _ _
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (2 ^ ((3 : ℝ) / 2) * ((j : ℝ) + 1) ^ (-q)) :=
        ENNReal.tsum_le_tsum (lintegral_piece_lawQ hmono)
    _ = ENNReal.ofReal (∑' j : ℕ, 2 ^ ((3 : ℝ) / 2) * ((j : ℝ) + 1) ^ (-q)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hs).symm
    _ < ∞ := ENNReal.ofReal_lt_top

end NoTwoThirds

end QuantileProcess.IntegratedQuantile
