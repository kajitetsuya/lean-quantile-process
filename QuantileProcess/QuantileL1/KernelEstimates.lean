/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.QuantileL1.Defs
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Basic.Real.Sign

/-!
# The kernel `χ_t` of the proof of Theorem 2.1

For `g : ℝ → ℝ` and `t > 0`,
`χ_t(u, v) = 1(v + t (g(v) ∧ 0) < u ≤ v + t (g(v) ∨ 0))` (`chi g t u v`). With `g` continuous
and vanishing off `(0, 1)` (the function `g ∈ C[0, 1]`, `g(0) = g(1) = 0`, of the paper, extended
by zero):

* `sign_mul_chi`: `sgn(g(v)) χ_t(u, v) = 1(v + t g(v) ≥ u) - 1(v ≥ u)`;
* `lintegral_chi_du`, display (13): `∫ χ_t(u, v) du = t |g(v)|`;
* `abs_sub_le_of_chi_ne_zero`, display (14): `χ_t(u, v) ≠ 0 → |v - u| ≤ t |g(v)|`;
* `lintegral_chi_dv_le`, display (17): `∫_0^1 χ_t(u, v) dv ≤ t |g(u)| + 2 t ε`;
* `lintegral_chi_dv_ge`, displays (18)-(19): `∫_0^1 χ_t(u, v) dv ≥ t |g(u)| - 2 t ε` when the
  relevant interval lies in `(0, 1)` and `g` varies by at most `ε` on it.
-/

namespace QuantileProcess.QuantileL1

open Set Filter Topology MeasureTheory
open scoped ENNReal

variable {g : ℝ → ℝ} {t u v ε : ℝ}

/-- `χ_t(u, v) = 1(v + t (g(v) ∧ 0) < u ≤ v + t (g(v) ∨ 0))`. -/
noncomputable def chi (g : ℝ → ℝ) (t u v : ℝ) : ℝ :=
  if v + t * min (g v) 0 < u ∧ u ≤ v + t * max (g v) 0 then 1 else 0

theorem chi_nonneg : 0 ≤ chi g t u v := by
  unfold chi
  split_ifs <;> norm_num

theorem chi_le_one : chi g t u v ≤ 1 := by
  unfold chi
  split_ifs <;> norm_num

theorem chi_eq_one_of_ne_zero (h : chi g t u v ≠ 0) :
    v + t * min (g v) 0 < u ∧ u ≤ v + t * max (g v) 0 := by
  unfold chi at h
  split_ifs at h with hc
  · exact hc
  · exact absurd rfl h

theorem chi_eq_one (h : v + t * min (g v) 0 < u ∧ u ≤ v + t * max (g v) 0) : chi g t u v = 1 := by
  simp [chi, h]

/-- `sgn(g(v)) χ_t(u, v) = 1(v + t g(v) ≥ u) - 1(v ≥ u)`. -/
theorem sign_mul_chi (ht : 0 < t) :
    Real.sign (g v) * chi g t u v =
      (if u ≤ v + t * g v then 1 else 0) - (if u ≤ v then 1 else 0) := by
  rcases lt_trichotomy (g v) 0 with hneg | hzero | hpos
  · have hmin : min (g v) 0 = g v := min_eq_left hneg.le
    have hmax : max (g v) 0 = 0 := max_eq_right hneg.le
    have htg : t * g v < 0 := mul_neg_of_pos_of_neg ht hneg
    simp only [chi, hmin, hmax, mul_zero, add_zero, Real.sign_of_neg hneg]
    by_cases h1 : u ≤ v
    · by_cases h2 : u ≤ v + t * g v
      · have : ¬ (v + t * g v < u) := not_lt.mpr h2
        simp [h1, h2, this]
      · simp [h1, h2, not_le.mp h2]
    · have h2 : ¬ u ≤ v + t * g v := fun h => h1 (h.trans (by linarith))
      simp [h1, h2]
  · simp [chi, hzero, Real.sign_zero]
  · have hmin : min (g v) 0 = 0 := min_eq_right hpos.le
    have hmax : max (g v) 0 = g v := max_eq_left hpos.le
    simp only [chi, hmin, hmax, mul_zero, add_zero, Real.sign_of_pos hpos, one_mul]
    by_cases h1 : u ≤ v
    · have h2 : u ≤ v + t * g v := h1.trans (by nlinarith)
      simp [h1, h2, not_lt.mpr h1]
    · simp [h1, not_le.mp h1]

/-- Display (14): `χ_t(u, v) ≠ 0 → |v - u| ≤ t |g(v)|`. -/
theorem abs_sub_le_of_chi_ne_zero (ht : 0 ≤ t) (h : chi g t u v ≠ 0) :
    |v - u| ≤ t * |g v| := by
  obtain ⟨h1, h2⟩ := chi_eq_one_of_ne_zero h
  have hmin : -|g v| ≤ min (g v) 0 := le_min (neg_abs_le _) (by linarith [abs_nonneg (g v)])
  have hmax : max (g v) 0 ≤ |g v| := max_le (le_abs_self _) (abs_nonneg _)
  have a1 : t * (-|g v|) ≤ t * min (g v) 0 := mul_le_mul_of_nonneg_left hmin ht
  have a2 : t * max (g v) 0 ≤ t * |g v| := mul_le_mul_of_nonneg_left hmax ht
  rw [abs_le]
  constructor <;> linarith

/-- `χ_t(·, v)` is the indicator of `(v + t (g(v) ∧ 0), v + t (g(v) ∨ 0)]`. -/
theorem chi_eq_indicator (g : ℝ → ℝ) (t v : ℝ) :
    (fun u => ENNReal.ofReal (chi g t u v)) =
      (Ioc (v + t * min (g v) 0) (v + t * max (g v) 0)).indicator 1 := by
  funext u
  simp only [chi, Set.indicator_apply, mem_Ioc, Pi.one_apply]
  split_ifs <;> simp

/-- Display (13): `∫ χ_t(u, v) du = t |g(v)|`. -/
theorem lintegral_chi_du (g : ℝ → ℝ) (t v : ℝ) :
    ∫⁻ u, ENNReal.ofReal (chi g t u v) = ENNReal.ofReal (t * |g v|) := by
  rw [chi_eq_indicator, lintegral_indicator_one measurableSet_Ioc, Real.volume_Ioc]
  congr 1
  rw [show |g v| = max (g v) 0 - min (g v) 0 by rw [max_sub_min_eq_abs, zero_sub, abs_neg]]
  ring

/-- Display (17): if `χ_t(u, v) ≠ 0 → |g(v) - g(u)| ≤ ε` for all `v`, then
`∫ χ_t(u, v) dv ≤ t (|g(u)| + 2ε)`. -/
theorem lintegral_chi_dv_le (ht : 0 < t) (hε : 0 ≤ ε)
    (hclose : ∀ v, chi g t u v ≠ 0 → |g v - g u| ≤ ε) :
    ∫⁻ v, ENNReal.ofReal (chi g t u v) ≤ ENNReal.ofReal (t * (|g u| + 2 * ε)) := by
  set a := u - t * max (g u + ε) 0
  set b := u - t * min (g u - ε) 0
  have hpt : ∀ v, ENNReal.ofReal (chi g t u v) ≤ (Ico a b).indicator 1 v := by
    intro v
    by_cases hc : chi g t u v = 0
    · rw [hc, ENNReal.ofReal_zero]
      exact bot_le
    have hgv := abs_le.mp (hclose v hc)
    obtain ⟨h1, h2⟩ := chi_eq_one_of_ne_zero hc
    have hmem : v ∈ Ico a b := by
      have e1 : g u + ε ≤ max (g u + ε) 0 := le_max_left _ _
      have e2 : min (g u - ε) 0 ≤ g u - ε := min_le_left _ _
      have e3 : min (g u - ε) 0 ≤ 0 := min_le_right _ _
      have e4 : 0 ≤ max (g u + ε) 0 := le_max_right _ _
      rcases le_or_gt 0 (g v) with hv | hv
      · rw [min_eq_right hv, max_eq_left hv, mul_zero, add_zero] at *
        constructor
        · simp only [a]; nlinarith
        · simp only [b]; nlinarith
      · rw [min_eq_left hv.le, max_eq_right hv.le, mul_zero, add_zero] at *
        constructor
        · simp only [a]; nlinarith
        · simp only [b]
          have : min (g u - ε) 0 ≤ g v := (min_le_left _ _).trans (by linarith)
          nlinarith
    rw [indicator_of_mem hmem]
    exact ENNReal.ofReal_le_one.mpr chi_le_one
  calc ∫⁻ v, ENNReal.ofReal (chi g t u v) ≤ ∫⁻ v, (Ico a b).indicator 1 v := lintegral_mono hpt
    _ = ENNReal.ofReal (b - a) := by rw [lintegral_indicator_one measurableSet_Ico, Real.volume_Ico]
    _ ≤ ENNReal.ofReal (t * (|g u| + 2 * ε)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have key : max (g u + ε) 0 - min (g u - ε) 0 ≤ |g u| + 2 * ε := by
          rcases le_or_gt 0 (g u) with hu | hu
          · rw [max_eq_left (by linarith), abs_of_nonneg hu]
            have : -ε ≤ min (g u - ε) 0 := le_min (by linarith) (by linarith)
            linarith
          · rw [min_eq_left (by linarith), abs_of_neg hu]
            have : max (g u + ε) 0 ≤ ε := max_le (by linarith) hε
            linarith
        simp only [a, b]
        nlinarith

/-- Displays (18)-(19): if `g` varies by at most `ε` on
`J = [u - t (g(u) ∨ 0) + t ε, u - t (g(u) ∧ 0) - t ε)` and `J ⊆ (0, 1)`, then
`∫_0^1 χ_t(u, v) dv ≥ t (|g(u)| - 2ε)`. -/
theorem lintegral_chi_dv_ge (ht : 0 < t) (hε : 0 < ε)
    (hJ : Ico (u - t * max (g u) 0 + t * ε) (u - t * min (g u) 0 - t * ε) ⊆ Ioo 0 1)
    (hclose : ∀ v ∈ Ico (u - t * max (g u) 0 + t * ε) (u - t * min (g u) 0 - t * ε),
      |g v - g u| ≤ ε) :
    ENNReal.ofReal (t * (|g u| - 2 * ε)) ≤ ∫⁻ v in Ioo 0 1, ENNReal.ofReal (chi g t u v) := by
  set J := Ico (u - t * max (g u) 0 + t * ε) (u - t * min (g u) 0 - t * ε)
  have hone : ∀ v ∈ J, chi g t u v = 1 := by
    intro v hv
    have hgv := abs_le.mp (hclose v hv)
    obtain ⟨hv1, hv2⟩ := hv
    rcases le_or_gt 0 (g u) with hu | hu
    · rw [max_eq_left hu, min_eq_right hu, mul_zero, sub_zero] at *
      have hpos : 0 < g v := by nlinarith
      refine chi_eq_one ?_
      rw [min_eq_right hpos.le, max_eq_left hpos.le, mul_zero, add_zero]
      constructor <;> nlinarith
    · rw [max_eq_right hu.le, min_eq_left hu.le, mul_zero, sub_zero] at *
      have hneg : g v < 0 := by nlinarith
      refine chi_eq_one ?_
      rw [min_eq_left hneg.le, max_eq_right hneg.le, mul_zero, add_zero]
      constructor <;> nlinarith
  calc ENNReal.ofReal (t * (|g u| - 2 * ε))
      ≤ volume J := by
        rw [Real.volume_Ico]
        refine ENNReal.ofReal_le_ofReal ?_
        rcases le_or_gt 0 (g u) with hu | hu
        · rw [max_eq_left hu, min_eq_right hu, abs_of_nonneg hu]
          nlinarith
        · rw [max_eq_right hu.le, min_eq_left hu.le, abs_of_neg hu]
          nlinarith
    _ = ∫⁻ v in J, ENNReal.ofReal (chi g t u v) := by
        rw [setLIntegral_congr_fun measurableSet_Ico (fun v hv => by rw [hone v hv]),
          ENNReal.ofReal_one, setLIntegral_const, one_mul]
    _ ≤ ∫⁻ v in Ioo 0 1, ENNReal.ofReal (chi g t u v) := lintegral_mono_set hJ

end QuantileProcess.QuantileL1
