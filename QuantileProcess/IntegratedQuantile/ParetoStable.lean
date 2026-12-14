/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.LorenzSlow
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Pareto

/-!
# The stable limit for the Pareto law: kernel bounds

For `1 < α < 2` and an i.i.d. sample `X` with law `μ`, `μ(x, ∞) = x^{-α}` for `x ≥ 1`, the
normalized sums `n^{-1/α} ∑_{i<n} (X_i - E X)` converge in distribution to the law with
characteristic function `t ↦ exp(α I(t))`, where
`I(t) = ∫_0^∞ (e^{itx} - 1 - itx) x^{-α-1} dx` (`paretoStableIntegral`). The proof is a direct
characteristic-function computation:

* `eq_paretoMeasure_of_paretoTail`: the law is `paretoMeasure 1 α` (density `α x^{-α-1}` on
  `[1, ∞)`);
* `integral_paretoMeasure_exp_sub_scale`: for `r > 0`, the change of variables `x = y/r` gives
  `E(e^{irtX} - 1 - irtX) = α r^α ∫_r^∞ (e^{ity} - 1 - ity) y^{-α-1} dy`; with `r = n^{-1/α}`,
  `n r^α = 1`;
* `paretoStableCLT`: `φ_{S_n}(t) = φ_{X-EX}(n^{-1/α} t)^n → exp(α I(t))`, through
  `(1 + z_n/n)^n → e^z`;
* existence of the limit law (`exists_tendstoInDistribution_of_tendsto_charFun`): the
  characteristic functions converge to a function continuous at `0`
  (`continuousAt_paretoStableCharFun_zero`), so the laws are tight, Prokhorov's theorem gives a
  limit point along an ultrafilter, its characteristic function is the limit, and Lévy's theorem
  gives convergence of the whole sequence.

This file holds the kernel bounds and the continuity of the limit at `0`.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Kernel bounds -/

/-- `‖e^{iu} - 1 - iu‖ ≤ 3 u²`. -/
theorem norm_exp_mul_I_sub_one_sub_le_sq (u : ℝ) :
    ‖Complex.exp (u * Complex.I) - 1 - u * Complex.I‖ ≤ 3 * u ^ 2 := by
  rcases le_or_gt |u| 1 with hu | hu
  · have hz : ‖(u : ℂ) * Complex.I‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact hu
    have hb := Complex.exp_bound hz (n := 2) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, zero_add] at hb
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at hb
    have e : Complex.exp (u * Complex.I) - 1 - u * Complex.I =
        Complex.exp (u * Complex.I) - (1 + u * Complex.I) := by ring
    rw [e]
    have hb' : ‖Complex.exp (u * Complex.I) - (1 + u * Complex.I)‖ ≤ |u| ^ 2 * (3 / 4) := by
      convert hb using 2
      norm_num [Nat.factorial]
    rw [sq_abs] at hb'
    nlinarith [sq_nonneg u]
  · have a1 := norm_sub_le (Complex.exp (u * Complex.I) - 1) (u * Complex.I)
    have a2 := norm_sub_le (Complex.exp (u * Complex.I)) 1
    rw [Complex.norm_exp_ofReal_mul_I, norm_one] at a2
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at a1
    have : |u| ≤ u ^ 2 := by
      rw [← sq_abs]; nlinarith
    linarith

/-- `‖e^{iu} - 1 - iu‖ ≤ 3 |u|`. -/
theorem norm_exp_mul_I_sub_one_sub_le_abs (u : ℝ) :
    ‖Complex.exp (u * Complex.I) - 1 - u * Complex.I‖ ≤ 3 * |u| := by
  rcases le_or_gt |u| 1 with hu | hu
  · have h := norm_exp_mul_I_sub_one_sub_le_sq u
    have : u ^ 2 ≤ |u| := by rw [← sq_abs]; nlinarith [abs_nonneg u]
    linarith [abs_nonneg u]
  · have a1 := norm_sub_le (Complex.exp (u * Complex.I) - 1) (u * Complex.I)
    have a2 := norm_sub_le (Complex.exp (u * Complex.I)) 1
    rw [Complex.norm_exp_ofReal_mul_I, norm_one] at a2
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at a1
    linarith

theorem norm_paretoStableKernel_le_sq {α t x : ℝ} (hx : 0 < x) :
    ‖paretoStableKernel α t x‖ ≤ 3 * t ^ 2 * x ^ (1 - α) := by
  unfold paretoStableKernel
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx _)]
  have h := norm_exp_mul_I_sub_one_sub_le_sq (t * x)
  push_cast at h
  have hpow : x ^ 2 * x ^ (-α - 1) = x ^ (1 - α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx]
    congr 1
    push_cast
    ring
  calc ‖Complex.exp (t * x * Complex.I) - 1 - t * x * Complex.I‖ * x ^ (-α - 1) ≤
        3 * (t * x) ^ 2 * x ^ (-α - 1) :=
        mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hx.le _)
    _ = 3 * t ^ 2 * (x ^ 2 * x ^ (-α - 1)) := by ring
    _ = 3 * t ^ 2 * x ^ (1 - α) := by rw [hpow]

theorem norm_paretoStableKernel_le_abs {α t x : ℝ} (hx : 0 < x) :
    ‖paretoStableKernel α t x‖ ≤ 3 * |t| * x ^ (-α) := by
  unfold paretoStableKernel
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx _)]
  have h := norm_exp_mul_I_sub_one_sub_le_abs (t * x)
  push_cast at h
  have hpow : x * x ^ (-α - 1) = x ^ (-α) := by
    have := Real.rpow_add hx 1 (-α - 1)
    rw [Real.rpow_one, show (1 : ℝ) + (-α - 1) = -α by ring] at this
    exact this.symm
  rw [abs_mul, abs_of_pos hx] at h
  calc ‖Complex.exp (t * x * Complex.I) - 1 - t * x * Complex.I‖ * x ^ (-α - 1) ≤
        3 * (|t| * x) * x ^ (-α - 1) :=
        mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hx.le _)
    _ = 3 * |t| * (x * x ^ (-α - 1)) := by ring
    _ = 3 * |t| * x ^ (-α) := by rw [hpow]

theorem integrableOn_rpow_one_sub_Ioc_zero_one {α : ℝ} (hα2 : α < 2) :
    IntegrableOn (fun x : ℝ => x ^ (1 - α)) (Ioc 0 1) := by
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  exact (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr (by linarith)

theorem integrableOn_rpow_neg_Ioi_one {α : ℝ} (hα1 : 1 < α) :
    IntegrableOn (fun x : ℝ => x ^ (-α)) (Ioi 1) :=
  integrableOn_Ioi_rpow_of_lt (by linarith) one_pos

theorem integrableOn_paretoStableKernel {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (t : ℝ) :
    IntegrableOn (paretoStableKernel α t) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  constructor
  · refine ((integrableOn_rpow_one_sub_Ioc_zero_one hα2).const_mul (3 * t ^ 2)).mono'
      (measurable_paretoStableKernel α t).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact norm_paretoStableKernel_le_sq hx.1
  · refine ((integrableOn_rpow_neg_Ioi_one hα1).const_mul (3 * |t|)).mono'
      (measurable_paretoStableKernel α t).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact norm_paretoStableKernel_le_abs (by linarith [mem_Ioi.mp hx])

/-- The exponent integral `I(t) = ∫_0^∞ (e^{itx} - 1 - itx) x^{-α-1} dx`. -/
noncomputable def paretoStableIntegral (α t : ℝ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), paretoStableKernel α t x

theorem norm_paretoStableIntegral_le {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (t : ℝ) :
    ‖paretoStableIntegral α t‖ ≤ 3 * t ^ 2 * (∫ x in Ioc (0 : ℝ) 1, x ^ (1 - α)) +
      3 * |t| * (∫ x in Ioi (1 : ℝ), x ^ (-α)) := by
  have hk := integrableOn_paretoStableKernel hα1 hα2 t
  unfold paretoStableIntegral
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hk.mono_set Ioc_subset_Ioi_self) (hk.mono_set (Ioi_subset_Ioi zero_le_one))]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le
      ((integrableOn_rpow_one_sub_Ioc_zero_one hα2).const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact norm_paretoStableKernel_le_sq hx.1
  · rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le ((integrableOn_rpow_neg_Ioi_one hα1).const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact norm_paretoStableKernel_le_abs (by linarith [mem_Ioi.mp hx])

theorem paretoStableIntegral_zero (α : ℝ) : paretoStableIntegral α 0 = 0 := by
  unfold paretoStableIntegral paretoStableKernel
  simp

theorem tendsto_paretoStableIntegral_zero {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    Tendsto (paretoStableIntegral α) (𝓝 0) (𝓝 0) := by
  set A := ∫ x in Ioc (0 : ℝ) 1, x ^ (1 - α)
  set B := ∫ x in Ioi (1 : ℝ), x ^ (-α)
  have hg : Tendsto (fun t : ℝ => 3 * t ^ 2 * A + 3 * |t| * B) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => 3 * t ^ 2 * A + 3 * |t| * B) := by fun_prop
    simpa using hc.tendsto 0
  exact squeeze_zero_norm (norm_paretoStableIntegral_le hα1 hα2) hg

/-- The limit characteristic function `exp(α I(t))`. -/
noncomputable def paretoStableCharFun (α t : ℝ) : ℂ := Complex.exp (α * paretoStableIntegral α t)

theorem continuousAt_paretoStableCharFun_zero {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    ContinuousAt (paretoStableCharFun α) 0 := by
  unfold ContinuousAt paretoStableCharFun
  rw [paretoStableIntegral_zero, mul_zero]
  have h := (tendsto_paretoStableIntegral_zero hα1 hα2).const_mul (α : ℂ)
  rw [mul_zero] at h
  exact (Complex.continuous_exp.tendsto 0).comp h

end QuantileProcess.IntegratedQuantile
