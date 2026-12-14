/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The remainder kernel

For `u a b : ℝ` the remainder kernel is

`r(u; a, b) = (u - a)₊ - (u - b)₊ + (a - b) 1{b < u}`.

It measures the error of linearizing `a ↦ (u - a)₊` at `b` (`pos_sub_pos_eq`). This file proves
its nonnegativity, the support and size bound `0 ≤ r(u; a, b) ≤ |a - b| 1{|u - b| ≤ |a - b|}`,
and the integral identity `∫₀¹ r(u; a, b) du = (a - b)² / 2` for `a, b ∈ [0, 1]`.
-/

namespace QuantileProcess.IntegratedQuantile

open Set MeasureTheory

/-- The remainder kernel `r(u; a, b) = (u - a)₊ - (u - b)₊ + (a - b) 1{b < u}`. -/
noncomputable def remainderKernel (u a b : ℝ) : ℝ :=
  max (u - a) 0 - max (u - b) 0 + if b < u then a - b else 0

/-- The linearization identity `(u - a)₊ - (u - b)₊ = -(a - b) 1{b < u} + r(u; a, b)`. -/
theorem pos_sub_pos_eq (u a b : ℝ) :
    max (u - a) 0 - max (u - b) 0 =
      -(if b < u then a - b else 0) + remainderKernel u a b := by
  unfold remainderKernel; ring

/-- The remainder kernel is nonnegative. -/
theorem remainderKernel_nonneg (u a b : ℝ) : 0 ≤ remainderKernel u a b := by
  unfold remainderKernel
  simp only [max_def]
  split_ifs <;> linarith

/-- The support and size bound `r(u; a, b) ≤ |a - b| 1{|u - b| ≤ |a - b|}`. -/
theorem remainderKernel_le (u a b : ℝ) :
    remainderKernel u a b ≤ if |u - b| ≤ |a - b| then |a - b| else 0 := by
  unfold remainderKernel
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

/-- `∫₀¹ (u - a)₊ du = (1 - a)² / 2` for `a ∈ [0, 1]`. -/
theorem integral_pos_sub {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∫ u in (0 : ℝ)..1, max (u - a) 0 = (1 - a) ^ 2 / 2 := by
  have hc : Continuous fun u : ℝ => max (u - a) 0 := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := a) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have h1 : ∫ u in (0 : ℝ)..a, max (u - a) 0 = ∫ _ in (0 : ℝ)..a, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le ha0] at hu
    exact max_eq_right (by linarith [hu.2])
  have h2 : ∫ u in a..1, max (u - a) 0 = ∫ u in a..1, (u - a) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le ha1] at hu
    exact max_eq_left (by linarith [hu.1])
  have h3 := intervalIntegral.integral_comp_sub_right (fun x : ℝ => x) (a := a) (b := 1) a
  rw [h1, h2, intervalIntegral.integral_zero, zero_add, h3, sub_self, integral_id]
  ring

/-- `∫₀¹ 1{b < u} du = 1 - b` for `b ∈ [0, 1]`. -/
theorem integral_indicator_lt {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ∫ u in (0 : ℝ)..1, (if b < u then (1 : ℝ) else 0) = 1 - b := by
  have hm : Monotone fun u : ℝ => if b < u then (1 : ℝ) else 0 := by
    intro x y hxy
    dsimp only
    split_ifs <;> linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := b) (hm.intervalIntegrable)
    (hm.intervalIntegrable)]
  have h1 : ∫ u in (0 : ℝ)..b, (if b < u then (1 : ℝ) else 0) = ∫ _ in (0 : ℝ)..b, (0 : ℝ) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu => ?_)
    rw [uIoc_of_le hb0] at hu
    simp [not_lt.mpr hu.2]
  have h2 : ∫ u in b..1, (if b < u then (1 : ℝ) else 0) = ∫ _ in b..1, (1 : ℝ) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu => ?_)
    rw [uIoc_of_le hb1] at hu
    simp [hu.1]
  rw [h1, h2, intervalIntegral.integral_zero, zero_add, intervalIntegral.integral_const,
    smul_eq_mul, mul_one]

/-- `∫₀¹ r(u; a, b) du = (a - b)² / 2` for `a, b ∈ [0, 1]`. -/
theorem integral_remainderKernel {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) :
    ∫ u in (0 : ℝ)..1, remainderKernel u a b = (a - b) ^ 2 / 2 := by
  have hc (c : ℝ) : Continuous fun u : ℝ => max (u - c) 0 := by fun_prop
  have hm : Monotone fun u : ℝ => if b < u then (1 : ℝ) else 0 := by
    intro x y hxy
    dsimp only
    split_ifs <;> linarith
  have hr : (fun u => remainderKernel u a b) =
      fun u => (max (u - a) 0 - max (u - b) 0) + (a - b) * (if b < u then (1 : ℝ) else 0) := by
    funext u; unfold remainderKernel; split_ifs <;> ring
  have hd : Continuous fun u : ℝ => max (u - a) 0 - max (u - b) 0 := by fun_prop
  rw [hr, intervalIntegral.integral_add (hd.intervalIntegrable _ _)
    (hm.intervalIntegrable.const_mul _), intervalIntegral.integral_sub
    ((hc a).intervalIntegrable _ _) ((hc b).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_pos_sub ha0 ha1,
    integral_pos_sub hb0 hb1, integral_indicator_lt hb0 hb1]
  ring

end QuantileProcess.IntegratedQuantile
