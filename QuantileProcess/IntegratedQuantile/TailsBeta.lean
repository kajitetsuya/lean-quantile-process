/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.TailsStrict

/-!
# The β-family: (W) and an infinite mean for every `β ≥ 0`

The laws `μ_β` (`TailsStrict.lawB`) on `[0, ∞)` with survival function
`F̄_β(x) = (1 + x)^{-2/3} (log (e + x))^{-β}`, `β ≥ 0`. Every law of the family satisfies (W),
has finite moments of every order `r ∈ (0, 2/3)`, and has an infinite mean
(`TailsStrict.not_integrable_lawB` covers only `β ≤ 1`).

* `condW_lawB`: (W) holds for every `β ≥ 0`: `X ≥ 0` almost surely and
  `F̄_β² ≤ (1 + x)^{-4/3}`.
* `survB_ge_inv`: `F̄_β(t) ≥ c_β (e + t)⁻¹` for `t ≥ 0`, with `c_β > 0`, from
  `log y ≤ y^ε / ε` with `ε = 1/(3(β + 1))`.
* `not_integrable_posPart_lawB_of_nonneg`, `not_integrable_lawB_of_nonneg`: `E X = ∞` for every
  `β ≥ 0`, since `∫_0^∞ (e + t)⁻¹ dt = ∞`.
* `lawB_family`: the three statements together with (C4) (`condC4_lawB`).
-/

namespace QuantileProcess.IntegratedQuantile

namespace TailsStrict

open Set Filter Topology MeasureTheory ProbabilityTheory Real QuantileProcess.Core
open scoped ENNReal

/-- `μ_β` is carried by `[0, ∞)`: `μ_β((-∞, 0]) = 0`. -/
lemma lawB_Iic_zero (β : ℝ) (hβ : 0 ≤ β) : lawB β (Iic 0) = 0 := by
  rw [lawB, (stB β).measure_Iic (tendsto_stB_atBot β) 0, stB_apply hβ, sub_zero, cdfB,
    survT_of_nonpos β le_rfl, sub_self, ENNReal.ofReal_zero]

/-- `X ≥ 0` almost surely under `μ_β`. -/
lemma ae_nonneg_lawB (β : ℝ) (hβ : 0 ≤ β) : ∀ᵐ x ∂(lawB β), 0 ≤ x := by
  refine ae_iff.mpr (measure_mono_null (fun x hx => ?_) (lawB_Iic_zero β hβ))
  simp only [mem_ofPred_eq, not_le] at hx
  exact hx.le

/-- `F̄_β ≤ (1 + x)^{-2/3}` for `x ≥ 0`. -/
lemma survB_le_rpow {β x : ℝ} (hβ : 0 ≤ β) (hx : 0 ≤ x) :
    survB β x ≤ (1 + x) ^ (-(2 / 3 : ℝ)) := by
  unfold survB
  have a2 : logE x ^ (-β) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_logE hx) (by linarith)
  have a4 : 0 ≤ (1 + x) ^ (-(2 / 3 : ℝ)) := Real.rpow_nonneg (by linarith) _
  nlinarith

/-- Every law of the β-family satisfies (W). -/
theorem condW_lawB (β : ℝ) (hβ : 0 ≤ β) : CondW (lawB β) := by
  refine ⟨?_, ?_⟩
  · refine (integrable_zero ℝ ℝ (lawB β)).congr ?_
    filter_upwards [ae_nonneg_lawB β hβ] with x hx
    simp only [Pi.zero_apply]
    exact (max_eq_right (by linarith)).symm
  · simp_rw [one_sub_cdf_lawB β hβ]
    refine integrableOn_one_add_rpow.mono'
      (by fun_prop : Measurable fun x => survT β x ^ 2).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)
    have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
    have hA : (0 : ℝ) < 1 + x := by linarith
    rw [Real.norm_of_nonneg (sq_nonneg _), survT_of_nonneg β hx0]
    have h1 := survB_le_rpow hβ hx0
    have h0 := (survB_pos β hx0).le
    calc survB β x ^ 2 ≤ ((1 + x) ^ (-(2 / 3 : ℝ))) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = (1 + x) ^ (-(4 / 3 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le]
        norm_num

/-- A lower bound `F̄_β(t) ≥ c_β (e + t)⁻¹` for `t ≥ 0`, with `c_β > 0`. -/
lemma survB_ge_inv {β : ℝ} (hβ : 0 ≤ β) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → c * (Real.exp 1 + t)⁻¹ ≤ survB β t := by
  set ε : ℝ := 1 / (3 * (β + 1)) with hεdef
  have hε : 0 < ε := by positivity
  have hεβ : ε * β ≤ 1 / 3 := by
    rw [hεdef, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  set c : ℝ := (ε⁻¹) ^ (-β) with hcdef
  have hc : 0 < c := Real.rpow_pos_of_pos (inv_pos.mpr hε) _
  refine ⟨c, hc, fun t ht => ?_⟩
  set y : ℝ := Real.exp 1 + t with hydef
  have hy1 : 1 ≤ y := by have := one_le_exp_one; linarith
  have hy0 : 0 < y := by linarith
  have hL := logE_pos ht
  -- `L ≤ y^ε / ε`
  have hLa : logE t ≤ y ^ ε * ε⁻¹ := by
    rw [← div_eq_mul_inv]
    exact Real.log_le_rpow_div hy0.le hε
  -- `L^{-β} ≥ c y^{-ε β} ≥ c y^{-1/3}`
  have h1 : (y ^ ε * ε⁻¹) ^ (-β) ≤ logE t ^ (-β) :=
    Real.rpow_le_rpow_of_nonpos hL hLa (by linarith)
  have h2 : (y ^ ε * ε⁻¹) ^ (-β) = y ^ (-(ε * β)) * c := by
    rw [Real.mul_rpow (Real.rpow_nonneg hy0.le _) (inv_nonneg.mpr hε.le), ← Real.rpow_mul hy0.le]
    congr 2
    ring
  have h3 : y ^ (-(1 / 3 : ℝ)) ≤ y ^ (-(ε * β)) :=
    Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
  -- `(1 + t)^{-2/3} ≥ y^{-2/3}`
  have h4 : y ^ (-(2 / 3 : ℝ)) ≤ (1 + t) ^ (-(2 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [one_le_exp_one]) (by norm_num)
  have h5 : y⁻¹ = y ^ (-(2 / 3 : ℝ)) * y ^ (-(1 / 3 : ℝ)) := by
    rw [← Real.rpow_add hy0, show (-(2 / 3 : ℝ) + -(1 / 3)) = -1 by norm_num, Real.rpow_neg_one]
  have p1 : 0 ≤ y ^ (-(2 / 3 : ℝ)) := Real.rpow_nonneg hy0.le _
  have p2 : 0 ≤ y ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hy0.le _
  have p3 : 0 ≤ logE t ^ (-β) := Real.rpow_nonneg hL.le _
  unfold survB
  calc c * y⁻¹ = y ^ (-(2 / 3 : ℝ)) * (y ^ (-(1 / 3 : ℝ)) * c) := by rw [h5]; ring
    _ ≤ y ^ (-(2 / 3 : ℝ)) * (y ^ (-(ε * β)) * c) := by gcongr
    _ ≤ (1 + t) ^ (-(2 / 3 : ℝ)) * logE t ^ (-β) := by
        rw [← h2]
        exact mul_le_mul h4 h1 (Real.rpow_nonneg (by positivity) _)
          (Real.rpow_nonneg (by linarith) _)

/-- `∫_0^∞ (e + t)⁻¹ dt = ∞`. -/
lemma not_integrableOn_inv_exp_add :
    ¬ IntegrableOn (fun t : ℝ => (Real.exp 1 + t)⁻¹) (Ioi 0) := by
  refine not_integrableOn_Ioi_of_deriv (g := logE) (fun x hx => hasDerivAt_logE hx)
    (fun x hx => ?_) tendsto_logE_atTop
  exact inv_nonneg.mpr (by have := Real.exp_pos 1; have : (0 : ℝ) < x := hx; linarith)

/-- For every `β ≥ 0`, `E X₊ = ∞` under `μ_β`. -/
theorem not_integrable_posPart_lawB_of_nonneg {β : ℝ} (hβ : 0 ≤ β) :
    ¬ Integrable (fun ω : ℝ => max ω 0) (lawB β) := by
  intro h
  have h1 : Integrable (fun ω : ℝ => (max ω 0) ^ (1 : ℝ)) (lawB β) := by
    simpa only [Real.rpow_one] using h
  rw [integrable_pow_lawB_iff β hβ one_pos] at h1
  simp only [sub_self, Real.rpow_zero, mul_one] at h1
  obtain ⟨c, hc, hle⟩ := survB_ge_inv hβ
  apply not_integrableOn_inv_exp_add
  have h2 : IntegrableOn (fun t : ℝ => c * (Real.exp 1 + t)⁻¹) (Ioi 0) := by
    refine Integrable.mono' h1
      (by fun_prop : Measurable fun t : ℝ => c * (Real.exp 1 + t)⁻¹).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
    have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
    rw [Real.norm_of_nonneg (mul_nonneg hc.le (inv_nonneg.mpr (by
      have := Real.exp_pos 1; linarith))), survT_of_nonneg β ht0]
    exact hle t ht0
  have h3 : IntegrableOn (fun t : ℝ => c⁻¹ * (c * (Real.exp 1 + t)⁻¹)) (Ioi 0) :=
    h2.const_mul c⁻¹
  refine IntegrableOn.congr_fun h3 (fun t _ => ?_) measurableSet_Ioi
  field_simp

/-- For every `β ≥ 0`, the mean of `μ_β` is infinite. -/
theorem not_integrable_lawB_of_nonneg {β : ℝ} (hβ : 0 ≤ β) : ¬ Integrable id (lawB β) :=
  fun h => not_integrable_posPart_lawB_of_nonneg hβ h.pos_part

/-- **The β-family**: every law `μ_β`, `β ≥ 0`, satisfies (W), has finite
moments of every order `r ∈ (0, 2/3)` (C4), and has an infinite mean. -/
theorem lawB_family (β : ℝ) (hβ : 0 ≤ β) :
    CondW (lawB β) ∧ CondC4 (lawB β) ∧ ¬ Integrable id (lawB β) :=
  ⟨condW_lawB β hβ, condC4_lawB β hβ, not_integrable_lawB_of_nonneg hβ⟩

end TailsStrict

end QuantileProcess.IntegratedQuantile
