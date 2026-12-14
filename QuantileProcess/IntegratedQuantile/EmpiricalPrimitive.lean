/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.Core.Spaces.Primitive
import QuantileProcess.Core.Empirical.Defs

/-!
# The primitive of the empirical process

With the index functions `h_{-∞} = 0`, `h_x(u) = u ∧ x - x 1{x < 0}` for real `x` and
`h_∞(u) = u` (`hIdx`), the primitive of the empirical process `𝔽_n = √n (F_n - F)` is

  `J𝔽_n = -n^{-1/2} ∑_{i<n} (h_·(x_i) - ∫ h_· dμ)`,

an element of `C(EReal, ℝ)` (`empPrim μ x n`, for a data sequence `x`; the random version is
`empPrim μ (fun i => X i ω) n`).

* `empPrim_bot`: `J𝔽_n(-∞) = 0`, so `J𝔽_n ∈ C_e`.
* `empPrim_top`: `J𝔽_n(∞) = -n^{-1/2} ∑_{i<n} (x_i - ∫ y dμ)`.
* `measurable_empPrim`: `J𝔽_n` is a Borel random element of `C(EReal, ℝ)`.
* `empPrim_eq_integral`: for a law with a finite first moment and real `t`,
  `J𝔽_n(t) = ∫_{-∞}^t 𝔽_n`, a genuine (Lebesgue) integral (`integrableOn_empProc`).
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

variable {μ : Measure ℝ}

/-- The primitive of the empirical process, `J𝔽_n = -n^{-1/2} ∑_{i<n} (h_·(x_i) - ∫ h_· dμ)`, as
an element of `C(EReal, ℝ)`. -/
noncomputable def empPrim (μ : Measure ℝ) (x : ℕ → ℝ) (n : ℕ) : C(EReal, ℝ) :=
  -((√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, (hC (x i) - meanC μ))

theorem empPrim_apply (hμ : Integrable id μ) (x : ℕ → ℝ) (n : ℕ) (e : EReal) :
    empPrim μ x n e =
      -((√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (hIdx e (x i) - ∫ y, hIdx e y ∂μ)) := by
  simp [empPrim, ContinuousMap.coe_sum, Finset.sum_apply, meanC_apply hμ]

/-- The value of `J𝔽_n` for the law of a random variable `X₀`, with the mean written on the
underlying probability space. -/
theorem empPrim_map_apply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X₀ : Ω → ℝ}
    (hX₀ : Integrable X₀ P) (hm : Measurable X₀) (x : ℕ → ℝ) (n : ℕ) (e : EReal) :
    empPrim (P.map X₀) x n e =
      -((√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (hIdx e (x i) - ∫ ω, hIdx e (X₀ ω) ∂P)) := by
  simp [empPrim, ContinuousMap.coe_sum, Finset.sum_apply, meanC_map hX₀ hm]

/-- `J𝔽_n(-∞) = 0`, so `J𝔽_n ∈ C_e`. -/
@[simp] theorem empPrim_bot (μ : Measure ℝ) (x : ℕ → ℝ) (n : ℕ) : empPrim μ x n ⊥ = 0 := by
  by_cases hμ : Integrable id μ
  · simp [empPrim_apply hμ]
  · simp [empPrim, ContinuousMap.coe_sum, Finset.sum_apply, meanC, hμ]

theorem empPrim_mem_Ce (μ : Measure ℝ) (x : ℕ → ℝ) (n : ℕ) : empPrim μ x n ∈ Ce :=
  mem_Ce.mpr (empPrim_bot μ x n)

/-- `J𝔽_n(∞) = -n^{-1/2} ∑_{i<n} (x_i - ∫ y dμ)`. -/
theorem empPrim_top (hμ : Integrable id μ) (x : ℕ → ℝ) (n : ℕ) :
    empPrim μ x n ⊤ = -((√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (x i - ∫ y, y ∂μ)) := by
  simp [empPrim_apply hμ]

/-- `J𝔽_n` depends continuously on the data (product topology on `ℕ → ℝ`). -/
theorem continuous_empPrim (μ : Measure ℝ) (n : ℕ) :
    Continuous fun x : ℕ → ℝ => empPrim μ x n := by
  have hcomp : ∀ i, Continuous fun x : ℕ → ℝ => hC (x i) - meanC μ := fun i =>
    (continuous_hC.comp (continuous_apply i)).sub continuous_const
  exact ((continuous_finsetSum (Finset.range n) fun i _ => hcomp i).const_smul
    (√(n : ℝ))⁻¹).neg

/-- `J𝔽_n` is a Borel measurable random element of `C(EReal, ℝ)`. -/
theorem measurable_empPrim {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (μ : Measure ℝ) (n : ℕ) :
    Measurable fun ω => empPrim μ (fun i => X i ω) n :=
  (continuous_empPrim μ n).measurable.comp (measurable_pi_iff.mpr hX)

/-! ### The primitive as an integral -/

section Integral

variable [IsProbabilityMeasure μ]

theorem empProc_eq (x : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    empProc μ x n t = √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      (if x i ≤ t then (1 : ℝ) else 0) - μ.real {y | id y ≤ t}) := by
  rw [empProc, empCdf, cdf_eq_real]
  rfl

/-- For a law with a finite first moment and real `t`, the empirical process `𝔽_n` is integrable
on `(-∞, t]`. -/
theorem integrableOn_empProc (hμ : Integrable id μ) (x : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    IntegrableOn (empProc μ x n) (Iic t) := by
  have hsumint : IntegrableOn
      (fun s => ∑ i ∈ Finset.range n, (if x i ≤ s then (1 : ℝ) else 0)) (Iic t) :=
    integrable_finsetSum _ fun i _ => integrableOn_Iic_indicator t (x i)
  have h := ((hsumint.const_mul (n : ℝ)⁻¹).sub
    (integral_Iic_cdf (P := μ) hμ measurable_id t).1).const_mul (√(n : ℝ))
  refine IntegrableOn.congr_fun h (fun s _ => ?_) measurableSet_Iic
  rw [empProc_eq]
  rfl

/-- For a law with a finite first moment and real `t`, `J𝔽_n(t) = ∫_{-∞}^t 𝔽_n`, so `J𝔽_n` is
the primitive of `𝔽_n`. The integral is a genuine one by `integrableOn_empProc`. -/
theorem empPrim_eq_integral (hμ : Integrable id μ) (x : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    empPrim μ x n t = ∫ s in Iic t, empProc μ x n s := by
  obtain ⟨hFint, hF⟩ := integral_Iic_cdf (P := μ) hμ measurable_id t
  set E := ∫ y, max (t - id y) 0 ∂μ with hEdef
  have hsumint : IntegrableOn
      (fun s => ∑ i ∈ Finset.range n, (if x i ≤ s then (1 : ℝ) else 0)) (Iic t) :=
    integrable_finsetSum _ fun i _ => integrableOn_Iic_indicator t (x i)
  simp_rw [empProc_eq]
  rw [integral_const_mul, integral_sub (hsumint.const_mul _) hFint, integral_const_mul,
    integral_finsetSum _ fun i _ => integrableOn_Iic_indicator t (x i), hF]
  simp_rw [integral_Iic_indicator]
  have hh : ∀ u : ℝ, hIdx t u = t - (if t < 0 then t else 0) - max (t - u) 0 := by
    intro u
    rw [hIdx_coe]
    simp only [max_def, min_def]
    split_ifs <;> linarith
  have hE : ∫ y, hIdx t y ∂μ = t - (if t < 0 then t else 0) - E := by
    have hmax : Integrable (fun y => max (t - id y) 0) μ :=
      ((integrable_const t).sub hμ).pos_part
    simp_rw [hh]
    change ∫ y, (t - if t < 0 then t else 0) - max (t - id y) 0 ∂μ = _
    rw [integral_sub (integrable_const _) hmax, integral_const]
    simp [hEdef]
  have hsum : ∑ i ∈ Finset.range n, (hIdx t (x i) - ∫ y, hIdx t y ∂μ) =
      n * E - ∑ i ∈ Finset.range n, max (t - x i) 0 := by
    rw [Finset.sum_congr rfl fun i _ => (by rw [hh, hE]; ring :
      hIdx t (x i) - ∫ y, hIdx t y ∂μ = E - max (t - x i) 0),
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [empPrim_apply hμ, hsum]
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp
  · have hn : (0 : ℝ) < n := by exact_mod_cast hpos
    have hsq : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn.le
    have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
    have hninv : (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ := by rw [← mul_inv, hsq]
    have hinv : (√(n : ℝ))⁻¹ = √(n : ℝ) * (n : ℝ)⁻¹ := by
      rw [hninv, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
    have hn1 : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hn.ne'
    rw [hinv]
    linear_combination (-(√(n : ℝ)) * E) * hn1

end Integral

end QuantileProcess.IntegratedQuantile
