/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.TailsBlock
import QuantileProcess.IntegratedQuantile.TailsAlexiewicz

/-!
# The law of the increments of the limit in `A(0, 1)`

`map_increment_eq_gaussianReal`: for an i.i.d. sample with law `μ`, if `E[K(X₁)²] < ∞` and
`U_n = ∫_0^· W_n ⇝ ν` in `C([0, 1])`, then for `0 ≤ a ≤ c < 1` the increment `g(c) - g(a)` has
law `N(0, Var g_{a,c}(X₁))` under `ν`, with `g_{a,c}` the block function.

Proof. By the exact decomposition,
`U_n(c) - U_n(a) = n^{-1/2} ∑_{i<n} (g_{a,c}(X_i) - E g_{a,c}(X₁)) + ∫_a^c R_n`, using
`∫_0^u ψ_x = g_{0,u}(x) - E g_{0,u}(X₁)` (`integral_psiL_eq`) and `g_{a,c} = g_{0,c} - g_{0,a}`.
Since `|g_{a,c}| ≤ 2|K|`, `g_{a,c}(X₁)` is square integrable, and the central limit theorem
gives the Gaussian limit of the sum. `0 ≤ ∫_a^c R_n ≤ ∫_0^1 R_n → 0` in probability under (R3),
which `E[K(X₁)²] < ∞` implies. By Slutsky's lemma `U_n(c) - U_n(a) ⇝ N(0, Var g_{a,c}(X₁))`, and
by the continuous mapping theorem `U_n(c) - U_n(a) ⇝ ν ∘ (g ↦ g(c) - g(a))⁻¹`; limits in
distribution are unique.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core

section Law

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Under (W), `g_{0,u}` is `μ`-integrable for `u ∈ [0, 1]`, since `|g_{0,u}| ≤ 2|K|`. -/
theorem integrable_blockFun_zero (hW : CondW μ) (u : unitInterval) :
    Integrable (blockFun (cdf μ) 0 u) μ := by
  have hF := isCDF_cdf μ
  refine ((integrable_intSurvivalFn hW).norm.const_mul 2).mono'
    (continuous_blockFun hF le_rfl u.2.1 u.2.2).measurable.aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact abs_blockFun_le hF le_rfl u.2.1 u.2.2 _

/-- The primitive of the linear part at `u < 1`, for all data `x`:
`∫_0^u n^{-1/2} ∑_{i<n} ψ_{x_i} = n^{-1/2} ∑_{i<n} (g_{0,u}(x_i) - ∫ g_{0,u} dμ)`. -/
theorem primL1_linL1_apply (hW : CondW μ) (x : ℕ → ℝ) (n : ℕ) (u : unitInterval)
    (hu : (u : ℝ) < 1) :
    primL1 (linL1 μ x n) u =
      (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (blockFun (cdf μ) 0 u (x i) -
        ∫ y, blockFun (cdf μ) 0 u y ∂μ) := by
  rw [linL1_eq hW, map_smul, map_sum, ContinuousMap.smul_apply, ContinuousMap.coe_sum,
    Finset.sum_apply, smul_eq_mul]
  simp only [primL1_toLp]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_psiL_eq hW.1 (x i) hu, ← (integral_min_quantile_swap hW.1 hu).2]
  rfl

/-- The increment of the primitive of the linear part over `[a, c]`, `0 ≤ a ≤ c < 1`, is the
normalized centered sum of the block variables `g_{a,c}(x_i)`. -/
theorem primL1_linL1_sub (hW : CondW μ) (x : ℕ → ℝ) (n : ℕ) {a c : unitInterval}
    (hac : a ≤ c) (hc : (c : ℝ) < 1) :
    primL1 (linL1 μ x n) c - primL1 (linL1 μ x n) a =
      (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, blockFun (cdf μ) a c (x i) -
        n * ∫ y, blockFun (cdf μ) a c y ∂μ) := by
  have hF := isCDF_cdf μ
  have hac' : (a : ℝ) ≤ c := hac
  have hg : ∀ y, blockFun (cdf μ) a c y = blockFun (cdf μ) 0 c y - blockFun (cdf μ) 0 a y :=
    blockFun_eq_sub hF a.2.1 hac' c.2.2
  have hE : ∫ y, blockFun (cdf μ) a c y ∂μ =
      ∫ y, blockFun (cdf μ) 0 c y ∂μ - ∫ y, blockFun (cdf μ) 0 a y ∂μ := by
    simp only [hg]
    exact integral_sub (integrable_blockFun_zero hW c) (integrable_blockFun_zero hW a)
  rw [primL1_linL1_apply hW x n c hc, primL1_linL1_apply hW x n a (hac'.trans_lt hc), hE]
  simp only [hg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

end Law

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} {X : ℕ → Ω → ℝ}

end QuantileProcess.IntegratedQuantile
