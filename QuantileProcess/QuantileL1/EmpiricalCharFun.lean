/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.QuantileL1.BridgeL1
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# The empirical process side of the identification of its limit

Let `X` be an i.i.d. sample from `μ` with cdf `F`, `∫ √(F(1 - F)) < ∞`, and `L ∈ L¹(ℝ)*`.

* `integral_indKer_mul`: `E (1(X ≤ a) - F(a))(1(X ≤ b) - F(b)) = min(F a, F b) - F(a) F(b)`.
* `empStepL1 k x n`: the grid approximation of `√n (F_n - F)`.
* `eLpNorm_empErr_le`: the `L²(P)` norm of the approximation error at `s` is at most
  `√(gridVar F k s)`, for every `n`.
* `tendsto_integral_exp_empStepL1`: `E e^{i L(empStepL1 k X n)} → e^{-σ²_k(L)/2}` as `n → ∞`, by
  the central limit theorem on `ℝ`.
* `enorm_charFunDual_sub_le`: if `√n (F_n - F) → ν` in distribution, then
  `‖ν̂(L) - e^{-σ²_k(L)/2}‖ ≤ ‖L‖ ∫ √(gridVar F k)`.
-/

namespace QuantileProcess.QuantileL1

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core Complex
open scoped ENNReal

variable {k : ℕ}

/-! ### Moments of the kernel under the law -/

section Law

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem measurable_indKer_left (F : ℝ → ℝ) (s : ℝ) : Measurable fun y => indKer F y s :=
  (Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
    measurable_const).sub_const _

theorem abs_indKer_le {F : ℝ → ℝ} (hF : IsCDF F) (y s : ℝ) : |indKer F y s| ≤ 1 := by
  have := hF.nonneg s
  have := hF.le_one s
  rw [abs_le]
  simp only [indKer]
  split_ifs <;> constructor <;> linarith

theorem memLp_indKer_left {F : ℝ → ℝ} (hF : IsCDF F) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (s : ℝ) : MemLp (fun y => indKer F y s) 2 ν :=
  MemLp.of_bound (measurable_indKer_left F s).aestronglyMeasurable 1
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact abs_indKer_le hF y s)

theorem integral_indKer_mul (a b : ℝ) :
    ∫ y, indKer (cdf μ) y a * indKer (cdf μ) y b ∂μ =
      min (cdf μ a) (cdf μ b) - cdf μ a * cdf μ b := by
  set F := cdf μ
  have hF := isCDF_cdf μ
  have e : (fun y => indKer F y a * indKer F y b) = fun y =>
      (if y ≤ min a b then (1 : ℝ) else 0) - F b * (if y ≤ a then 1 else 0) -
        F a * (if y ≤ b then 1 else 0) + F a * F b := by
    funext y
    simp only [indKer, le_min_iff]
    split_ifs <;> simp_all <;> ring
  have hi : ∀ c : ℝ, Integrable (fun y : ℝ => if y ≤ c then (1 : ℝ) else 0) μ := fun c =>
    Integrable.of_bound (Measurable.ite (measurableSet_le measurable_id measurable_const)
      measurable_const measurable_const).aestronglyMeasurable 1
      (ae_of_all _ fun y => by split_ifs <;> simp)
  have j1 : Integrable (fun y : ℝ => if y ≤ min a b then (1 : ℝ) else 0) μ := hi _
  have j2 : Integrable (fun y : ℝ => F b * (if y ≤ a then (1 : ℝ) else 0)) μ := (hi a).const_mul _
  have j3 : Integrable (fun y : ℝ => F a * (if y ≤ b then (1 : ℝ) else 0)) μ := (hi b).const_mul _
  have j12 : Integrable (fun y : ℝ => (if y ≤ min a b then (1 : ℝ) else 0) -
      F b * (if y ≤ a then (1 : ℝ) else 0)) μ := j1.sub j2
  have j123 : Integrable (fun y : ℝ => (if y ≤ min a b then (1 : ℝ) else 0) -
      F b * (if y ≤ a then (1 : ℝ) else 0) - F a * (if y ≤ b then (1 : ℝ) else 0)) μ := j12.sub j3
  rw [e, integral_add j123 (integrable_const _), integral_sub j12 j3,
    integral_sub j1 j2, integral_const_mul, integral_const_mul,
    Core.integral_ite_le_eq_cdf, Core.integral_ite_le_eq_cdf, Core.integral_ite_le_eq_cdf, integral_const,
    probReal_univ, one_smul, hF.mono.map_min]
  ring

theorem integral_indKer_eq_zero (s : ℝ) : ∫ y, indKer (cdf μ) y s ∂μ = 0 := by
  have hi : Integrable (fun y : ℝ => if y ≤ s then (1 : ℝ) else 0) μ :=
    Integrable.of_bound (Measurable.ite (measurableSet_le measurable_id measurable_const)
      measurable_const measurable_const).aestronglyMeasurable 1
      (ae_of_all _ fun y => by split_ifs <;> simp)
  simp only [indKer]
  rw [integral_sub hi (integrable_const _), Core.integral_ite_le_eq_cdf, integral_const,
    probReal_univ, one_smul, sub_self]

theorem integral_indKer_sub_sq {s g : ℝ} (hsg : s ≤ g) :
    ∫ y, (indKer (cdf μ) y s - indKer (cdf μ) y g) ^ 2 ∂μ =
      (cdf μ g - cdf μ s) * (1 - (cdf μ g - cdf μ s)) := by
  have hF := isCDF_cdf μ
  have h2 := fun c => memLp_indKer_left hF μ c
  have e : (fun y => (indKer (cdf μ) y s - indKer (cdf μ) y g) ^ 2) = fun y =>
      indKer (cdf μ) y s * indKer (cdf μ) y s - 2 * (indKer (cdf μ) y s * indKer (cdf μ) y g) +
        indKer (cdf μ) y g * indKer (cdf μ) y g := by
    funext y; ring
  have i1 : Integrable (fun y => indKer (cdf μ) y s * indKer (cdf μ) y s) μ :=
    (h2 s).integrable_mul (h2 s)
  have i2 : Integrable (fun y => 2 * (indKer (cdf μ) y s * indKer (cdf μ) y g)) μ :=
    ((h2 s).integrable_mul (h2 g)).const_mul 2
  have i3 : Integrable (fun y => indKer (cdf μ) y g * indKer (cdf μ) y g) μ :=
    (h2 g).integrable_mul (h2 g)
  have i12 : Integrable (fun y => indKer (cdf μ) y s * indKer (cdf μ) y s -
      2 * (indKer (cdf μ) y s * indKer (cdf μ) y g)) μ := i1.sub i2
  rw [e, integral_add i12 i3, integral_sub i1 i2, integral_const_mul, integral_indKer_mul,
    integral_indKer_mul, integral_indKer_mul, min_self, min_self,
    min_eq_left (hF.mono hsg)]
  ring

theorem integral_indKer_sq (s : ℝ) :
    ∫ y, (indKer (cdf μ) y s) ^ 2 ∂μ = cdf μ s * (1 - cdf μ s) := by
  simp_rw [sq]
  rw [integral_indKer_mul, min_self]
  ring

end Law

/-! ### The sample level -/

section Sample

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
  (hPQ : ∫⁻ x, ENNReal.ofReal √(cdf μ x * (1 - cdf μ x)) < ∞)

include hPQ in
theorem coeFn_empProcL1_eq_sum_indKer (x : ℕ → ℝ) (n : ℕ) :
    (empProcL1 (isCDF_cdf μ) hPQ x n : ℝ → ℝ) =ᵐ[volume]
      fun s => (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, indKer (cdf μ) (x i) s := by
  have hall : ∀ᵐ s ∂(volume : Measure ℝ), ∀ i ∈ Finset.range n,
      (embKer (isCDF_cdf μ) hPQ (x i) : ℝ → ℝ) s = indKer (cdf μ) (x i) s :=
    (Filter.eventually_all_finset _).mpr fun i _ => MemLp.coeFn_toLp _
  filter_upwards [Lp.coeFn_smul (√(n : ℝ))⁻¹
      (∑ i ∈ Finset.range n, embKer (isCDF_cdf μ) hPQ (x i)),
    Lp.coeFn_finsetSum (μ := volume) (p := 1) (Finset.range n)
      (fun i => embKer (isCDF_cdf μ) hPQ (x i)), hall] with s h1 h2 h3
  rw [empProcL1, h1, Pi.smul_apply, h2, Finset.sum_apply, Finset.sum_congr rfl h3, smul_eq_mul]

/-- The grid approximation of `√n (F_n - F)`. -/
noncomputable def empStepL1 (μ : Measure ℝ) (k : ℕ) (x : ℕ → ℝ) (n : ℕ) : L1Real :=
  stepL1 k fun j => (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, indKer (cdf μ) (x i) (gridPt k j)

/-- The representative of `empStepL1`. -/
noncomputable def empStepFn (μ : Measure ℝ) (k : ℕ) (x : ℕ → ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  if s ∈ Ico (-(k : ℝ)) k then
    (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, indKer (cdf μ) (x i) (gridUp k s)
  else 0

theorem coeFn_empStepL1 (hk : 0 < k) (x : ℕ → ℝ) (n : ℕ) :
    (empStepL1 μ k x n : ℝ → ℝ) =ᵐ[volume] empStepFn μ k x n := by
  filter_upwards [coeFn_stepL1 hk (fun j => (√(n : ℝ))⁻¹ *
    ∑ i ∈ Finset.range n, indKer (cdf μ) (x i) (gridPt k j))] with s hs
  rw [empStepL1, hs, empStepFn]
  rfl

/-- The error kernel `indKer(y, s) - indKer(y, gridUp k s) 1_{[-k,k)}(s)`. -/
noncomputable def gridErr (μ : Measure ℝ) (k : ℕ) (y s : ℝ) : ℝ :=
  indKer (cdf μ) y s - if s ∈ Ico (-(k : ℝ)) k then indKer (cdf μ) y (gridUp k s) else 0

theorem measurable_indKer_uncurry (F : ℝ → ℝ) (hF : Measurable F) :
    Measurable (Function.uncurry (indKer F)) :=
  (Measurable.ite (measurableSet_le measurable_fst measurable_snd) measurable_const
    measurable_const).sub (hF.comp measurable_snd)

theorem measurable_gridErr_uncurry (k : ℕ) : Measurable (Function.uncurry (gridErr μ k)) := by
  have hm := measurable_indKer_uncurry (cdf μ) (isCDF_cdf μ).measurable
  refine hm.sub (Measurable.ite (measurableSet_Ico.preimage measurable_snd) ?_ measurable_const)
  exact hm.comp (measurable_fst.prodMk ((measurable_gridUp k).comp measurable_snd))

theorem integral_gridErr_sq (hk : 0 < k) (s : ℝ) :
    ∫ y, gridErr μ k y s ^ 2 ∂μ = gridVar (cdf μ) k s := by
  by_cases hs : s ∈ Ico (-(k : ℝ)) k
  · simp only [gridErr, hs, ite_true, gridVar]
    exact integral_indKer_sub_sq (lt_gridUp hk s).le
  · simp only [gridErr, hs, ite_false, sub_zero, gridVar]
    exact integral_indKer_sq s

theorem integral_gridErr (s : ℝ) : ∫ y, gridErr μ k y s ∂μ = 0 := by
  have hF := isCDF_cdf μ
  by_cases hs : s ∈ Ico (-(k : ℝ)) k
  · simp only [gridErr, hs, ite_true]
    rw [integral_sub ((memLp_indKer_left hF μ s).integrable one_le_two)
      ((memLp_indKer_left hF μ _).integrable one_le_two), integral_indKer_eq_zero,
      integral_indKer_eq_zero, sub_self]
  · simp only [gridErr, hs, ite_false, sub_zero]
    exact integral_indKer_eq_zero s

theorem abs_gridErr_le (y s : ℝ) : |gridErr μ k y s| ≤ 2 := by
  have hF := isCDF_cdf μ
  unfold gridErr
  split_ifs
  · exact (abs_sub _ _).trans (by linarith [abs_indKer_le hF y s, abs_indKer_le hF y (gridUp k s)])
  · rw [sub_zero]; exact (abs_indKer_le hF y s).trans (by norm_num)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ} (hX : IIDSample μ P X)

include hX in
theorem map_eq_law (i : ℕ) : P.map (X i) = μ :=
  ((hX.identDistrib i).map_eq).trans hX.map_eq

include hX in
/-- **The `L²(P)` norm of the error at `s` is at most `√(gridVar F k s)`.** -/
theorem eLpNorm_empErr_le (hk : 0 < k) (n : ℕ) (s : ℝ) :
    eLpNorm (fun ω => (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, gridErr μ k (X i ω) s) 2 P ≤
      ENNReal.ofReal √(gridVar (cdf μ) k s) := by
  have hm : ∀ i, Measurable fun ω => gridErr μ k (X i ω) s := fun i =>
    (measurable_gridErr_uncurry k).comp ((hX.measurable i).prodMk measurable_const)
  have h2 : ∀ i, MemLp (fun ω => gridErr μ k (X i ω) s) 2 P := fun i =>
    MemLp.of_bound (hm i).aestronglyMeasurable 2
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact abs_gridErr_le _ _)
  have hlaw : ∀ i (f : ℝ → ℝ), AEStronglyMeasurable f μ →
      ∫ ω, f (X i ω) ∂P = ∫ y, f y ∂μ := fun i f hf => by
    rw [← map_eq_law hX i] at hf ⊢
    exact (integral_map (hX.measurable i).aemeasurable hf).symm
  have hgm : Measurable fun y => gridErr μ k y s :=
    (measurable_gridErr_uncurry k).comp (measurable_id.prodMk measurable_const)
  have hsum := integral_sq_sum (P := P) (Finset.range n) (fun _ => (√(n : ℝ))⁻¹) h2
  have hcross : ∀ i i', i ≠ i' →
      ∫ ω, gridErr μ k (X i ω) s * gridErr μ k (X i' ω) s ∂P = 0 := by
    intro i i' hii'
    have hind : IndepFun (fun ω => gridErr μ k (X i ω) s) (fun ω => gridErr μ k (X i' ω) s) P :=
      (hX.indep.indepFun hii').comp hgm hgm
    have := hind.integral_mul_eq_mul_integral (hm i).aestronglyMeasurable
      (hm i').aestronglyMeasurable
    simp only [Pi.mul_apply] at this
    rw [this, hlaw i _ hgm.aestronglyMeasurable, integral_gridErr, zero_mul]
  have hdiag : ∀ i, ∫ ω, gridErr μ k (X i ω) s * gridErr μ k (X i ω) s ∂P =
      gridVar (cdf μ) k s := by
    intro i
    rw [hlaw i (fun y => gridErr μ k y s * gridErr μ k y s)
      (hgm.mul hgm).aestronglyMeasurable, ← integral_gridErr_sq hk s]
    simp_rw [sq]
  have hval : ∫ ω, ((√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, gridErr μ k (X i ω) s) ^ 2 ∂P ≤
      gridVar (cdf μ) k s := by
    have e : (fun ω => ((√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, gridErr μ k (X i ω) s) ^ 2) =
        fun ω => (∑ i ∈ Finset.range n, (√(n : ℝ))⁻¹ * gridErr μ k (X i ω) s) ^ 2 := by
      funext ω; rw [Finset.mul_sum]
    rw [e, hsum]
    have hin : ∀ i ∈ Finset.range n, ∑ i' ∈ Finset.range n, (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ *
        ∫ ω, gridErr μ k (X i ω) s * gridErr μ k (X i' ω) s ∂P =
          (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ * gridVar (cdf μ) k s := by
      intro i hi
      rw [Finset.sum_eq_single i (fun i' _ hne => by rw [hcross i i' hne.symm, mul_zero])
        (fun h => absurd hi h), hdiag]
    rw [Finset.sum_congr rfl hin, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hv := gridVar_nonneg (isCDF_cdf μ) hk s
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hv]
    · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hn'.le, mul_inv_cancel₀ hn'.ne', one_mul]
  have hmem : MemLp (fun ω => (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, gridErr μ k (X i ω) s) 2 P :=
    (memLp_finsetSum _ fun i _ => h2 i).const_mul _
  rw [eLpNorm_two_eq hmem]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hval)

end Sample

end QuantileProcess.QuantileL1
