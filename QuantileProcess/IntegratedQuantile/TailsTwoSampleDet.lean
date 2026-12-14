/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.TailsAlexLinear

/-!
# Two samples: deterministic identities

For a cdf `F`, `K = intSurvivalFn F`, a constant `m`, and data `x : ℕ → ℝ` (only
`x_0, …, x_{n-1}` enter), the endpoint statistic is
`endStat F m n x = n^{-1/2} ∑_{i<n} (K(x_i) - m) + (√n / 2) ∫_ℝ (F_x - F)²`,
with `F_x = empCdf x n`. By the endpoint identity and the exact decomposition, for a law `μ`
under (W) the endpoint `∫_0^1 W_n` of the primitive of the integrated quantile process is the
endpoint statistic of the data with `F = cdf μ` and `m = ∫ K dμ` (`primL1_iqProcL1_one_eq`).

For a second sample `x'`, let `H = (F_x + F_{x'})/2` be the pooled empirical cdf (`poolCdf`)
and `K_H(y) = ∫_0^y (1 - H)` (oriented). With `Δ_i = K_H(x_i) - K_H(x'_i)` (`pairDiff`),
`endStat F m n x - endStat F m n x' = n^{-1/2} ∑_{i<n} Δ_i` (`endStat_sub_endStat`).
Exchanging `x_i` and `x'_i` for `i ∈ s` leaves `H` unchanged and changes the sign of `Δ_i`
for `i ∈ s` (`poolCdf_swap`, `pairDiff_swap`). On `[-M, M]`, `K_H` is within
`∫_{-M}^M |H - F|` of `K = K_F` (`abs_intSurvivalFn_poolCdf_sub_le`).

`swapPerm n s` is the permutation of `ℕ` exchanging `i` and `n + i` for `i ∈ s ⊆ {0, …, n-1}`.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core

/-! ### Definitions -/

/-- The endpoint statistic `n^{-1/2} ∑_{i<n} (K(x_i) - m) + (√n / 2) ∫ (F_x - F)²`. -/
noncomputable def endStat (F : ℝ → ℝ) (m : ℝ) (n : ℕ) (x : ℕ → ℝ) : ℝ :=
  (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (intSurvivalFn F (x i) - m) +
    √(n : ℝ) / 2 * ∫ t, (empCdf x n t - F t) ^ 2

/-- The pooled empirical cdf of `x_0, …, x_{n-1}` and `x'_0, …, x'_{n-1}`. -/
noncomputable def poolCdf (x x' : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (empCdf x n t + empCdf x' n t) / 2

/-- `Δ_i = K_H(x_i) - K_H(x'_i)`, with `H` the pooled empirical cdf. -/
noncomputable def pairDiff (x x' : ℕ → ℝ) (n i : ℕ) : ℝ :=
  intSurvivalFn (poolCdf x x' n) (x i) - intSurvivalFn (poolCdf x x' n) (x' i)

/-- `V_n = n⁻¹ ∑_{i<n} Δ_i²` for the sample `z_0, …, z_{n-1}` and the copy
`z_n, …, z_{2n-1}`. -/
noncomputable def condVar (n : ℕ) (z : ℕ → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, pairDiff z (fun j => z (n + j)) n i ^ 2

/-- The first sample after exchanging `x_i` and `x'_i` for `i ∈ s`. -/
def swapFst (s : Finset ℕ) (x x' : ℕ → ℝ) : ℕ → ℝ := fun i => if i ∈ s then x' i else x i

/-- The second sample after exchanging `x_i` and `x'_i` for `i ∈ s`. -/
def swapSnd (s : Finset ℕ) (x x' : ℕ → ℝ) : ℕ → ℝ := fun i => if i ∈ s then x i else x' i

/-- The permutation of `ℕ` exchanging `i` and `n + i` for `i ∈ s`. -/
def swapPerm (n : ℕ) (s : Finset ℕ) (k : ℕ) : ℕ :=
  if k ∈ s then n + k else if n ≤ k ∧ k - n ∈ s then k - n else k

/-! ### Locality: only the first `n` data points enter -/

theorem endStat_congr {F : ℝ → ℝ} {m : ℝ} {n : ℕ} {x y : ℕ → ℝ} (h : ∀ i < n, x i = y i) :
    endStat F m n x = endStat F m n y := by
  unfold endStat
  rw [Core.empCdf_congr h, Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]]

/-! ### The swap permutation -/

private theorem swapPerm_swapPerm {n : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range n) (k : ℕ) :
    swapPerm n s (swapPerm n s k) = k := by
  have hlt : ∀ j ∈ s, j < n := fun j hj => Finset.mem_range.mp (hs hj)
  unfold swapPerm
  by_cases hk : k ∈ s
  · have hnk : n + k ∉ s := fun h => by have := hlt _ h; omega
    simp [hk, hnk]
  · by_cases hk' : n ≤ k ∧ k - n ∈ s
    · have hk2 : n + (k - n) = k := by omega
      simp [hk, hk', hk2]
    · simp [hk, hk']

theorem swapPerm_injective {n : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range n) :
    Function.Injective (swapPerm n s) :=
  Function.LeftInverse.injective (swapPerm_swapPerm hs)

set_option linter.unusedVariables false in
theorem swapPerm_of_lt {n : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range n) {i : ℕ} (hi : i < n)
    (z : ℕ → ℝ) :
    z (swapPerm n s i) = swapFst s z (fun j => z (n + j)) i := by
  unfold swapPerm swapFst
  by_cases h : i ∈ s
  · simp [h]
  · have : ¬ n ≤ i := by omega
    simp [h, this]

set_option linter.unusedVariables false in
theorem swapPerm_add {n : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range n) {i : ℕ} (hi : i < n)
    (z : ℕ → ℝ) :
    z (swapPerm n s (n + i)) = swapSnd s z (fun j => z (n + j)) i := by
  have hni : n + i ∉ s := fun h => by have := Finset.mem_range.mp (hs h); omega
  unfold swapPerm swapSnd
  by_cases h : i ∈ s <;> simp [h, hni]

/-! ### Swap invariance -/

theorem poolCdf_swap (s : Finset ℕ) (x x' : ℕ → ℝ) (n : ℕ) :
    poolCdf (swapFst s x x') (swapSnd s x x') n = poolCdf x x' n := by
  funext t
  unfold poolCdf empCdf
  rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold swapFst swapSnd
  by_cases h : i ∈ s
  · simp only [h, ite_true]
    ring
  · simp [h]

theorem pairDiff_swap (s : Finset ℕ) (x x' : ℕ → ℝ) (n i : ℕ) :
    pairDiff (swapFst s x x') (swapSnd s x x') n i =
      if i ∈ s then -pairDiff x x' n i else pairDiff x x' n i := by
  unfold pairDiff
  rw [poolCdf_swap]
  unfold swapFst swapSnd
  by_cases h : i ∈ s
  · simp [h]
  · simp [h]

/-! ### Helpers -/

private theorem monotone_poolCdf (x x' : ℕ → ℝ) (n : ℕ) : Monotone (poolCdf x x' n) :=
  fun a b hab => by
    unfold poolCdf
    linarith [monotone_empCdf x n hab, monotone_empCdf x' n hab]

private theorem integrable_empCdf_sub_sq {F : ℝ → ℝ} (hF : IsCDF F)
    (hFl : IntegrableOn F (Iic 0)) (hFr : IntegrableOn (fun t => (1 - F t) ^ 2) (Ioi 0))
    (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) : Integrable fun t => (empCdf x n t - F t) ^ 2 := by
  have ha := isCDF_empCdf x hn
  have hmeas : Measurable fun t => (empCdf x n t - F t) ^ 2 :=
    (ha.mono.measurable.sub hF.mono.measurable).pow_const 2
  have h1 : IntegrableOn (fun t => (empCdf x n t - F t) ^ 2) (Iic 0) := by
    refine Integrable.mono' ((integrableOn_empCdf_Iic x n 0).add hFl) hmeas.aestronglyMeasurable
      (ae_of_all _ fun t => ?_)
    have h0a := ha.nonneg t
    have h1a := ha.le_one t
    have h0b := hF.nonneg t
    have h1b := hF.le_one t
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]
    nlinarith [mul_nonneg h0a h0b, mul_le_mul_of_nonneg_left h1a h0a,
      mul_le_mul_of_nonneg_left h1b h0b]
  have h2 : IntegrableOn (fun t => (empCdf x n t - F t) ^ 2) (Ioi 0) := by
    refine Integrable.mono' (((integrableOn_one_sub_empCdf_Ioi x hn 0).const_mul 2).add
      (hFr.const_mul 2)) hmeas.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    have h0a := ha.nonneg t
    have h1a := ha.le_one t
    have h0b := hF.nonneg t
    have h1b := hF.le_one t
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]
    nlinarith [sq_nonneg (2 - empCdf x n t - F t),
      mul_le_mul_of_nonneg_left (by linarith : 1 - empCdf x n t ≤ 1)
        (by linarith : 0 ≤ 1 - empCdf x n t)]
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact h1.union h2

private theorem measurable_empCdf_comp {α : Type*} [MeasurableSpace α] {g : α → ℕ → ℝ}
    (hg : ∀ i, Measurable fun a => g a i) (n : ℕ) :
    Measurable fun p : α × ℝ => empCdf (g p.1) n p.2 := by
  unfold empCdf
  refine measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)
  exact Measurable.ite (measurableSet_le ((hg i).comp measurable_fst) measurable_snd)
    measurable_const measurable_const

private theorem measurable_poolCdf_uncurry (n : ℕ) :
    Measurable fun p : (ℕ → ℝ) × ℝ => poolCdf p.1 (fun j => p.1 (n + j)) n p.2 := by
  unfold poolCdf
  exact ((measurable_empCdf_comp (g := fun z => z) (fun i => measurable_pi_apply i) n).add
    (measurable_empCdf_comp (g := fun z j => z (n + j))
      (fun i => measurable_pi_apply (n + i)) n)).div_const 2

private theorem measurable_setIntegral_Ioc_param {α : Type*} [MeasurableSpace α]
    {f : α → ℝ → ℝ} (hf : Measurable (Function.uncurry f)) {a b : α → ℝ} (ha : Measurable a)
    (hb : Measurable b) : Measurable fun z => ∫ t in Ioc (a z) (b z), f z t := by
  have hS : MeasurableSet {p : α × ℝ | p.2 ∈ Ioc (a p.1) (b p.1)} :=
    (measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hb.comp measurable_fst))
  have hm := (hf.indicator hS).stronglyMeasurable.integral_prod_right' (ν := volume)
  have e : (fun z => ∫ t in Ioc (a z) (b z), f z t) =
      fun z => ∫ t, {p : α × ℝ | p.2 ∈ Ioc (a p.1) (b p.1)}.indicator
        (Function.uncurry f) (z, t) := by
    funext z
    rw [← integral_indicator measurableSet_Ioc]
    congr 1
  rw [e]
  exact hm.measurable

private theorem measurable_intervalIntegral_param {α : Type*} [MeasurableSpace α]
    {f : α → ℝ → ℝ} (hf : Measurable (Function.uncurry f)) {a b : α → ℝ} (ha : Measurable a)
    (hb : Measurable b) : Measurable fun z => ∫ t in a z..b z, f z t := by
  simp only [intervalIntegral]
  exact (measurable_setIntegral_Ioc_param hf ha hb).sub (measurable_setIntegral_Ioc_param hf hb ha)

/-! ### The two-sample identity -/

/-- **The two-sample identity.** -/
theorem endStat_sub_endStat {F : ℝ → ℝ} (hF : IsCDF F) (hFl : IntegrableOn F (Iic 0))
    (hFr : IntegrableOn (fun t => (1 - F t) ^ 2) (Ioi 0)) {n : ℕ} (hn : 0 < n) (m : ℝ)
    (x x' : ℕ → ℝ) :
    endStat F m n x - endStat F m n x' =
      (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, pairDiff x x' n i := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsq : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  set H := poolCdf x x' n with hH
  set g : ℝ → ℝ := fun t => H t - F t with hg
  have hHm : Monotone H := monotone_poolCdf x x' n
  have hgi : ∀ a b, IntervalIntegrable g volume a b := fun a b =>
    hHm.intervalIntegrable.sub hF.mono.intervalIntegrable
  have hind : ∀ q a b, IntervalIntegrable ((Iio q).indicator g) volume a b := fun q a b =>
    ⟨(hgi a b).1.indicator measurableSet_Iio, (hgi a b).2.indicator measurableSet_Iio⟩
  have hK : ∀ y, intSurvivalFn F y - intSurvivalFn H y = ∫ t in (0 : ℝ)..y, g t := by
    intro y
    have hHi : IntervalIntegrable (fun t => 1 - H t) volume 0 y :=
      (show Antitone fun t => 1 - H t from fun a b hab => sub_le_sub_left (hHm hab) 1)
        |>.intervalIntegrable
    rw [intSurvivalFn, intSurvivalFn,
      ← intervalIntegral.integral_sub (hF.intervalIntegrable_fbar 0 y) hHi]
    congr 1
    funext t
    simp only [hg]
    ring
  -- a window `(-S, S]` containing all `2n` data points
  set S : ℝ := ∑ i ∈ Finset.range n, (|x i| + |x' i|) + 1 with hS
  have hxS : ∀ i < n, -S < x i ∧ x i < S ∧ -S < x' i ∧ x' i < S := by
    intro i hi
    have h := Finset.single_le_sum (f := fun j => |x j| + |x' j|)
      (fun j _ => by positivity) (Finset.mem_range.mpr hi)
    have := abs_nonneg (x i)
    have := abs_nonneg (x' i)
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      linarith [neg_abs_le (x i), le_abs_self (x i), neg_abs_le (x' i), le_abs_self (x' i)]
  have hS0 : 0 < S := by linarith [(hxS 0 hn).1, (hxS 0 hn).2.1]
  have hc : ∀ c, -S ≤ c → c ≤ S → ∫ t in (0 : ℝ)..c, g t =
      (∫ t in (0 : ℝ)..(-S), g t) + ∫ t in (-S)..S, (Iio c).indicator g t := by
    intro c h1 h2
    rw [integral_indicator_Iio_eq hgi, min_eq_left h1, min_eq_right h2,
      intervalIntegral.integral_add_adjacent_intervals (hgi _ _) (hgi _ _)]
  -- the linear part
  have hlin : ∑ i ∈ Finset.range n, (intSurvivalFn F (x i) - m) -
      ∑ i ∈ Finset.range n, (intSurvivalFn F (x' i) - m) - ∑ i ∈ Finset.range n, pairDiff x x' n i =
        (n : ℝ) * ∫ t in (-S)..S, (empCdf x' n t - empCdf x n t) * g t := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    have hterm : ∀ i ∈ Finset.range n,
        intSurvivalFn F (x i) - m - (intSurvivalFn F (x' i) - m) - pairDiff x x' n i =
          ∫ t in (-S)..S, ((Iio (x i)).indicator g t - (Iio (x' i)).indicator g t) := by
      intro i hi
      obtain ⟨h1, h2, h3, h4⟩ := hxS i (Finset.mem_range.mp hi)
      have e : intSurvivalFn F (x i) - m - (intSurvivalFn F (x' i) - m) - pairDiff x x' n i =
          (intSurvivalFn F (x i) - intSurvivalFn H (x i)) -
            (intSurvivalFn F (x' i) - intSurvivalFn H (x' i)) := by
        rw [pairDiff]
        ring
      rw [e, hK, hK, hc _ h1.le h2.le, hc _ h3.le h4.le,
        intervalIntegral.integral_sub (hind _ _ _) (hind _ _ _)]
      ring
    rw [Finset.sum_congr rfl hterm, ← intervalIntegral.integral_finsetSum
      fun i _ => (hind _ _ _).sub (hind _ _ _), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hpt : ∀ i, (Iio (x i)).indicator g t - (Iio (x' i)).indicator g t =
        ((if x' i ≤ t then (1 : ℝ) else 0) - if x i ≤ t then 1 else 0) * g t := by
      intro i
      simp only [Set.indicator_apply, mem_Iio]
      split_ifs <;> first | (exfalso; linarith) | ring
    rw [Finset.sum_congr rfl fun i _ => hpt i, ← Finset.sum_mul, Finset.sum_sub_distrib]
    simp only [empCdf]
    field_simp
  -- the quadratic part
  have hquad : (∫ t, (empCdf x n t - F t) ^ 2) - ∫ t, (empCdf x' n t - F t) ^ 2 =
      -2 * ∫ t in (-S)..S, (empCdf x' n t - empCdf x n t) * g t := by
    rw [← integral_sub (integrable_empCdf_sub_sq hF hFl hFr x hn)
      (integrable_empCdf_sub_sq hF hFl hFr x' hn),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-S) S),
      ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by linarith)]
    · refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
      simp only [hg, hH, poolCdf]
      ring
    · intro t ht
      simp only [mem_Ioc, not_and, not_le] at ht
      by_cases h : t ≤ -S
      · have h0 : ∀ y : ℕ → ℝ, (∀ i < n, t < y i) → empCdf y n t = 0 := fun y hy =>
          empCdf_eq_zero_of_lt hy
        rw [h0 x fun i hi => by linarith [(hxS i hi).1],
          h0 x' fun i hi => by linarith [(hxS i hi).2.2.1]]
        ring
      · have h1 := ht (not_le.mp h)
        rw [empCdf_eq_one_of_le hn fun i hi => by linarith [(hxS i hi).2.1],
          empCdf_eq_one_of_le hn fun i hi => by linarith [(hxS i hi).2.2.2]]
        ring
  have e : endStat F m n x - endStat F m n x' -
      (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, pairDiff x x' n i =
        (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, (intSurvivalFn F (x i) - m) -
          ∑ i ∈ Finset.range n, (intSurvivalFn F (x' i) - m) -
            ∑ i ∈ Finset.range n, pairDiff x x' n i) +
        √(n : ℝ) / 2 * ((∫ t, (empCdf x n t - F t) ^ 2) - ∫ t, (empCdf x' n t - F t) ^ 2) := by
    unfold endStat
    ring
  have hn2 : (√(n : ℝ))⁻¹ * n = √(n : ℝ) := by rw [inv_mul_eq_iff_eq_mul₀ hs, hsq]
  rw [← sub_eq_zero, e, hlin, hquad]
  linear_combination (∫ t in (-S)..S, (empCdf x' n t - empCdf x n t) * g t) * hn2

/-- `K_H` is uniformly close to `K` on `[-M, M]`. -/
theorem abs_intSurvivalFn_poolCdf_sub_le {F : ℝ → ℝ} (hF : IsCDF F) (x x' : ℕ → ℝ) (n : ℕ)
    {M y : ℝ} (hy : |y| ≤ M) :
    |intSurvivalFn (poolCdf x x' n) y - intSurvivalFn F y| ≤
      ∫ t in -M..M, |poolCdf x x' n t - F t| := by
  have hHm := monotone_poolCdf x x' n
  have hHi : IntervalIntegrable (fun t => 1 - poolCdf x x' n t) volume 0 y :=
    (show Antitone fun t => 1 - poolCdf x x' n t from fun a b hab =>
      sub_le_sub_left (hHm hab) 1).intervalIntegrable
  have e : intSurvivalFn (poolCdf x x' n) y - intSurvivalFn F y =
      ∫ t in (0 : ℝ)..y, (F t - poolCdf x x' n t) := by
    rw [intSurvivalFn, intSurvivalFn,
      ← intervalIntegral.integral_sub hHi (hF.intervalIntegrable_fbar 0 y)]
    congr 1
    funext t
    ring
  obtain ⟨h1, h2⟩ := abs_le.mp hy
  have hM : 0 ≤ M := (abs_nonneg y).trans hy
  have hint : IntegrableOn (fun t => |poolCdf x x' n t - F t|) (Ioc (-M) M) :=
    (hHm.intervalIntegrable.sub hF.mono.intervalIntegrable).abs.1
  rw [e, intervalIntegral.integral_of_le (a := -M) (b := M) (by linarith)]
  calc |∫ t in (0 : ℝ)..y, (F t - poolCdf x x' n t)|
      ≤ ∫ t in Set.uIoc 0 y, ‖F t - poolCdf x x' n t‖ :=
        (Real.norm_eq_abs _).symm.trans_le intervalIntegral.norm_integral_le_integral_norm_uIoc
    _ = ∫ t in Set.uIoc 0 y, |poolCdf x x' n t - F t| := by
        simp only [Real.norm_eq_abs, abs_sub_comm]
    _ ≤ ∫ t in Ioc (-M) M, |poolCdf x x' n t - F t| :=
        setIntegral_mono_set hint (ae_of_all _ fun _ => abs_nonneg _)
          (Ioc_subset_Ioc (le_min (by linarith) h1) (max_le hM h2)).eventuallyLE

/-! ### Measurability -/

theorem measurable_endStat {F : ℝ → ℝ} (hF : IsCDF F) (m : ℝ) (n : ℕ) :
    Measurable fun z : ℕ → ℝ => endStat F m n z := by
  have hE := measurable_empCdf_comp (g := fun z : ℕ → ℝ => z) (fun i => measurable_pi_apply i) n
  have hI := ((hE.sub (hF.mono.measurable.comp measurable_snd)).pow_const 2).stronglyMeasurable
    |>.integral_prod_right' (ν := volume)
  unfold endStat
  exact (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    ((continuous_intSurvivalFn hF.mono).measurable.comp (measurable_pi_apply i)).sub_const m)).add
      (measurable_const.mul hI.measurable)

theorem measurable_pairDiff (n i : ℕ) :
    Measurable fun z : ℕ → ℝ => pairDiff z (fun j => z (n + j)) n i := by
  have hf : Measurable (Function.uncurry fun (z : ℕ → ℝ) (t : ℝ) =>
      1 - poolCdf z (fun j => z (n + j)) n t) :=
    measurable_const.sub (measurable_poolCdf_uncurry n)
  unfold pairDiff intSurvivalFn
  exact (measurable_intervalIntegral_param hf (a := fun _ => 0) (b := fun z => z i)
    measurable_const (measurable_pi_apply i)).sub
      (measurable_intervalIntegral_param hf (a := fun _ => 0) (b := fun z => z (n + i))
        measurable_const (measurable_pi_apply (n + i)))

theorem measurable_condVar (n : ℕ) : Measurable fun z : ℕ → ℝ => condVar n z := by
  unfold condVar
  exact measurable_const.mul
    (Finset.measurable_sum _ fun i _ => (measurable_pairDiff n i).pow_const 2)

/-! ### The endpoint of the primitive of `W_n` is the endpoint statistic -/

section Process

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Under (W), for `n ≥ 1` and all data `x`, the endpoint of the primitive of the integrated
quantile process is the endpoint statistic:
`∫_0^1 W_n = n^{-1/2} ∑_{i<n} (K(x_i) - ∫ K dμ) + (√n / 2) ∫ (F_n - F)²`. -/
theorem primL1_iqProcL1_one_eq (hW : CondW μ) (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    primL1 (iqProcL1 μ x n) 1 =
      endStat (cdf μ) (∫ y, intSurvivalFn (cdf μ) y ∂μ) n x := by
  obtain ⟨-, hR, heq⟩ := integral_iqProc hW x hn
  rw [primL1_iqProcL1_apply hW, show ((1 : unitInterval) : ℝ) = 1 from rfl, heq, endStat]
  congr 1
  have hE := integrable_empProc_sq hW x hn
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (remainderProc_nonneg μ x n))
      hR.aestronglyMeasurable, lintegral_remainderProc hW.1 x hn, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun t => sq_nonneg _)
      hE.aestronglyMeasurable]
  have hsq : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (Nat.cast_nonneg _)
  simp only [empProc, mul_pow, Real.sq_sqrt (Nat.cast_nonneg (n : ℕ))]
  rw [integral_const_mul, ← mul_assoc]
  congr 1
  rw [inv_mul_eq_iff_eq_mul₀ (by positivity)]
  linear_combination (-1 : ℝ) * hsq

end Process

end QuantileProcess.IntegratedQuantile
