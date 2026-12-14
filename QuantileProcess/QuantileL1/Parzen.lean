/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.QuantileL1.MainTheorem
import Mathlib.MeasureTheory.Function.Floor

/-!
# Parzen's piecewise-linear quantile estimator (display (4), p. 3)

For order statistics `X_{1,n} ≤ ⋯ ≤ X_{n,n}`, with `X_{0,n} := X_{1,n}`, Parzen's estimator is
`Q̌_n(u) = (k - nu) X_{k-1,n} + (nu - k + 1) X_{k,n}` for `(k-1)/n ≤ u ≤ k/n`.

* `ordStat x n k = Q_n(k/n)` is the `k`-th order statistic. Order statistics are read off the
  empirical quantile, so no sorting is needed: `ordStat_eq_sup'` and `ordStat_one_eq_inf'` give
  `X_{n,n} = max_i x_i` and `X_{1,n} = min_i x_i`.
* `integral_abs_parzen_sub`: `‖Q̌_n - Q_n‖₁ = (X_{n,n} - X_{1,n})/(2n)`, the first identity
  in (4).
* `integral_parzen_sub_quantile`: `∫_0^1 (Q̌_n - Q) = X̄_n - E(X₁) - (X_{n,n} - X_{1,n})/(2n)`,
  the second identity in (4).

The key fact is that `Q_n` is constant, equal to `X_{k,n}`, on each cell `((k-1)/n, k/n]`
(`empQuantile_eq_ordStat`). This holds because `F_n` takes values in `n⁻¹ ℤ`.
-/

namespace QuantileProcess.QuantileL1

open Set Filter Topology MeasureTheory QuantileProcess.Core
open scoped ENNReal

/-- The order statistic `X_{k,n} = Q_n(k/n)` (`1 ≤ k ≤ n`), with `X_{0,n} = X_{1,n}`. -/
noncomputable def ordStat (x : ℕ → ℝ) (n k : ℕ) : ℝ :=
  empQuantile x n (((max k 1 : ℕ) : ℝ) / n)

/-- Parzen's piecewise-linear quantile estimator `Q̌_n`. -/
noncomputable def parzenQuantile (x : ℕ → ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  ((⌈(n : ℝ) * u⌉₊ : ℝ) - n * u) * ordStat x n (⌈(n : ℝ) * u⌉₊ - 1) +
    ((n : ℝ) * u - ⌈(n : ℝ) * u⌉₊ + 1) * ordStat x n ⌈(n : ℝ) * u⌉₊

variable {x : ℕ → ℝ} {n : ℕ}

/-- `F_n(t) = m/n` with `m` the number of observations at most `t`. -/
theorem empCdf_eq_card (x : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    empCdf x n t = (((Finset.range n).filter fun i => x i ≤ t).card : ℝ) / n := by
  rw [empCdf, Finset.sum_boole, div_eq_inv_mul]

/-- `Q_n` is constant on the cell `(j/n, (j+1)/n]`, equal to `X_{j+1,n}`. -/
theorem empQuantile_eq_ordStat (hn : 0 < n) {j : ℕ} (hj : j < n) {u : ℝ}
    (hu : u ∈ Ioc ((j : ℝ) / n) ((j + 1 : ℕ) / n)) :
    empQuantile x n u = ordStat x n (j + 1) := by
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set v : ℝ := ((j + 1 : ℕ) : ℝ) / n with hv
  have hv1 : v ∈ Ioc 0 1 := ⟨by positivity, by
    rw [hv, div_le_one hnr]; exact_mod_cast hj⟩
  have hu1 : u ∈ Ioc 0 1 := ⟨lt_of_le_of_lt (by positivity) hu.1, hu.2.trans hv1.2⟩
  have hiff : ∀ t, u ≤ empCdf x n t ↔ v ≤ empCdf x n t := by
    intro t
    rw [empCdf_eq_card]
    set m := ((Finset.range n).filter fun i => x i ≤ t).card
    constructor
    · intro h
      have h1 : (j : ℝ) / n < (m : ℝ) / n := hu.1.trans_le h
      rw [div_lt_div_iff_of_pos_right hnr, Nat.cast_lt] at h1
      rw [hv]
      exact div_le_div_of_nonneg_right (by exact_mod_cast h1) hnr.le
    · exact fun h => hu.2.trans h
  have hQ : ordStat x n (j + 1) = quantileFn (empCdf x n) v := by
    simp [ordStat, empQuantile, hv]
  rw [hQ, empQuantile]
  refine le_antisymm ?_ ?_
  · exact (quantile_empCdf_le_iff hn hu1).mpr
      ((hiff _).mpr ((quantile_empCdf_le_iff hn hv1).mp le_rfl))
  · exact (quantile_empCdf_le_iff hn hv1).mpr
      ((hiff _).mp ((quantile_empCdf_le_iff hn hu1).mp le_rfl))

theorem natCeil_eq_of_mem_cell (hn : 0 < n) {j : ℕ} {u : ℝ}
    (hu : u ∈ Ioc ((j : ℝ) / n) ((j + 1 : ℕ) / n)) : ⌈(n : ℝ) * u⌉₊ = j + 1 := by
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Nat.ceil_eq_iff (Nat.succ_ne_zero j)]
  have h1 := hu.1
  have h2 := hu.2
  rw [div_lt_iff₀ hnr] at h1
  rw [le_div_iff₀ hnr] at h2
  push_cast at h2 ⊢
  constructor <;> nlinarith

/-- `Q̌_n` on the cell `(j/n, (j+1)/n]`. -/
theorem parzenQuantile_eq_of_mem_cell (hn : 0 < n) {j : ℕ} {u : ℝ}
    (hu : u ∈ Ioc ((j : ℝ) / n) ((j + 1 : ℕ) / n)) :
    parzenQuantile x n u = ((j : ℝ) + 1 - n * u) * ordStat x n j +
      ((n : ℝ) * u - j) * ordStat x n (j + 1) := by
  rw [parzenQuantile, natCeil_eq_of_mem_cell hn hu, Nat.add_sub_cancel]
  push_cast
  ring

theorem ordStat_mono (hn : 0 < n) {j : ℕ} (hj : j < n) :
    ordStat x n j ≤ ordStat x n (j + 1) := by
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine monotoneOn_quantile_empCdf hn ⟨by positivity, ?_⟩ ⟨by positivity, ?_⟩ ?_
  · rw [div_le_one hnr]; exact_mod_cast (max_le hj.le hn)
  · rw [div_le_one hnr]; exact_mod_cast (max_le hj hn)
  · exact div_le_div_of_nonneg_right (by exact_mod_cast max_le_max_right 1 (Nat.le_succ j)) hnr.le

/-- `∫_{j/n}^{(j+1)/n} (j + 1 - nu) du = 1/(2n)`. -/
theorem integral_cell_affine (hn : 0 < n) (j : ℕ) :
    ∫ u in ((j : ℝ) / n)..((j + 1 : ℕ) / n), ((j : ℝ) + 1 - n * u) = 1 / (2 * n) := by
  have hnr : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [intervalIntegral.integral_sub (f := fun _ => (j : ℝ) + 1) (g := fun u => (n : ℝ) * u)
    intervalIntegrable_const
    ((continuous_const.mul continuous_id).intervalIntegrable _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul]
  push_cast
  field_simp
  ring

/-- `Q̌_n - Q_n` on the cell equals `(j + 1 - nu)(X_{j,n} - X_{j+1,n})`. -/
theorem parzen_sub_eq_on_cell (hn : 0 < n) {j : ℕ} (hj : j < n) {u : ℝ}
    (hu : u ∈ Ioc ((j : ℝ) / n) ((j + 1 : ℕ) / n)) :
    parzenQuantile x n u - empQuantile x n u =
      ((j : ℝ) + 1 - n * u) * (ordStat x n j - ordStat x n (j + 1)) := by
  rw [parzenQuantile_eq_of_mem_cell hn hu, empQuantile_eq_ordStat hn hj hu]
  ring

theorem cell_le (_hn : 0 < n) (j : ℕ) : (j : ℝ) / n ≤ ((j + 1 : ℕ) : ℝ) / n :=
  div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) (Nat.cast_nonneg n)

theorem intervalIntegrable_cell (hn : 0 < n) {j : ℕ} (_hj : j < n) (f : ℝ → ℝ) (c : ℝ)
    (hf : ∀ u ∈ Ioc ((j : ℝ) / n) ((j + 1 : ℕ) / n), f u = ((j : ℝ) + 1 - n * u) * c) :
    IntervalIntegrable f volume ((j : ℝ) / n) ((j + 1 : ℕ) / n) := by
  have h : IntervalIntegrable (fun u => ((j : ℝ) + 1 - n * u) * c) volume
      ((j : ℝ) / n) ((j + 1 : ℕ) / n) :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  refine h.congr ?_
  rw [uIoc_of_le (cell_le hn j)]
  exact fun u hu => (hf u hu).symm

theorem integral_cell (hn : 0 < n) {j : ℕ} (f : ℝ → ℝ) (c : ℝ)
    (hf : ∀ u ∈ Ioc ((j : ℝ) / n) ((j + 1 : ℕ) / n), f u = ((j : ℝ) + 1 - n * u) * c) :
    ∫ u in ((j : ℝ) / n)..((j + 1 : ℕ) / n), f u = c / (2 * n) := by
  rw [intervalIntegral.integral_congr_ae (g := fun u => ((j : ℝ) + 1 - n * u) * c)
    (ae_of_all _ fun u hu => by rw [uIoc_of_le (cell_le hn j)] at hu; exact hf u hu),
    intervalIntegral.integral_mul_const, integral_cell_affine hn]
  ring

/-- Splitting `∫_0^1` into the cells. -/
theorem integral_zero_one_eq_sum (hn : 0 < n) (f : ℝ → ℝ)
    (hf : ∀ j < n, IntervalIntegrable f volume ((j : ℝ) / n) ((j + 1 : ℕ) / n)) :
    ∫ u in (0 : ℝ)..1, f u =
      ∑ j ∈ Finset.range n, ∫ u in ((j : ℝ) / n)..((j + 1 : ℕ) / n), f u := by
  have hnr : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have h := intervalIntegral.sum_integral_adjacent_intervals (a := fun j : ℕ => (j : ℝ) / n)
    (μ := volume) (f := f) (n := n) fun j hj => hf j hj
  simp only [Nat.cast_zero, zero_div, div_self hnr] at h
  rw [← h]

/-- **First identity in (4)**: `∫_0^1 |Q̌_n - Q_n| = (X_{n,n} - X_{1,n})/(2n)`. -/
theorem integral_abs_parzen_sub (hn : 0 < n) :
    ∫ u in (0 : ℝ)..1, |parzenQuantile x n u - empQuantile x n u| =
      (ordStat x n n - ordStat x n 1) / (2 * n) := by
  have hpt : ∀ j < n, ∀ u ∈ Ioc ((j : ℝ) / n) ((j + 1 : ℕ) / n),
      |parzenQuantile x n u - empQuantile x n u| =
        ((j : ℝ) + 1 - n * u) * (ordStat x n (j + 1) - ordStat x n j) := by
    intro j hj u hu
    have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h0 : 0 ≤ (j : ℝ) + 1 - n * u := by
      have := hu.2; rw [le_div_iff₀ hnr] at this; push_cast at this; linarith
    rw [parzen_sub_eq_on_cell hn hj hu, abs_mul, abs_of_nonneg h0,
      abs_of_nonpos (sub_nonpos.mpr (ordStat_mono hn hj))]
    ring
  rw [integral_zero_one_eq_sum hn _ fun j hj => intervalIntegrable_cell hn hj _ _ (hpt j hj)]
  rw [Finset.sum_congr rfl fun j hj => integral_cell hn _ _ (hpt j (Finset.mem_range.mp hj)),
    ← Finset.sum_div, Finset.sum_range_sub (fun j => ordStat x n j)]
  congr 1

/-- The signed version: `∫_0^1 (Q̌_n - Q_n) = -(X_{n,n} - X_{1,n})/(2n)`. -/
theorem integral_parzen_sub_empQuantile (hn : 0 < n) :
    ∫ u in (0 : ℝ)..1, (parzenQuantile x n u - empQuantile x n u) =
      -((ordStat x n n - ordStat x n 1) / (2 * n)) := by
  have hpt : ∀ j < n, ∀ u ∈ Ioc ((j : ℝ) / n) ((j + 1 : ℕ) / n),
      parzenQuantile x n u - empQuantile x n u =
        ((j : ℝ) + 1 - n * u) * (ordStat x n j - ordStat x n (j + 1)) :=
    fun j hj u hu => parzen_sub_eq_on_cell hn hj hu
  rw [integral_zero_one_eq_sum hn _ fun j hj => intervalIntegrable_cell hn hj _ _ (hpt j hj)]
  rw [Finset.sum_congr rfl fun j hj => integral_cell hn _ _ (hpt j (Finset.mem_range.mp hj)),
    ← Finset.sum_div]
  have : ∑ j ∈ Finset.range n, (ordStat x n j - ordStat x n (j + 1)) =
      -(ordStat x n n - ordStat x n 0) := by
    rw [← Finset.sum_range_sub (fun j => ordStat x n j), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]
  have h0 : ordStat x n 0 = ordStat x n 1 := by simp [ordStat]
  rw [h0, neg_div]

theorem intervalIntegrable_parzen_sub (hn : 0 < n) :
    IntervalIntegrable (fun u => parzenQuantile x n u - empQuantile x n u) volume 0 1 := by
  have hnr : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have h := IntervalIntegrable.trans_iterate (a := fun j : ℕ => (j : ℝ) / n) (μ := volume)
    (f := fun u => parzenQuantile x n u - empQuantile x n u) (n := n)
    fun j hj => intervalIntegrable_cell hn hj _ _ fun u hu => parzen_sub_eq_on_cell hn hj hu
  simpa [div_self hnr] using h

/-- `X_{n,n} = max_{i<n} x_i`. -/
theorem ordStat_eq_sup' (hn : 0 < n) :
    ordStat x n n = (Finset.range n).sup' (Finset.nonempty_range_iff.mpr hn.ne') x := by
  have hnr : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have h1 : ((max n 1 : ℕ) : ℝ) / n = 1 := by
    rw [max_eq_left (Nat.one_le_iff_ne_zero.mpr hn.ne'), div_self hnr]
  rw [ordStat, h1, empQuantile]
  refine le_antisymm (quantile_empCdf_le_sup' hn ⟨one_pos, le_rfl⟩) ?_
  refine Finset.sup'_le _ _ fun i hi => ?_
  have h := (quantile_empCdf_le_iff (x := x) hn ⟨one_pos, le_rfl⟩).mp le_rfl
  by_contra hlt
  have hlt' : (quantileFn (empCdf x n) 1) < x i := not_le.mp hlt
  have : empCdf x n (quantileFn (empCdf x n) 1) < 1 := by
    rw [empCdf_eq_card, div_lt_one (Nat.cast_pos.mpr hn), Nat.cast_lt]
    refine lt_of_lt_of_le (Finset.card_lt_card ?_) (Finset.card_range n).le
    refine Finset.filter_ssubset.mpr ⟨i, hi, not_le.mpr hlt'⟩
  linarith

/-- `X_{1,n} = min_{i<n} x_i`. -/
theorem ordStat_one_eq_inf' (hn : 0 < n) :
    ordStat x n 1 = (Finset.range n).inf' (Finset.nonempty_range_iff.mpr hn.ne') x := by
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hu : (1 : ℝ) / n ∈ Ioc 0 1 := ⟨by positivity, by
    rw [div_le_one hnr]; exact_mod_cast hn⟩
  have h1 : ((max 1 1 : ℕ) : ℝ) / n = 1 / n := by simp
  rw [ordStat, h1, empQuantile]
  refine le_antisymm ?_ (inf'_le_quantile_empCdf hn hu)
  obtain ⟨i, hi, hmin⟩ := Finset.exists_mem_eq_inf' (Finset.nonempty_range_iff.mpr hn.ne') x
  rw [hmin]
  refine (quantile_empCdf_le_iff hn hu).mpr ?_
  rw [empCdf_eq_card, div_le_div_iff_of_pos_right hnr, Nat.one_le_cast, Nat.one_le_iff_ne_zero,
    ne_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff, not_forall]
  exact ⟨i, by simpa using hi⟩

/-- **Second identity in (4)**: `∫_0^1 (Q̌_n - Q) = X̄_n - E(X₁) - (X_{n,n} - X_{1,n})/(2n)`, for
`μ` with a finite mean. -/
theorem integral_parzen_sub_quantile {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (hn : 0 < n) :
    ∫ u in (0 : ℝ)..1, (parzenQuantile x n u - quantile μ u) =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, x i - ∫ y, y ∂μ -
        (ordStat x n n - ordStat x n 1) / (2 * n) := by
  have hQn : IntervalIntegrable (empQuantile x n) volume 0 1 :=
    intervalIntegrable_quantile_empCdf zero_le_one le_rfl
  have hQ : IntervalIntegrable (quantile μ) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
      integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (isIntegrableCDF_cdf hint).2
  have hD := intervalIntegrable_parzen_sub (x := x) hn
  have e : (fun u => parzenQuantile x n u - quantile μ u) =
      fun u => (parzenQuantile x n u - empQuantile x n u) + (empQuantile x n u - quantile μ u) := by
    funext u; ring
  rw [e, intervalIntegral.integral_add hD (hQn.sub hQ), intervalIntegral.integral_sub hQn hQ,
    integral_parzen_sub_empQuantile hn]
  have h1 : ∫ u in (0 : ℝ)..1, empQuantile x n u = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, x i :=
    intQuantileFn_empCdf_one hn
  have h2 : ∫ u in (0 : ℝ)..1, quantile μ u = ∫ y, y ∂μ := genLorenz_one hint
  rw [h1, h2]
  ring

end QuantileProcess.QuantileL1
