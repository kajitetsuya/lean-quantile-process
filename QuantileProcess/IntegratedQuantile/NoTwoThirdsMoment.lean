/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.NoTwoThirdsLaw
import QuantileProcess.IntegratedQuantile.TailsL1Marginal

/-!
# A law with an infinite `2/3` moment and convergence in `L¹(0, 1)`

For `q ∈ (1, 3/2)` and an i.i.d. sample from `lawQ q`: `X > 0`, `E[X^{2/3}] = ∞`, `E X = ∞`,
conditions (L) and (R2) hold, and `J_u𝓠_n` converges in distribution in `L¹(0, 1)` to a
centered Gaussian measure `ν` (`no_two_thirds`).

**The limit.** Formally the limit is `𝕃(u) = -∑_k Δ_k 𝔹(c_k) 1{c_k < u}`, with `𝔹` a Brownian
bridge, `c_k = 1 - 2^{-k}` and `Δ_k = x_{k+1} - x_k`. No Brownian bridge is used here. Instead,
for every bounded measurable `φ`, the law of `∫ φ 𝕃` is identified: under `ν` it is
`N(0, σ²(φ))` with `σ²(φ) = Var ∑_k Δ_k a_k(φ) (1{X_1 ≤ x_k} - c_k)`, `a_k(φ) = ∫_{c_k}^1 φ`.
This is the variance of `∫ φ 𝕃 = -∑_k Δ_k a_k(φ) 𝔹(c_k)`, because
`Cov(1{X_1 ≤ x_j}, 1{X_1 ≤ x_k}) = c_{j ∧ k} - c_j c_k = Cov(𝔹(c_j), 𝔹(c_k))` and both series
converge in `L²` (the `k`-th term has `L²` norm at most `‖φ‖_∞ Δ_k 2^{-3k/2} ≲ k^{-q}`). The
series converges almost surely (`bridgeTerm`) and equals `-∫_0^1 φ ψ_{X_1}` almost surely, which
is square integrable, so its variance is not a default value. One-dimensional marginals
determine `ν` once every continuous linear functional on `L¹(0, 1)` is known to be integration
against some `φ ∈ L^∞`; that representation is not formalized.

Proof of the identification: `map_intAgainst_eq_gaussianReal` gives `N(0, Var ∫ φ ψ_{X_1})`,
and for `x` in the support, `ψ_x(u) = -∑_k Δ_k 1{c_k < u} (1{x ≤ x_k} - c_k)`, so
`∫_0^1 φ ψ_x = -∑_k Δ_k a_k(φ) (1{x ≤ x_k} - c_k)`.

Steps:
* `exists_quantile_eq_xq`: the quantile at `u ∈ (0, 1)` is a support point `x_m`, and
  `c_k < u ↔ k < m` by the Galois connection;
* `min_xq_eq`, `integral_min_xq`, `psiL_xq`: on the support, `ψ_x(u)` is the finite sum above;
* `summable_and_integral_psiL_xq`: the termwise integration is dominated by
  `Δ_k |1{x ≤ x_k} - c_k| C 2^{-k}`, which is eventually at most `C s (s/4)^k` with
  `s = 2^{3/2} < 4`.
-/

namespace QuantileProcess.IntegratedQuantile

namespace NoTwoThirds

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core

/-- The term `Δ_K a_K(φ) (1{x ≤ x_K} - c_K)`, `K = k + 1`, of the bridge series. -/
noncomputable def bridgeTerm (q : ℝ) (φ : ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (xq q (k + 2) - xq q (k + 1)) * (∫ u in Ioo (1 - (1 / 2 : ℝ) ^ (k + 1)) 1, φ u) *
    ((if x ≤ xq q (k + 1) then 1 else 0) - (1 - (1 / 2 : ℝ) ^ (k + 1)))

/-! ### Elementary facts about the support points -/

theorem sum_range_half_pow (m : ℕ) :
    ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ (k + 1) = 1 - (1 / 2) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring


theorem noTwoThirds_le_pow {q : ℝ} (hq : 0 ≤ q) {n : ℕ} (hn : 1 ≤ n) :
    xq q n ≤ ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ n := by
  unfold xq
  rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  have h1 : (n : ℝ) ^ (-q) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by linarith)
  have h0 : 0 ≤ ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ n := by positivity
  calc _ ≤ ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ n * 1 := mul_le_mul_of_nonneg_left h1 h0
    _ = _ := mul_one _

theorem two_rpow_three_halves_lt_four : (2 : ℝ) ^ ((3 : ℝ) / 2) < 4 := by
  have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (3 : ℝ) / 2 < 2)
  rwa [Real.rpow_two, show (2 : ℝ) ^ 2 = 4 by norm_num] at this

/-- `x_{k+2} 4^{-(k+1)} ≤ s (s/4)^{k+1}` with `s = 2^{3/2} < 4`. -/
theorem noTwoThirds_mul_half_pow_sq_le {q : ℝ} (hq : 0 ≤ q) (k : ℕ) :
    xq q (k + 2) * ((1 / 2 : ℝ) ^ (k + 1) * (1 / 2) ^ (k + 1)) ≤
      (2 : ℝ) ^ ((3 : ℝ) / 2) * ((2 : ℝ) ^ ((3 : ℝ) / 2) / 4) ^ (k + 1) := by
  have h := noTwoThirds_le_pow hq (n := k + 2) (by omega)
  calc _ ≤ ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ (k + 2) * ((1 / 2 : ℝ) ^ (k + 1) * (1 / 2) ^ (k + 1)) :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by
        generalize (2 : ℝ) ^ ((3 : ℝ) / 2) = s
        rw [← mul_pow, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num, one_div_pow, div_pow]
        ring

theorem cdf_lawQ_le_of_lt {q : ℝ} (hq : q < 3 / 2) {m : ℕ} {t : ℝ} (ht : t < xq q (m + 1)) :
    cdf (lawQ q) t ≤ 1 - (1 / 2) ^ m := by
  rw [cdf_lawQ q, tsum_eq_sum (s := Finset.range m) ?_, ← sum_range_half_pow]
  · refine Finset.sum_le_sum fun k _ => ?_
    split_ifs
    exacts [le_rfl, by positivity]
  · intro k hk
    rw [Finset.mem_range, not_lt] at hk
    have := (strictMono_xq hq).monotone hk
    simp only [ite_eq_right_iff]
    intro h
    exact absurd (h.trans_lt ht) (not_lt.mpr this)

/-- The quantile of the law at `u ∈ (0, 1)` is a support point. -/
theorem exists_quantile_eq_xq {q : ℝ} {G : ℝ → ℝ} (hG : IsCDF G)
    (hGy : ∀ k : ℕ, G (xq q (k + 1)) = 1 - (1 / 2) ^ (k + 1))
    (hGlt : ∀ (m : ℕ) (t : ℝ), t < xq q (m + 1) → G t ≤ 1 - (1 / 2) ^ m) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) : ∃ m : ℕ, quantileFn G u = xq q (m + 1) := by
  have hex : ∃ m : ℕ, u ≤ 1 - (1 / 2 : ℝ) ^ (m + 1) := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hu.2) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨n, ?_⟩
    have : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
    linarith
  classical
  refine ⟨Nat.find hex, le_antisymm ((hG.quantile_le_iff hu).mpr
    ((Nat.find_spec hex).trans (hGy _).ge)) ?_⟩
  by_contra hlt
  push Not at hlt
  have h1 := hGlt _ _ hlt
  have h2 := hG.le_apply_quantile hu
  have h3 : 1 - (1 / 2 : ℝ) ^ Nat.find hex < u := by
    have hmin : ∀ m' : ℕ, m' < Nat.find hex → ¬ u ≤ 1 - (1 / 2 : ℝ) ^ (m' + 1) :=
      fun m' hm' => Nat.find_min hex hm'
    cases hm : Nat.find hex with
    | zero => simpa using hu.1
    | succ m' =>
      have := hmin m' (by omega)
      push Not at this
      exact this
  linarith

theorem min_xq_eq {q : ℝ} (hq : q < 3 / 2) (j m : ℕ) :
    min (xq q (j + 1)) (xq q (m + 1)) = xq q 1 + ∑ k ∈ Finset.range m,
      (xq q (k + 2) - xq q (k + 1)) * (if xq q (k + 1) < xq q (j + 1) then 1 else 0) := by
  have hy := strictMono_xq hq
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, zero_add]
    exact min_eq_right (hy.monotone (Nat.zero_le j))
  | succ m ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    have e : m + 1 + 1 = m + 2 := rfl
    by_cases h : xq q (m + 1) < xq q (j + 1)
    · have hmj : m < j := hy.lt_iff_lt.mp h
      have h' : xq q (m + 1 + 1) ≤ xq q (j + 1) := hy.monotone (show m + 1 ≤ j by omega)
      rw [e] at h'
      simp only [h, ↓reduceIte, mul_one]
      rw [min_eq_right h', min_eq_right h.le]; ring
    · push Not at h
      have h' : xq q (m + 1) ≤ xq q (m + 1 + 1) := hy.monotone (Nat.le_succ m)
      rw [e] at h'
      simp only [not_lt.mpr h, ↓reduceIte, mul_zero, add_zero]
      rw [min_eq_left h, min_eq_left (h.trans h')]

/-- Almost every point of `lawQ q` is a support point. -/
theorem ae_eq_xq (q : ℝ) : ∀ᵐ x ∂(lawQ q), ∃ j : ℕ, x = xq q (j + 1) := by
  have hmeas : MeasurableSet (Set.range fun j : ℕ => xq q (j + 1))ᶜ :=
    (Set.countable_range _).measurableSet.compl
  have h : ∀ᵐ x ∂(lawQ q), x ∈ Set.range (fun j : ℕ => xq q (j + 1)) := by
    rw [ae_iff]
    change lawQ q (Set.range fun j : ℕ => xq q (j + 1))ᶜ = 0
    rw [lawQ, Measure.sum_apply _ hmeas]
    simp [Measure.dirac_apply' _ hmeas]
  exact h.mono fun x ⟨j, hj⟩ => ⟨j, hj.symm⟩

theorem integral_ite_lt {μ : Measure ℝ} [IsProbabilityMeasure μ] (a : ℝ) :
    ∫ x, (if a < x then (1 : ℝ) else 0) ∂μ = 1 - cdf μ a := by
  have hs : MeasurableSet {x : ℝ | x ≤ a} := measurableSet_Iic
  have : (fun x : ℝ => if a < x then (1 : ℝ) else 0) = {x : ℝ | x ≤ a}ᶜ.indicator 1 := by
    ext x; simp [Set.indicator_apply, not_le]
  rw [this, integral_indicator_one hs.compl, probReal_compl_eq_one_sub hs, cdf_eq_real]
  rfl

theorem integral_min_xq {q : ℝ} (hq : q < 3 / 2) (m : ℕ) :
    ∫ x, min x (xq q (m + 1)) ∂(lawQ q) =
      xq q 1 + ∑ k ∈ Finset.range m, (xq q (k + 2) - xq q (k + 1)) * (1 / 2) ^ (k + 1) := by
  have hint : ∀ k : ℕ, Integrable (fun x : ℝ => if xq q (k + 1) < x then (1 : ℝ) else 0)
      (lawQ q) :=
    fun k => Integrable.of_bound
      (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
        measurable_const).aestronglyMeasurable 1
      (ae_of_all _ fun x => by split_ifs <;> simp)
  calc ∫ x, min x (xq q (m + 1)) ∂(lawQ q)
      = ∫ x, (xq q 1 + ∑ k ∈ Finset.range m, (xq q (k + 2) - xq q (k + 1)) *
          (if xq q (k + 1) < x then 1 else 0)) ∂(lawQ q) := by
        refine integral_congr_ae ?_
        filter_upwards [ae_eq_xq q] with x ⟨j, hj⟩
        rw [hj, min_xq_eq hq]
    _ = _ := by
        rw [integral_add (integrable_const _)
            (integrable_finsetSum _ fun k _ => (hint k).const_mul _),
          integral_const, integral_finsetSum _ fun k _ => (hint k).const_mul _]
        simp only [integral_const_mul, integral_ite_lt, cdf_lawQ_xq hq, probReal_univ,
          smul_eq_mul, one_mul]
        congr 1
        exact Finset.sum_congr rfl fun k _ => by ring

/-- On the support, `ψ_x(u)` is a finite sum. -/
theorem psiL_xq {q : ℝ} (hq : q < 3 / 2) (j : ℕ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) {m : ℕ}
    (hQ : quantileFn (cdf (lawQ q)) u = xq q (m + 1)) :
    psiL (lawQ q) (xq q (j + 1)) u = ∑ k ∈ Finset.range m, -((xq q (k + 2) - xq q (k + 1)) *
      ((if xq q (j + 1) ≤ xq q (k + 1) then 1 else 0) - (1 - (1 / 2 : ℝ) ^ (k + 1)))) := by
  rw [psiL_of_mem hu, hQ, min_xq_eq hq, integral_min_xq hq, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : xq q (k + 1) < xq q (j + 1)
  · simp only [h, not_le.mpr h, ↓reduceIte]; ring
  · simp only [h, not_lt.mp h, ↓reduceIte]; ring

/-! ### Integrals against `φ` -/

theorem setIntegral_Ioo_zero_one_indicator {f : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    ∫ u in Ioo 0 1, (Ioi c).indicator f u = ∫ u in Ioo c 1, f u := by
  rw [setIntegral_indicator measurableSet_Ioi]
  congr 2
  ext u
  simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
  constructor
  · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨hc.trans_lt h1, h2⟩, h1⟩

theorem setIntegral_norm_indicator_le {φ : ℝ → ℝ} {C : ℝ} (hφ : ∀ u, |φ u| ≤ C) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : c ≤ 1) :
    ∫ u in Ioo 0 1, ‖(Ioi c).indicator φ u‖ ≤ C * (1 - c) := by
  simp_rw [norm_indicator_eq_indicator_norm]
  rw [setIntegral_Ioo_zero_one_indicator hc0]
  have := abs_integral_Ioo_le (φ := fun u => ‖φ u‖) (C := C)
    (fun u => by rw [abs_norm, Real.norm_eq_abs]; exact hφ u) hc
  exact (le_abs_self _).trans this

/-- The identification of `∫_0^1 φ ψ_x` at a support point `x`, and the summability of the
bridge series there. -/
theorem summable_and_integral_psiL_xq {q : ℝ} (hq1 : 1 < q)
    (hq2 : q < 3 / 2) (φ : ℝ → ℝ) (hφm : Measurable φ) (C : ℝ)
    (hφ : ∀ u, |φ u| ≤ C) (j : ℕ) :
    Summable (fun k => bridgeTerm q φ k (xq q (j + 1))) ∧
      ∫ u in Ioo 0 1, φ u * psiL (lawQ q) (xq q (j + 1)) u =
        -∑' k, bridgeTerm q φ k (xq q (j + 1)) := by
  have hy := strictMono_xq hq2
  have hq0 : 0 ≤ q := by linarith
  have hC : 0 ≤ C := (abs_nonneg _).trans (hφ 0)
  have hG := isCDF_cdf (lawQ q)
  have hGy : ∀ k : ℕ, cdf (lawQ q) (xq q (k + 1)) = 1 - (1 / 2) ^ (k + 1) := fun k =>
    cdf_lawQ_xq hq2 k
  have hΔ : ∀ k : ℕ, 0 ≤ xq q (k + 2) - xq q (k + 1) := fun k =>
    sub_nonneg.mpr (hy.monotone (Nat.le_succ k))
  have hΔle : ∀ k : ℕ, xq q (k + 2) - xq q (k + 1) ≤ xq q (k + 2) := fun k =>
    sub_le_self _ (noTwoThirds_nonneg q _)
  have hp : ∀ k : ℕ, 0 ≤ (1 / 2 : ℝ) ^ (k + 1) := fun k => by positivity
  have hp1 : ∀ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := fun k =>
    pow_le_one₀ (by norm_num) (by norm_num)
  -- the coefficient `e_k = 1{x ≤ x_k} - c_k`
  set e : ℕ → ℝ := fun k =>
    (if xq q (j + 1) ≤ xq q (k + 1) then 1 else 0) - (1 - (1 / 2 : ℝ) ^ (k + 1)) with he_def
  have he : ∀ k, j ≤ k → e k = (1 / 2 : ℝ) ^ (k + 1) := fun k hk => by
    simp only [he_def, hy.monotone hk, ↓reduceIte]; ring
  -- the dominating sequence
  set B : ℕ → ℝ := fun k =>
    (xq q (k + 2) - xq q (k + 1)) * |e k| * (C * (1 / 2 : ℝ) ^ (k + 1)) with hB_def
  have hB0 : ∀ k, 0 ≤ B k := fun k =>
    mul_nonneg (mul_nonneg (hΔ k) (abs_nonneg _)) (mul_nonneg hC (hp k))
  have hBsum : Summable B := by
    set s := (2 : ℝ) ^ ((3 : ℝ) / 2) with hs_def
    have hs0 : 0 ≤ s / 4 := by positivity
    have hs1 : s / 4 < 1 := by
      rw [div_lt_one (by norm_num)]; exact two_rpow_three_halves_lt_four
    refine Summable.of_norm_bounded_eventually
      ((summable_geometric_of_lt_one hs0 hs1).mul_left (C * s * (s / 4))) ?_
    have hev : ∀ᶠ k in cofinite, j ≤ k := by
      rw [Nat.cofinite_eq_atTop]; exact eventually_ge_atTop j
    filter_upwards [hev] with k hk
    rw [Real.norm_eq_abs, abs_of_nonneg (hB0 k)]
    simp only [hB_def]
    rw [he k hk, abs_of_nonneg (hp k)]
    have h1 := noTwoThirds_mul_half_pow_sq_le hq0 k
    have h2 : (xq q (k + 2) - xq q (k + 1)) * ((1 / 2 : ℝ) ^ (k + 1) * (1 / 2) ^ (k + 1)) ≤
        xq q (k + 2) * ((1 / 2 : ℝ) ^ (k + 1) * (1 / 2) ^ (k + 1)) :=
      mul_le_mul_of_nonneg_right (hΔle k) (by positivity)
    calc (xq q (k + 2) - xq q (k + 1)) * (1 / 2) ^ (k + 1) * (C * (1 / 2) ^ (k + 1))
        = C * ((xq q (k + 2) - xq q (k + 1)) * ((1 / 2 : ℝ) ^ (k + 1) * (1 / 2) ^ (k + 1))) := by
          ring
      _ ≤ C * (s * (s / 4) ^ (k + 1)) := mul_le_mul_of_nonneg_left (h2.trans h1) hC
      _ = C * s * (s / 4) * (s / 4) ^ k := by ring
  -- summability of the bridge series
  have hbt : ∀ k, ‖bridgeTerm q φ k (xq q (j + 1))‖ ≤ B k := fun k => by
    have ha := abs_integral_Ioo_le hφ (v := 1 - (1 / 2 : ℝ) ^ (k + 1)) (by linarith [hp k])
    rw [sub_sub_cancel] at ha
    have hbe : bridgeTerm q φ k (xq q (j + 1)) = (xq q (k + 2) - xq q (k + 1)) *
        (∫ u in Ioo (1 - (1 / 2 : ℝ) ^ (k + 1)) 1, φ u) * e k := rfl
    rw [hbe, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hΔ k)]
    calc (xq q (k + 2) - xq q (k + 1)) * |∫ u in Ioo (1 - (1 / 2 : ℝ) ^ (k + 1)) 1, φ u| *
          |e k|
        = (xq q (k + 2) - xq q (k + 1)) * |e k| *
          |∫ u in Ioo (1 - (1 / 2 : ℝ) ^ (k + 1)) 1, φ u| := by ring
      _ ≤ B k := mul_le_mul_of_nonneg_left ha (mul_nonneg (hΔ k) (abs_nonneg _))
  refine ⟨Summable.of_norm_bounded hBsum hbt, ?_⟩
  -- the series of functions
  set F : ℕ → ℝ → ℝ := fun k u => -((xq q (k + 2) - xq q (k + 1)) * e k) *
    (Ioi (1 - (1 / 2 : ℝ) ^ (k + 1))).indicator φ u with hF_def
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hnorm : ∀ k u, ‖F k u‖ = (xq q (k + 2) - xq q (k + 1)) * |e k| *
      ‖(Ioi (1 - (1 / 2 : ℝ) ^ (k + 1))).indicator φ u‖ := fun k u => by
    simp only [hF_def]
    rw [norm_mul, norm_neg, Real.norm_eq_abs ((xq q (k + 2) - xq q (k + 1)) * e k), abs_mul,
      abs_of_nonneg (hΔ k)]
  have hFint : ∀ k, Integrable (F k) (volume.restrict (Ioo (0 : ℝ) 1)) := fun k => by
    refine Integrable.of_bound
      ((hφm.indicator measurableSet_Ioi).const_mul _).aestronglyMeasurable
      ((xq q (k + 2) - xq q (k + 1)) * |e k| * C) (ae_of_all _ fun u => ?_)
    rw [hnorm]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hΔ k) (abs_nonneg _))
    rw [norm_indicator_eq_indicator_norm]
    by_cases hu : u ∈ Ioi (1 - (1 / 2 : ℝ) ^ (k + 1))
    · rw [Set.indicator_of_mem hu, Real.norm_eq_abs]; exact hφ u
    · rw [Set.indicator_of_notMem hu]; exact hC
  have hFnorm : ∀ k, ∫ u in Ioo 0 1, ‖F k u‖ ≤ B k := fun k => by
    simp_rw [hnorm k]
    rw [integral_const_mul]
    have h := setIntegral_norm_indicator_le hφ (c := 1 - (1 / 2 : ℝ) ^ (k + 1))
      (by linarith [hp1 k]) (by linarith [hp k])
    rw [sub_sub_cancel] at h
    exact mul_le_mul_of_nonneg_left h (mul_nonneg (hΔ k) (abs_nonneg _))
  have hFsum : Summable fun k => ∫ u in Ioo 0 1, ‖F k u‖ :=
    Summable.of_nonneg_of_le (fun k => integral_nonneg fun u => norm_nonneg _) hFnorm hBsum
  -- pointwise identity on `(0, 1)`
  have hpt : EqOn (fun u => φ u * psiL (lawQ q) (xq q (j + 1)) u) (fun u => ∑' k, F k u)
      (Ioo 0 1) := fun u hu => by
    obtain ⟨m, hQ⟩ := exists_quantile_eq_xq hG hGy
      (fun m t ht => cdf_lawQ_le_of_lt hq2 ht) hu
    have hiff : ∀ k : ℕ, 1 - (1 / 2 : ℝ) ^ (k + 1) < u ↔ k < m := fun k => by
      rw [← not_le, ← hGy, ← hG.quantile_le_iff hu, hQ, not_le]
      exact hy.lt_iff_lt
    simp only
    rw [psiL_xq hq2 j hu hQ, tsum_eq_sum (s := Finset.range m) ?_, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : u ∈ Ioi (1 - (1 / 2 : ℝ) ^ (k + 1)) := (hiff k).mpr (Finset.mem_range.mp hk)
      simp only [hF_def, he_def, Set.indicator_of_mem hk']
      ring
    · intro k hk
      have hk' : u ∉ Ioi (1 - (1 / 2 : ℝ) ^ (k + 1)) := fun h =>
        hk (Finset.mem_range.mpr ((hiff k).mp h))
      simp only [hF_def, Set.indicator_of_notMem hk', mul_zero]
  calc ∫ u in Ioo 0 1, φ u * psiL (lawQ q) (xq q (j + 1)) u
      = ∫ u in Ioo 0 1, ∑' k, F k u := setIntegral_congr_fun measurableSet_Ioo hpt
    _ = ∑' k, ∫ u in Ioo 0 1, F k u :=
        (integral_tsum_of_summable_integral_norm hFint hFsum).symm
    _ = ∑' k, -bridgeTerm q φ k (xq q (j + 1)) := tsum_congr fun k => by
        simp only [hF_def]
        rw [integral_const_mul, setIntegral_Ioo_zero_one_indicator (by linarith [hp1 k])]
        simp only [bridgeTerm, he_def]
        ring
    _ = -∑' k, bridgeTerm q φ k (xq q (j + 1)) := tsum_neg

/-! ### The example -/

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ}

/-- **A law with an infinite `2/3` moment whose integrated quantile process converges in
`L¹(0, 1)`.** For `q ∈ (1, 3/2)` and an i.i.d. sample from `lawQ q`: `X > 0`, `E[X^{2/3}] = ∞`,
`E X = ∞`, (L) and (R2) hold (hence (W)), and `J_u𝓠_n` converges in distribution in `L¹(0, 1)`
to a centered Gaussian `ν`. For every bounded Borel `φ`, the bridge series
`∑_k Δ_k a_k(φ) (1{X₁ ≤ x_k} - c_k)` converges almost surely, and the law of `f ↦ ∫ φ f` under
`ν` is `N(0, σ²(φ))` with `σ²(φ)` the variance of its sum. -/
theorem no_two_thirds {q : ℝ} (hq1 : 1 < q) (hq2 : q < 3 / 2) (hX : IIDSample (lawQ q) P X) :
    (∀ᵐ ω ∂P, 0 < X 0 ω) ∧ ¬ Integrable (fun ω => X 0 ω ^ ((2 : ℝ) / 3)) P ∧
      ¬ Integrable (X 0) P ∧ LeftSecondMoment (lawQ q) ∧ CondC2 (lawQ q) ∧ CondW (lawQ q) ∧
      ∃ ν : Measure (Lp ℝ 1 unifP), ∃ _ : IsGaussian ν,
        (∀ L : StrongDual ℝ (Lp ℝ 1 unifP), ∫ f, L f ∂ν = 0) ∧
        TendstoInDistribution (fun n ω => iqProcL1 (lawQ q) (fun i => X i ω) n) atTop id
          (fun _ => P) ν ∧
        ∀ φ : ℝ → ℝ, Measurable φ → ∀ C : ℝ, (∀ u, |φ u| ≤ C) →
          (∀ᵐ ω ∂P, Summable fun k => bridgeTerm q φ k (X 0 ω)) ∧
          ν.map (intAgainst φ) =
            gaussianReal 0 (Var[fun ω => ∑' k, bridgeTerm q φ k (X 0 ω); P]).toNNReal := by
  have hm := hX.measurable 0
  have hlaw : P.map (X 0) = lawQ q := hX.map_eq
  have hpos : ∀ᵐ ω ∂P, 0 < X 0 ω := by
    have h : ∀ᵐ x ∂(P.map (X 0)), 0 < x := by rw [hlaw]; exact ae_pos_lawQ q
    exact ae_of_ae_map hm.aemeasurable h
  have h23 : ¬ Integrable (fun ω => X 0 ω ^ ((2 : ℝ) / 3)) P := by
    intro h
    apply not_integrable_rpow_lawQ hq2
    rw [← hlaw]
    exact (integrable_map_measure (measurable_id.pow_const _).aestronglyMeasurable
      hm.aemeasurable).mpr h
  have h1 : ¬ Integrable (X 0) P := fun h => by
    apply not_integrable_lawQ q
    rw [← hlaw]
    exact (integrable_map_measure aestronglyMeasurable_id hm.aemeasurable).mpr h
  have h2 : LeftSecondMoment (lawQ q) := leftSecondMoment_lawQ q
  have hC2 : CondC2 (lawQ q) := condC2_lawQ hq1 hq2
  obtain ⟨hW, ν, hG, hc, hconv⟩ := primitive_l1 hX h2 hC2
  refine ⟨hpos, h23, h1, h2, hC2, hW, ν, hG, hc, hconv, fun φ hφm C hφ => ?_⟩
  have hsupp : ∀ᵐ ω ∂P, ∃ j : ℕ, X 0 ω = xq q (j + 1) := by
    have h : ∀ᵐ x ∂(P.map (X 0)), ∃ j : ℕ, x = xq q (j + 1) := by rw [hlaw]; exact ae_eq_xq q
    exact ae_of_ae_map hm.aemeasurable h
  have key : ∀ᵐ ω ∂P, Summable (fun k => bridgeTerm q φ k (X 0 ω)) ∧
      ∫ u in Ioo 0 1, φ u * psiL (lawQ q) (X 0 ω) u = -∑' k, bridgeTerm q φ k (X 0 ω) := by
    filter_upwards [hsupp] with ω ⟨j, hj⟩
    rw [hj]
    exact summable_and_integral_psiL_xq hq1 hq2 φ hφm C hφ j
  refine ⟨key.mono fun _ h => h.1, ?_⟩
  rw [map_intAgainst_eq_gaussianReal hX h2 hC2 hconv hφm hφ,
    variance_congr (key.mono fun _ h => h.2)]
  congr 2
  exact variance_fun_neg

end NoTwoThirds

end QuantileProcess.IntegratedQuantile
