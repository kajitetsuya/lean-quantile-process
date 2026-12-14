/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Probability.Moments.Variance

/-!
# The Paley–Zygmund inequality and Rademacher sums

* `paley_zygmund`: for `Z ≥ 0` with `E Z² < ∞` and `θ ∈ [0, 1]`,
  `(1 - θ)² (E Z)² ≤ P(Z > θ E Z) E Z²`.
* `sign_sum_card`: for reals `a_0, …, a_{n-1}` with `∑ a_i² > 0`, at least a twelfth of the
  `2ⁿ` sign patterns satisfy `(∑ ε_i a_i)² > (∑ a_i²)/2`. A sign pattern is a set
  `s ⊆ {0, …, n-1}`, with `ε_i = -1` for `i ∈ s` and `ε_i = 1` otherwise. This is the
  Paley–Zygmund inequality for `(∑ ε_i a_i)²` under the uniform law of the signs, with
  `E (∑ ε_i a_i)² = ∑ a_i²` and `E (∑ ε_i a_i)⁴ ≤ 3 (∑ a_i²)²`.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter MeasureTheory ProbabilityTheory

/-- **Paley–Zygmund inequality.** -/
theorem paley_zygmund {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {Z : α → ℝ} (hZ : MemLp Z 2 μ) (hZ0 : 0 ≤ᵐ[μ] Z) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - θ) ^ 2 * (∫ x, Z x ∂μ) ^ 2 ≤
      μ.real {x | θ * ∫ y, Z y ∂μ < Z x} * ∫ x, Z x ^ 2 ∂μ := by
  set m := ∫ x, Z x ∂μ
  set A := {x | θ * m < Z x}
  have hZi : Integrable Z μ := hZ.integrable one_le_two
  have hZ2i : Integrable (fun x => Z x ^ 2) μ := hZ.integrable_sq
  have hm0 : 0 ≤ m := integral_nonneg_of_ae hZ0
  have hA : NullMeasurableSet A μ :=
    aestronglyMeasurable_const.nullMeasurableSet_lt hZ.aestronglyMeasurable
  have hsplit := integral_add_compl₀ hA hZi
  have hcompl : ∫ x in Aᶜ, Z x ∂μ ≤ θ * m := by
    calc ∫ x in Aᶜ, Z x ∂μ ≤ ∫ _ in Aᶜ, θ * m ∂μ := by
          refine integral_mono_ae hZi.integrableOn (integrable_const _) ?_
          filter_upwards [ae_restrict_mem₀ hA.compl] with x hx
          exact not_lt.1 hx
      _ = μ.real Aᶜ * (θ * m) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ θ * m := mul_le_of_le_one_left (by positivity) measureReal_le_one
  have hdisc : (∫ x in A, Z x ∂μ) ^ 2 ≤ μ.real A * ∫ x in A, Z x ^ 2 ∂μ := by
    have h := discrim_le_zero (a := ∫ x in A, Z x ^ 2 ∂μ) (b := -2 * ∫ x in A, Z x ∂μ)
      (c := μ.real A) fun t => by
        have hexp : ∀ x, (t * Z x - 1) ^ 2 = t ^ 2 * Z x ^ 2 - 2 * t * Z x + 1 := fun x => by ring
        have h0 : 0 ≤ ∫ x in A, (t * Z x - 1) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
        have i1 : Integrable (fun x => t ^ 2 * Z x ^ 2) (μ.restrict A) :=
          hZ2i.integrableOn.const_mul _
        have i2 : Integrable (fun x => 2 * t * Z x) (μ.restrict A) := hZi.integrableOn.const_mul _
        have i3 : Integrable (fun x => t ^ 2 * Z x ^ 2 - 2 * t * Z x) (μ.restrict A) := i1.sub i2
        simp_rw [hexp] at h0
        rw [integral_add i3 (integrable_const _), integral_sub i1 i2, integral_const_mul,
          integral_const_mul, setIntegral_const, smul_eq_mul] at h0
        linarith
    rw [discrim] at h
    linarith
  have hq : ∫ x in A, Z x ^ 2 ∂μ ≤ ∫ x, Z x ^ 2 ∂μ :=
    setIntegral_le_integral hZ2i (Eventually.of_forall fun x => sq_nonneg _)
  have h1 : (1 - θ) * m ≤ ∫ x in A, Z x ∂μ := by linarith
  have h0 : 0 ≤ (1 - θ) * m := mul_nonneg (by linarith) hm0
  calc (1 - θ) ^ 2 * m ^ 2 = ((1 - θ) * m) ^ 2 := by ring
    _ ≤ (∫ x in A, Z x ∂μ) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ ≤ μ.real A * ∫ x in A, Z x ^ 2 ∂μ := hdisc
    _ ≤ μ.real A * ∫ x, Z x ^ 2 ∂μ := mul_le_mul_of_nonneg_left hq measureReal_nonneg

/-- The signed sum `∑_{i<n} ε_i a_i` with `ε_i = -1` exactly for `i ∈ s`. -/
private def signSum (a : ℕ → ℝ) (n : ℕ) (s : Finset ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, if i ∈ s then -a i else a i

private lemma signSum_succ (a : ℕ → ℝ) (n : ℕ) {t : Finset ℕ} (ht : n ∉ t) :
    signSum a (n + 1) t = signSum a n t + a n ∧
      signSum a (n + 1) (insert n t) = signSum a n t - a n := by
  refine ⟨by simp [signSum, Finset.sum_range_succ, ht], ?_⟩
  have h : ∀ i ∈ Finset.range n,
      (if i ∈ insert n t then -a i else a i) = if i ∈ t then -a i else a i := fun i hi => by
    simp [(Finset.mem_range.1 hi).ne]
  rw [signSum, signSum, Finset.sum_range_succ, Finset.sum_congr rfl h]
  simp [sub_eq_add_neg]

private lemma powerset_range_succ (n : ℕ) :
    (Finset.range (n + 1)).powerset = (insert n (Finset.range n)).powerset := by
  rw [Finset.range_add_one]

private lemma notMem_of_mem_powerset_range {n : ℕ} {t : Finset ℕ}
    (ht : t ∈ (Finset.range n).powerset) : n ∉ t :=
  fun h => Finset.notMem_range_self (Finset.mem_powerset.1 ht h)

/-- Second moment of a Rademacher sum. -/
private lemma signSum_sq (a : ℕ → ℝ) (n : ℕ) :
    ∑ s ∈ (Finset.range n).powerset, signSum a n s ^ 2 =
      2 ^ n * ∑ i ∈ Finset.range n, a i ^ 2 := by
  induction n with
  | zero => simp [signSum]
  | succ n ih =>
    have key : ∀ t ∈ (Finset.range n).powerset,
        signSum a (n + 1) t ^ 2 + signSum a (n + 1) (insert n t) ^ 2 =
          2 * signSum a n t ^ 2 + 2 * a n ^ 2 := by
      intro t ht
      obtain ⟨h1, h2⟩ := signSum_succ a n (notMem_of_mem_powerset_range ht)
      rw [h1, h2]
      ring
    rw [powerset_range_succ, Finset.sum_powerset_insert Finset.notMem_range_self,
      ← Finset.sum_add_distrib, Finset.sum_congr rfl key, Finset.sum_add_distrib,
      ← Finset.mul_sum, ih, Finset.sum_const, Finset.card_powerset, Finset.card_range,
      Finset.sum_range_succ, nsmul_eq_mul, pow_succ]
    push_cast
    ring

/-- Fourth moment bound for a Rademacher sum. -/
private lemma signSum_four (a : ℕ → ℝ) (n : ℕ) :
    ∑ s ∈ (Finset.range n).powerset, signSum a n s ^ 4 ≤
      3 * 2 ^ n * (∑ i ∈ Finset.range n, a i ^ 2) ^ 2 := by
  induction n with
  | zero => simp [signSum]
  | succ n ih =>
    have key : ∀ t ∈ (Finset.range n).powerset,
        signSum a (n + 1) t ^ 4 + signSum a (n + 1) (insert n t) ^ 4 =
          2 * signSum a n t ^ 4 + 12 * a n ^ 2 * signSum a n t ^ 2 + 2 * a n ^ 4 := by
      intro t ht
      obtain ⟨h1, h2⟩ := signSum_succ a n (notMem_of_mem_powerset_range ht)
      rw [h1, h2]
      ring
    rw [powerset_range_succ, Finset.sum_powerset_insert Finset.notMem_range_self,
      ← Finset.sum_add_distrib, Finset.sum_congr rfl key, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, signSum_sq, Finset.sum_const,
      Finset.card_powerset, Finset.card_range, Finset.sum_range_succ, nsmul_eq_mul,
      pow_succ (2 : ℝ) n]
    push_cast
    have hA : 0 ≤ ∑ i ∈ Finset.range n, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h2 : (0 : ℝ) ≤ 2 ^ n := by positivity
    nlinarith [mul_nonneg h2 (pow_nonneg (sq_nonneg (a n)) 2)]

/-- **Paley–Zygmund for Rademacher sums.** -/
theorem sign_sum_card (n : ℕ) (a : ℕ → ℝ) (ha : 0 < ∑ i ∈ Finset.range n, a i ^ 2) :
    (2 : ℝ) ^ n ≤ 12 * (((Finset.range n).powerset.filter fun s =>
      (∑ i ∈ Finset.range n, a i ^ 2) / 2 <
        (∑ i ∈ Finset.range n, if i ∈ s then -a i else a i) ^ 2).card : ℝ) := by
  change (2 : ℝ) ^ n ≤ 12 * (((Finset.range n).powerset.filter fun s =>
    (∑ i ∈ Finset.range n, a i ^ 2) / 2 < signSum a n s ^ 2).card : ℝ)
  set A := ∑ i ∈ Finset.range n, a i ^ 2
  set P := (Finset.range n).powerset with hP
  set B := P.filter fun s => A / 2 < signSum a n s ^ 2
  have h2 : ∑ s ∈ P, signSum a n s ^ 2 = 2 ^ n * A := signSum_sq a n
  have h4 : ∑ s ∈ P, signSum a n s ^ 4 ≤ 3 * 2 ^ n * A ^ 2 := signSum_four a n
  have hsplit := Finset.sum_filter_add_sum_filter_not P (fun s => A / 2 < signSum a n s ^ 2)
    (fun s => signSum a n s ^ 2)
  have hnot : ∑ s ∈ P.filter (fun s => ¬ A / 2 < signSum a n s ^ 2), signSum a n s ^ 2 ≤
      2 ^ n * (A / 2) := by
    calc _ ≤ ∑ s ∈ P.filter (fun s => ¬ A / 2 < signSum a n s ^ 2), A / 2 :=
          Finset.sum_le_sum fun s hs => not_lt.1 (Finset.mem_filter.1 hs).2
      _ = ((P.filter fun s => ¬ A / 2 < signSum a n s ^ 2).card : ℝ) * (A / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 ^ n * (A / 2) := by
          gcongr
          have := Finset.card_filter_le P (fun s => ¬ A / 2 < signSum a n s ^ 2)
          rw [hP, Finset.card_powerset, Finset.card_range] at this
          exact_mod_cast this
  have hCS : (∑ s ∈ B, signSum a n s ^ 2) ^ 2 ≤ B.card * ∑ s ∈ B, (signSum a n s ^ 2) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hB4 : ∑ s ∈ B, (signSum a n s ^ 2) ^ 2 ≤ ∑ s ∈ P, signSum a n s ^ 4 := by
    calc _ = ∑ s ∈ B, signSum a n s ^ 4 := Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => by positivity
  have hX : 2 ^ n * A / 2 ≤ ∑ s ∈ B, signSum a n s ^ 2 := by linarith
  have hX2 : (2 ^ n * A / 2) ^ 2 ≤ (B.card : ℝ) * (3 * 2 ^ n * A ^ 2) := by
    calc _ ≤ (∑ s ∈ B, signSum a n s ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hX 2
      _ ≤ _ := hCS.trans (mul_le_mul_of_nonneg_left (hB4.trans h4) (by positivity))
  have hK : 0 < (2 : ℝ) ^ n * A ^ 2 := by positivity
  refine le_of_mul_le_mul_right ?_ hK
  linarith

end QuantileProcess.IntegratedQuantile
