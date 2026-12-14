/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.Core.Bootstrap.Defs

/-!
# Expectations over the resample

`bootMean n f`: the expectation of `f(I)` over the uniform index map `I : Fin n → Fin n`, the
bootstrap expectation given the data. Linearity, and the facts that each `I j` is uniform on
`Fin n` and that `I j`, `I j'` are independent for `j ≠ j'`.
-/

namespace QuantileProcess.Core

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The expectation over Efron's resample given the data. -/
noncomputable def bootMean (n : ℕ) (f : (Fin n → Fin n) → ℝ) : ℝ :=
  (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ * ∑ I, f I

/-- `bootMean` of a sum. -/
theorem bootMean_add (n : ℕ) (f g : (Fin n → Fin n) → ℝ) :
    bootMean n (fun I => f I + g I) = bootMean n f + bootMean n g := by
  simp only [bootMean, Finset.sum_add_distrib, mul_add]

/-- `bootMean` of a constant multiple. -/
theorem bootMean_const_mul (n : ℕ) (c : ℝ) (f : (Fin n → Fin n) → ℝ) :
    bootMean n (fun I => c * f I) = c * bootMean n f := by
  simp only [bootMean, ← Finset.mul_sum]
  ring

/-- `bootMean` of a finite sum. -/
theorem bootMean_finsetSum (n : ℕ) {ι : Type*} (s : Finset ι) (f : ι → (Fin n → Fin n) → ℝ) :
    bootMean n (fun I => ∑ j ∈ s, f j I) = ∑ j ∈ s, bootMean n (f j) := by
  simp only [bootMean]
  rw [Finset.sum_comm, Finset.mul_sum]

/-- `bootMean` of a constant. -/
theorem bootMean_const {n : ℕ} (hn : 0 < n) (c : ℝ) : bootMean n (fun _ => c) = c := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h : (Fintype.card (Fin n → Fin n) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [bootMean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- `card (Fin n → Fin n) = n · card ({k // k ≠ j} → Fin n)`. -/
theorem card_fun_fin_eq (n : ℕ) (j : Fin n) :
    (Fintype.card (Fin n → Fin n) : ℝ) = n * Fintype.card ({k // k ≠ j} → Fin n) := by
  have : Fintype.card (Fin n → Fin n) = n * Fintype.card ({k // k ≠ j} → Fin n) := by
    rw [Fintype.card_congr (Equiv.funSplitAt j (Fin n)), Fintype.card_prod, Fintype.card_fin]
  exact_mod_cast this

/-- Under the uniform resample, `I j` is uniform on `Fin n`. -/
theorem bootMean_apply {n : ℕ} (hn : 0 < n) (j : Fin n) (φ : Fin n → ℝ) :
    bootMean n (fun I => φ (I j)) = (n : ℝ)⁻¹ * ∑ i, φ i := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hM : (Fintype.card ({k // k ≠ j} → Fin n) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hs : ∑ I : Fin n → Fin n, φ (I j) =
      (Fintype.card ({k // k ≠ j} → Fin n) : ℝ) * ∑ i, φ i := by
    rw [← (Equiv.funSplitAt j (Fin n)).symm.sum_comp, Fintype.sum_prod_type]
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
  rw [bootMean, hs, card_fun_fin_eq n j]
  field_simp

/-- Under the uniform resample, `I j` and `I j'` are independent for `j' ≠ j`: a centred
function of `I j` is uncorrelated with any function of `I j'`. -/
theorem bootMean_apply_mul_apply_eq_zero {n : ℕ} {j j' : Fin n} (h : j' ≠ j) {φ : Fin n → ℝ}
    (hφ : ∑ i, φ i = 0) (ψ : Fin n → ℝ) : bootMean n (fun I => φ (I j) * ψ (I j')) = 0 := by
  have hs : ∑ I : Fin n → Fin n, φ (I j) * ψ (I j') = 0 := by
    rw [← (Equiv.funSplitAt j (Fin n)).symm.sum_comp, Fintype.sum_prod_type]
    simp [h, ← Finset.mul_sum, ← Finset.sum_mul, hφ]
  rw [bootMean, hs, mul_zero]

end QuantileProcess.Core
