/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.MeasureTheory.Measure.Tight
import EmpiricalProcess.Probability.ConverseCLT

/-!
# Tight normalized sums force a finite second moment

If `ξ₁, ξ₂, …` are i.i.d. with `E|ξ| < ∞` and the laws of
`S_n = n^{-1/2} ∑_{i<n} (ξ_i - Eξ)` form a tight set, then `Eξ² < ∞`
(`memLp_two_of_isTightMeasureSet`). This is the converse of the central limit theorem invoked in
van der Vaart and Wellner (2023), proof of Lemma 2.3.9, p. 177. Both results below are derived
from the separate empirical-process package `EmpiricalProcess` (`Probability/ConverseCLT.lean`):

* `memLp_two_of_charFun_ge`: if `‖E e^{itS_n}‖ ≥ 1/2` for some `t ≠ 0` and all large `n`, then
  `Eξ² < ∞`, from `EmpiricalProcess.lintegral_sq_symmLaw_le_of_charFun` (the symmetrized law has
  a finite second moment), `EmpiricalProcess.lintegral_sq_ne_top_of_symmLaw` and
  `EmpiricalProcess.memLp_two_of_lintegral_map_sq_ne_top`;
* `memLp_two_of_isTightMeasureSet`, from `EmpiricalProcess.memLp_two_of_measure_le` applied to
  the centred variables `ξ_i - Eξ`.

Also: `exists_bound_of_isTightMeasureSet` (tight real laws are bounded in probability) and
`norm_one_sub_charFun_le` (`‖1 - E e^{itS}‖ ≤ |t| M + 2 P(|S| > M)`).
-/

namespace QuantileProcess.Core

open MeasureTheory ProbabilityTheory Filter Topology Complex
open scoped ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- The normalized centered sum `S_n = n^{-1/2} ∑_{i<n} (ξ_i - m)`. -/
noncomputable def normSum (ξ : ℕ → Ω → ℝ) (m : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (ξ i ω - m)

/-- If `‖E e^{itS_n}‖ ≥ 1/2` for some `t ≠ 0` and all large `n`, then `Eξ² < ∞`. -/
theorem memLp_two_of_charFun_ge {ξ : ℕ → Ω → ℝ} (hind : iIndepFun ξ P)
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (m : ℝ) {t : ℝ} (ht : t ≠ 0) {N : ℕ}
    (hge : ∀ n ≥ N, 1 / 2 ≤ ‖charFun (P.map (normSum ξ m n)) t‖) : MemLp (ξ 0) 2 P := by
  set ζ : ℕ → Ω → ℝ := fun i ω => ξ i ω - m with hζ
  have hindζ : iIndepFun ζ P := hind.comp (fun _ x => x - m) fun _ => measurable_id.sub_const m
  have hidζ : ∀ i, IdentDistrib (ζ i) (ζ 0) P P := fun i =>
    (hid i).comp (measurable_id.sub_const m)
  set ν := P.map (ζ 0) with hν
  have hsum : ∀ n, normSum ξ m n = fun ω => (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, ζ k ω :=
    fun n => rfl
  have hL : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (1 - ‖charFun ν ((√(n : ℝ))⁻¹ * |t|)‖ ^ 2) ≤ -Real.log (1 / 4) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have h1 := hge n hn
    rw [hsum n, charFun_inv_sqrt_mul_sum hindζ hidζ, norm_pow] at h1
    have habs : ‖charFun ν ((√(n : ℝ))⁻¹ * |t|)‖ = ‖charFun ν ((√(n : ℝ))⁻¹ * t)‖ := by
      rcases abs_choice t with h | h <;> rw [h]
      rw [mul_neg, charFun_neg, Complex.norm_conj]
    rw [habs]
    refine EmpiricalProcess.nat_mul_one_sub_le_neg_log (sq_nonneg _) (by norm_num) ?_
    rw [← pow_mul, pow_mul']
    calc (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) h1 2
  have hsym := EmpiricalProcess.lintegral_sq_symmLaw_le_of_charFun ν (abs_pos.2 ht) hL
  have hν2 := EmpiricalProcess.lintegral_sq_ne_top_of_symmLaw ν
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsym)
  have hζ2 : MemLp (ζ 0) 2 P :=
    EmpiricalProcess.memLp_two_of_lintegral_map_sq_ne_top (hidζ 0).aemeasurable_fst hν2
  have : ξ 0 = fun ω => ζ 0 ω + m := by funext ω; simp [hζ]
  rw [this]
  exact hζ2.add (memLp_const m)

omit [IsProbabilityMeasure P] in
/-- Tight laws of real random variables are bounded in probability. -/
theorem exists_bound_of_isTightMeasureSet {S : ℕ → Ω → ℝ} (hS : ∀ n, Measurable (S n))
    (htight : IsTightMeasureSet (Set.range fun n => P.map (S n))) :
    ∀ ε > 0, ∃ M : ℝ, ∀ n, P.real {ω | M < |S n ω|} ≤ ε := by
  intro ε hε
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight
  obtain ⟨K, hK, hKμ⟩ := htight (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨M, fun n => ?_⟩
  have h1 := hKμ (P.map (S n)) ⟨n, rfl⟩
  rw [Measure.map_apply (hS n) hK.isClosed.isOpen_compl.measurableSet] at h1
  have hsub : {ω | M < |S n ω|} ⊆ S n ⁻¹' Kᶜ := fun ω hω hmem => by
    have := hM hmem
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
    exact absurd this (not_le.mpr hω)
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal hε.le ((measure_mono hsub).trans h1)

/-- `‖1 - E e^{itS}‖ ≤ |t| M + 2 P(|S| > M)` for `M ≥ 0`. -/
theorem norm_one_sub_charFun_le {S : Ω → ℝ} (hS : Measurable S) (t : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ‖1 - charFun (P.map S) t‖ ≤ |t| * M + 2 * P.real {ω | M < |S ω|} := by
  have hset : MeasurableSet {ω | M < |S ω|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hS)
  have hcont : Continuous fun x : ℝ => Complex.exp (↑t * ↑x * I) := by fun_prop
  have hint : Integrable (fun ω => Complex.exp (↑t * ↑(S ω) * I)) P :=
    (integrable_const (1 : ℝ)).mono' (hcont.comp_aestronglyMeasurable hS.aestronglyMeasurable)
      (ae_of_all _ fun ω => by
      rw [show (↑t * ↑(S ω) * I : ℂ) = ((t * S ω : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I])
  have hcf : charFun (P.map S) t = ∫ ω, Complex.exp (↑t * ↑(S ω) * I) ∂P := by
    rw [charFun_apply_real, integral_map hS.aemeasurable hcont.aestronglyMeasurable]
  have hg : Integrable (fun ω => |t| * M + {ω | M < |S ω|}.indicator (fun _ => (2 : ℝ)) ω) P :=
    (integrable_const _).add ((integrable_const _).indicator hset)
  rw [hcf, show (1 : ℂ) = ∫ _, (1 : ℂ) ∂P by simp, ← integral_sub (integrable_const _) hint]
  refine (norm_integral_le_of_norm_le hg (ae_of_all _ fun ω => ?_)).trans ?_
  · have h1 : ‖1 - Complex.exp (↑t * ↑(S ω) * I)‖ ≤ |t * S ω| := by
      rw [norm_sub_rev, show (↑t * ↑(S ω) * I : ℂ) = I * ((t * S ω : ℝ) : ℂ) by push_cast; ring]
      simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := t * S ω)
    have h2 : ‖1 - Complex.exp (↑t * ↑(S ω) * I)‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [show (↑t * ↑(S ω) * I : ℂ) = ((t * S ω : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, norm_one]
      norm_num
    by_cases hω : M < |S ω|
    · rw [Set.indicator_of_mem (by exact hω)]
      linarith [mul_nonneg (abs_nonneg t) hM]
    · rw [Set.indicator_of_notMem (by exact hω), add_zero]
      rw [abs_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (not_lt.mp hω) (abs_nonneg t))
  · rw [integral_add (integrable_const _) ((integrable_const _).indicator hset), integral_const,
      integral_indicator_const _ hset]
    simp [mul_comm]

/-- **Tight normalized sums force a finite second moment**: tight normalized sums of i.i.d.
integrable variables force a finite second moment. -/
theorem memLp_two_of_isTightMeasureSet {ξ : ℕ → Ω → ℝ} (hind : iIndepFun ξ P)
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (hξ : ∀ i, Measurable (ξ i))
    (htight : IsTightMeasureSet (Set.range fun n => P.map (normSum ξ (∫ ω, ξ 0 ω ∂P) n))) :
    MemLp (ξ 0) 2 P := by
  set m := ∫ ω, ξ 0 ω ∂P
  obtain ⟨M, hM⟩ := exists_bound_of_isTightMeasureSet (fun n =>
    measurable_const.mul (Finset.measurable_sum _ fun i _ => (hξ i).sub_const _)) htight (1 / 8)
    (by norm_num)
  set ζ : ℕ → Ω → ℝ := fun i ω => ξ i ω - m with hζ
  have hindζ : iIndepFun ζ P := hind.comp (fun _ x => x - m) fun _ => measurable_id.sub_const m
  have hidζ : ∀ i, IdentDistrib (ζ i) (ζ 0) P P := fun i =>
    (hid i).comp (measurable_id.sub_const m)
  have hζ2 : MemLp (ζ 0) 2 P := by
    refine EmpiricalProcess.memLp_two_of_measure_le hindζ hidζ (M := M) (δ := 1 / 8)
      (by norm_num) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine (measureReal_mono fun ω (hω : M * √(n : ℝ) < |∑ k ∈ Finset.range n, ζ k ω|) => ?_).trans
      (hM n)
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    show M < |(√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (ξ i ω - m)|
    rw [abs_mul, abs_inv, abs_of_pos hs, inv_mul_eq_div, lt_div_iff₀ hs]
    exact hω
  have : ξ 0 = fun ω => ζ 0 ω + m := by funext ω; simp [hζ]
  rw [this]
  exact hζ2.add (memLp_const m)

end QuantileProcess.Core
