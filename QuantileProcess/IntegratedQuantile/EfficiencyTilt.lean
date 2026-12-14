/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.EfficiencyWIntegral

/-!
# The tilt identity for both signs of `t`

Complements to the bounded-tilt results under (W) (`CondW P`) of `EfficiencyWIntegral`:

* `tilt_abs_tiltH_le_min`: the pointwise bound as one statement,
  `|H_h| ≤ ‖h‖_∞ (F ∧ F̄)`.
* `gini_tilt_neg`: `P_{t,h} = P_{-t,-h}`.
* `tilt_norm_genLorenzL1_tilt_sub`: the exact identity
  `‖GL_{P_{t,h}} - GL_P - t P[hψ]‖_{L¹} = (t²/2) ∫ H_h²`, for every real `t` with
  `|t| ‖h‖_∞ ≤ 1`. The case `t < 0` follows from the case `t ≥ 0` (`wIntegral_norm_genLorenzL1_tilt_sub`)
  through `h ↦ -h`.
* The remainder is `O(t²)`, with the explicit bound `(t²/2) ‖h‖_∞² (E X₋ + ∫_0^∞ F̄²)`
  (`wIntegral_integral_tiltH_sq_le`); the derivative is `wIntegral_tendsto_genLorenzL1_tilt`.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core QuantileProcess.External
open scoped ENNReal

section Tilt

variable {P : Measure ℝ} [IsProbabilityMeasure P] {h : ℝ → ℝ}

/-- **The pointwise bound**: `|H_h(x)| ≤ S (F(x) ∧ F̄(x))` for any bound `S` of `|h|`. -/
theorem tilt_abs_tiltH_le_min (hh : BddScore P h) {S : ℝ} (hS : ∀ x, |h x| ≤ S) (x : ℝ) :
    |effInt_tiltH P h x| ≤ S * min (cdf P x) (1 - cdf P x) := by
  have hS0 : 0 ≤ S := (abs_nonneg (h 0)).trans (hS 0)
  rw [mul_min_of_nonneg _ _ hS0]
  exact le_min (wIntegral_abs_tiltH_le_cdf hS x) (wIntegral_abs_tiltH_le_fbar hh hS x)

omit [IsProbabilityMeasure P] in
/-- `-h` is a bounded score with the same bound. -/
theorem tilt_bddScore_neg (hh : BddScore P h) : BddScore P (-h) := by
  obtain ⟨hm, ⟨C, hC⟩, h0⟩ := hh
  refine ⟨hm.neg, ⟨C, fun x => by simpa using hC x⟩, ?_⟩
  simp only [Pi.neg_apply, integral_neg, h0, neg_zero]

omit [IsProbabilityMeasure P] in
theorem tilt_tiltH_neg (x : ℝ) : effInt_tiltH P (-h) x = -effInt_tiltH P h x := by
  simp only [effInt_tiltH, Pi.neg_apply, integral_neg]

/-- **The exact remainder for every sign of `t`**: under (W), for a bounded score `h` with `|h| ≤ S`
and `|t| S ≤ 1`, `‖GL_{P_{t,h}} - GL_P - t P[hψ]‖_{L¹} = (t²/2) ∫ H_h²`. -/
theorem tilt_norm_genLorenzL1_tilt_sub (hW : CondW P) (hh : BddScore P h)
    {S : ℝ} (hS : ∀ x, |h x| ≤ S) {t : ℝ} (htS : |t| * S ≤ 1)
    [IsProbabilityMeasure (tilt P h t)] :
    ‖genLorenzL1 (cdf (tilt P h t)) - genLorenzL1 (cdf P) -
        t • ∫ x, h x • psiL1 P x ∂P‖ =
      t ^ 2 / 2 * (∫⁻ x, ENNReal.ofReal (effInt_tiltH P h x ^ 2)).toReal := by
  rcases le_or_gt 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0] at htS
    exact wIntegral_norm_genLorenzL1_tilt_sub hW hh hS ht0 htS
  · have hh' := tilt_bddScore_neg hh
    have hS' : ∀ x, |(-h) x| ≤ S := fun x => by simpa using hS x
    have e := gini_tilt_neg (P := P) (h := h) t
    have : IsProbabilityMeasure (tilt P (-h) (-t)) := by rw [← e]; infer_instance
    have k := wIntegral_norm_genLorenzL1_tilt_sub hW hh' hS' (t := -t) (by linarith)
      (by rw [abs_of_neg ht0] at htS; linarith)
    have e2 : ∫ x, (-h) x • psiL1 P x ∂P =
        -∫ x, h x • psiL1 P x ∂P := by
      simp only [Pi.neg_apply, neg_smul, integral_neg]
    simp only [tilt_tiltH_neg, neg_sq] at k
    rw [e2, ← e, smul_neg, neg_smul, neg_neg] at k
    exact k

end Tilt

end QuantileProcess.IntegratedQuantile
