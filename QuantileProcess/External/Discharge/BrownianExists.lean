/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.External.BrownianExists
import EmpiricalProcess.Probability.BrownianBridgeExists

/-!
# Proof of `BrownianExists`

The Brownian bridge comes from the separate empirical-process package `EmpiricalProcess`, a Lake
path dependency of this package: `EmpiricalProcess.exists_brownianBridge` gives, on a probability
space, a process `(U_s)_{s ∈ [0, 1]}` with measurable coordinates and every path continuous,
which is a Gaussian process with `E U_s = 0` and `cov(U_s, U_t) = s ∧ t − s t`.

Brownian motion on `[0, ∞)` is obtained by the change of time and scale
`W_t = (1 + t) U_{t / (1 + t)}`. It is a centred Gaussian process, and for `s ≤ t`, with
`a = s / (1 + s) ≤ b = t / (1 + t)`,
`cov(W_s, W_t) = (1 + s)(1 + t) a (1 − b) = s`; so its finite-dimensional laws are those of
Brownian motion (`IsGaussianProcess.isPreBrownianReal_of_covariance`). Its paths are continuous
because those of `U` are.
-/

namespace QuantileProcess.External

open Set MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The time change `t ↦ t / (1 + t)` from `[0, ∞)` into `[0, 1]`. -/
noncomputable def brownianTimeChange (t : ℝ≥0) : Icc (0 : ℝ) 1 :=
  ⟨(t : ℝ) / (1 + t), div_nonneg t.2 (by positivity),
    (div_le_one (by positivity)).2 (by linarith)⟩

theorem continuous_brownianTimeChange : Continuous brownianTimeChange :=
  Continuous.subtype_mk (NNReal.continuous_coe.div (continuous_const.add NNReal.continuous_coe)
    fun t => (by positivity : (0 : ℝ) < 1 + t).ne') _

theorem brownianTimeChange_le {s t : ℝ≥0} (hst : s ≤ t) :
    ((brownianTimeChange s : ℝ)) ≤ brownianTimeChange t := by
  have hs : (s : ℝ) ≤ t := hst
  have h0 : (0 : ℝ) ≤ s := s.2
  change (s : ℝ) / (1 + s) ≤ (t : ℝ) / (1 + t)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- **Existence of Brownian motion with every path continuous** (Karatzas and Shreve 1991,
Cor. 2.2.11), from the Brownian bridge of the separate empirical-process package. -/
theorem brownianExists : BrownianExists := by
  obtain ⟨Ω, _, P, U, hP, -, hUc, hUg, hUi, hUcov⟩ := EmpiricalProcess.exists_brownianBridge
  let W : ℝ≥0 → Ω → ℝ := fun t ω => (1 + (t : ℝ)) * U (brownianTimeChange t) ω
  have hWc : ∀ ω, Continuous fun t => W t ω := fun ω =>
    (continuous_const.add NNReal.continuous_coe).mul
      ((hUc ω).comp continuous_brownianTimeChange)
  have hWg : IsGaussianProcess W P :=
    (hUg.comp_right brownianTimeChange).smul (fun t : ℝ≥0 => 1 + (t : ℝ))
  have hWi : ∀ t, P[W t] = 0 := fun t => by
    simp only [W]
    rw [integral_const_mul, hUi, mul_zero]
  have hWcov : ∀ s t : ℝ≥0, s ≤ t → cov[W s, W t; P] = s := by
    intro s t hst
    simp only [W]
    rw [covariance_const_mul_left, covariance_const_mul_right, hUcov,
      min_eq_left (brownianTimeChange_le hst)]
    have h0 : (0 : ℝ) ≤ s := s.2
    have h1 : (0 : ℝ) ≤ t := t.2
    change (1 + (s : ℝ)) * ((1 + t) * ((s : ℝ) / (1 + s) - s / (1 + s) * (t / (1 + t)))) = s
    field_simp
    ring
  exact ⟨Ω, inferInstance, P, hP, W,
    ⟨hWg.isPreBrownianReal_of_covariance hWi hWcov, Filter.Eventually.of_forall hWc⟩, hWc⟩

end QuantileProcess.External
