/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.InverseMapDelta
import QuantileProcess.Core.Empirical.Cdf
import QuantileProcess.Core.Cdf.Law

/-!
# The integrated quantile process as a random element of `C([0, 1])`

`iqProcC μ x n = √n (GL_n - GL) ∈ C([0, 1], ℝ)`, with `GL_n(u) = ∫_0^u Q_n` the integrated
empirical quantile of the first `n` data points and `GL(u) = ∫_0^u Q` that of the law `μ`. For a
law with a finite first moment it is the integrated quantile process `iqProc μ x n` on `[0, 1]`
(`iqProcC_apply`); it depends continuously on the data (`continuous_iqProcC`), so it is a Borel
random element of `C([0, 1])` for a measurable sample (`measurable_iqProcC`).
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core

/-- The integrated quantile process `√n (GL_n - GL)` as an element of `C([0, 1], ℝ)`. -/
noncomputable def iqProcC (μ : Measure ℝ) (x : ℕ → ℝ) (n : ℕ) : C(unitInterval, ℝ) :=
  √(n : ℝ) • (empIntQuantileC x n - intQuantileFnC (cdf μ))

theorem iqProcC_apply {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable id μ)
    (x : ℕ → ℝ) (n : ℕ) (u : unitInterval) :
    iqProcC μ x n u = iqProc μ x n u := by
  simp only [iqProcC, ContinuousMap.smul_apply, ContinuousMap.sub_apply, empIntQuantileC_apply,
    intQuantileFnC_apply (isIntegrableCDF_cdf hμ), smul_eq_mul, iqProc, empIntQuantile,
    genLorenz]

/-- `iqProcC μ x n` depends continuously on the data (product topology on `ℕ → ℝ`). -/
theorem continuous_iqProcC (μ : Measure ℝ) (n : ℕ) :
    Continuous fun x : ℕ → ℝ => iqProcC μ x n :=
  ((continuous_empIntQuantileC n).sub continuous_const).const_smul (√(n : ℝ))

/-- The integrated quantile process is a Borel random element of `C([0, 1])`. -/
theorem measurable_iqProcC {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (μ : Measure ℝ) (n : ℕ) :
    Measurable fun ω => iqProcC μ (fun i => X i ω) n :=
  (continuous_iqProcC μ n).measurable.comp (measurable_pi_iff.mpr hX)

end QuantileProcess.IntegratedQuantile
