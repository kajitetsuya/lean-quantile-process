/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.Core.Cdf.Defs

/-!
# Empirical objects and processes: definitions

For data `x : ℕ → ℝ` and a sample size `n`, the empirical objects read `x 0, …, x (n-1)`:

* `empCdf x n = F_n`, `empQuantile x n = Q_n`, `empIntQuantile x n = GL_n = ∫_0^· Q_n`.

For a law `μ`, the processes are total functions (junk `0` off their domain):

* `empProc μ x n = 𝔽_n = √n (F_n - F)`;
* `quantProc μ x n = ℚ_n = √n (Q_n - Q)` on `(0, 1)`, `0` elsewhere;
* `iqProc μ x n = W_n = √n (GL_n - GL)`.

A random version is the deterministic object at `x = fun i => X i ω`.
-/

namespace QuantileProcess.Core

open Set MeasureTheory ProbabilityTheory

/-- The empirical cdf of the first `n` data points, `t ↦ n⁻¹ ∑_{i<n} 1{x i ≤ t}`. -/
noncomputable def empCdf (x : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if x i ≤ t then 1 else 0

/-- The empirical quantile `Q_n = F_n⁻¹`. -/
noncomputable def empQuantile (x : ℕ → ℝ) (n : ℕ) : ℝ → ℝ := quantileFn (empCdf x n)

/-- The empirical generalized Lorenz curve `GL_n(u) = ∫_0^u Q_n`. -/
noncomputable def empIntQuantile (x : ℕ → ℝ) (n : ℕ) : ℝ → ℝ := intQuantileFn (empCdf x n)

/-- The empirical process `𝔽_n = √n (F_n - F)`. -/
noncomputable def empProc (μ : Measure ℝ) (x : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  √(n : ℝ) * (empCdf x n t - cdf μ t)

open Classical in
/-- The quantile process `ℚ_n = √n (Q_n - Q)` on `(0, 1)`, `0` elsewhere. -/
noncomputable def quantProc (μ : Measure ℝ) (x : ℕ → ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  if u ∈ Ioo (0 : ℝ) 1 then √(n : ℝ) * (empQuantile x n u - quantile μ u) else 0

/-- The integrated quantile process `W_n = √n (GL_n - GL)`. -/
noncomputable def iqProc (μ : Measure ℝ) (x : ℕ → ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  √(n : ℝ) * (empIntQuantile x n u - genLorenz μ u)

end QuantileProcess.Core
