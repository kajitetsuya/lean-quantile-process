/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.TailsDefs

/-!
# Lorenz curves and the Gini coefficient: definitions

For a function `F : ℝ → ℝ` (a cdf), a law `μ` on `ℝ` and data `x : ℕ → ℝ`:

* `sampleMean x n = X̄_n = n⁻¹ ∑_{i<n} x_i` (`0` for `n = 0`);
* `lorenzFn F u = L(u) = GL(u)/GL(1)`, with `GL = intQuantileFn F`; `lorenz μ = lorenzFn (cdf μ)`
  is the Lorenz curve of the law;
* `empLorenz x n u = L̂_n(u) = GL_n(u)/X̄_n`, with the convention `L̂_n(u) = u` when `X̄_n = 0`
  (the same definition with the resample `resample x n I` in place of `x` is the bootstrap curve
  `L̂_n^*`, with the same convention);
* `giniFn F = 1 - 2 ∫_0^1 L`, `gini μ = giniFn (cdf μ)`, and `empGini x n = ĝ_n = 1 - 2 ∫_0^1 L̂_n`
  (so `ĝ_n = 0` when `X̄_n = 0`);
* `lorenzProc μ x n u = 𝕃_n(u) = √n (L̂_n(u) - L(u))`, with `L = lorenz μ`.

These are functions of `u ∈ ℝ`; only their values on `[0, 1]` are used. The empirical objects
are deterministic functions of the data; for an i.i.d. sample `X` with law `μ` they are evaluated
at `fun i => X i ω`.
-/

namespace QuantileProcess.IntegratedQuantile

open Set MeasureTheory ProbabilityTheory QuantileProcess.Core

/-- The sample mean `X̄_n = n⁻¹ ∑_{i<n} x_i` (`0` for `n = 0`). -/
noncomputable def sampleMean (x : ℕ → ℝ) (n : ℕ) : ℝ := (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, x i

/-- The Lorenz curve `L(u) = GL(u)/GL(1)` of a cdf `F`, with `GL(u) = ∫_0^u Q`. When
`GL(1) = 0` (a zero mean, or no finite mean, where the integral takes the junk value `0`), the
division by zero gives `L = 0`. -/
noncomputable def lorenzFn (F : ℝ → ℝ) (u : ℝ) : ℝ := intQuantileFn F u / intQuantileFn F 1

/-- The Lorenz curve of a law, `L = GL/GL(1)` with `GL = genLorenz μ`; `L = 0` when
`GL(1) = 0` (zero mean, or no finite mean). -/
noncomputable def lorenz (μ : Measure ℝ) : ℝ → ℝ := lorenzFn (cdf μ)

/-- The empirical Lorenz curve `L̂_n(u) = GL_n(u)/X̄_n`, and `L̂_n(u) = u` when `X̄_n = 0`. -/
noncomputable def empLorenz (x : ℕ → ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  if sampleMean x n = 0 then u else intQuantileFn (empCdf x n) u / sampleMean x n

/-- The Gini coefficient `g = 1 - 2 ∫_0^1 L` of a cdf `F`; `g = 1` when `GL(1) = 0` (then
`L = 0`). -/
noncomputable def giniFn (F : ℝ → ℝ) : ℝ := 1 - 2 * ∫ u in (0 : ℝ)..1, lorenzFn F u

/-- The Gini coefficient of a law; `g = 1` when `GL(1) = 0` (zero mean, or no finite mean). -/
noncomputable def gini (μ : Measure ℝ) : ℝ := giniFn (cdf μ)

/-- The empirical Gini coefficient `ĝ_n = 1 - 2 ∫_0^1 L̂_n`. -/
noncomputable def empGini (x : ℕ → ℝ) (n : ℕ) : ℝ := 1 - 2 * ∫ u in (0 : ℝ)..1, empLorenz x n u

/-- The Lorenz process `𝕃_n(u) = √n (L̂_n(u) - L(u))`, `L` the Lorenz curve of `μ`. -/
noncomputable def lorenzProc (μ : Measure ℝ) (x : ℕ → ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  √(n : ℝ) * (empLorenz x n u - lorenz μ u)

theorem lorenz_apply (μ : Measure ℝ) (u : ℝ) :
    lorenz μ u = genLorenz μ u / genLorenz μ 1 := rfl

theorem gini_eq (μ : Measure ℝ) : gini μ = 1 - 2 * ∫ u in (0 : ℝ)..1, lorenz μ u := rfl

end QuantileProcess.IntegratedQuantile
