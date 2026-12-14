/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# External: existence of a tied-down Brownian sheet with a given copula

A **copula** is the restriction of the cdf of a probability measure `κ` on `ℝ²` whose two
marginals are uniform on `(0, 1)`: `C(u, v) = κ((-∞, u] × (-∞, v])`.

A **tied-down Brownian sheet with intensity `C`** (Gänssler and Stute 1987, *Seminar on Empirical
Processes*, p. 52) is a centered Gaussian process `S` on `[0, 1]²` with covariance kernel

  `E S(u, v) S(u', v') = C(u ∧ u', v ∧ v') - C(u, v) C(u', v')`.

It is the `κ`-Brownian bridge indexed by the lower-left quadrants `(-∞, u] × (-∞, v]`. Since the
marginals of `κ` are uniform, `E (S(u, v) - S(u', v'))² ≤ |u - u'| + |v - v'|`. Gaussian moments
then give `E |S(u, v) - S(u', v')|⁶ ≤ c (|u - u'| + |v - v'|)³`, and the Kolmogorov–Chentsov
criterion on `[0, 1]²` gives a version with continuous paths; changing it to `0` on a null set
makes every path continuous without changing the finite-dimensional laws.

Gänssler–Stute, p. 52, defines the sheet (as `B°`, centered, Gaussian, with the covariance above);
p. 50 defines the copula. The book does not prove continuity of paths for an arbitrary copula; it
rests on the argument above.

`TiedDownSheetExists` asserts that for every copula such a process exists on some probability
space, with every path continuous on `[0, 1]²`.
-/

namespace QuantileProcess.External

open Set MeasureTheory ProbabilityTheory

/-- `C` is a copula: the restriction of the cdf of a probability measure on `ℝ²` with uniform
marginals on `(0, 1)`. -/
def IsCopula (C : ℝ → ℝ → ℝ) : Prop :=
  ∃ κ : Measure (ℝ × ℝ), IsProbabilityMeasure κ ∧
    κ.map Prod.fst = volume.restrict (Ioo 0 1) ∧ κ.map Prod.snd = volume.restrict (Ioo 0 1) ∧
    ∀ u v, C u v = κ.real (Iic u ×ˢ Iic v)

/-- A tied-down Brownian sheet with intensity `C`: a centered Gaussian process on `[0, 1]²` with
covariance `C(u ∧ u', v ∧ v') - C(u, v) C(u', v')` and every path continuous on `[0, 1]²`. -/
structure IsTiedDownSheet {Ω : Type*} [MeasurableSpace Ω] (C : ℝ → ℝ → ℝ)
    (S : ℝ → ℝ → Ω → ℝ) (P : Measure Ω) : Prop where
  measurable : ∀ u v, Measurable (S u v)
  gaussian : IsGaussianProcess (fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 => S p.1 p.2) P
  integral_eq_zero : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, ∫ ω, S u v ω ∂P = 0
  integral_mul : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1,
    ∀ v' ∈ Icc (0 : ℝ) 1,
    ∫ ω, S u v ω * S u' v' ω ∂P = C (min u u') (min v v') - C u v * C u' v'
  continuousOn : ∀ ω, ContinuousOn (fun p : ℝ × ℝ => S p.1 p.2 ω) (Icc 0 1 ×ˢ Icc 0 1)

/-- **Existence of a tied-down Brownian sheet** (Gänssler and Stute 1987, p. 52): for every
copula `C`, on some probability space there is a tied-down Brownian sheet with intensity `C`
whose paths are all continuous on `[0, 1]²`. -/
def TiedDownSheetExists : Prop :=
  ∀ C : ℝ → ℝ → ℝ, IsCopula C →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : ℝ → ℝ → Ω → ℝ), IsTiedDownSheet C S P

end QuantileProcess.External
