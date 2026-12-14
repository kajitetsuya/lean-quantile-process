/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Probability.BrownianMotion.Basic

/-!
# External: existence of Brownian motion (Karatzas–Shreve 1991, Cor. 2.2.11)
-/

namespace QuantileProcess.External

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- **Existence of Brownian motion** (Karatzas and Shreve 1991, *Brownian Motion and Stochastic
Calculus*, 2nd ed., Corollary 2.2.11, p. 55, from the Kolmogorov extension theorem, Thm 2.2.2,
and the Kolmogorov–Čentsov theorem, Thm 2.2.8): on some probability space there is a process
`W = (W_t)_{t ≥ 0}` with `W_0 = 0`, independent centered Gaussian increments
`W_t - W_s ∼ N(0, t - s)`, and every path continuous. In mathlib's terms, its finite-dimensional
laws are those of `IsPreBrownianReal` (equivalent for processes started at `0`: Karatzas–Shreve,
Def. 2.1.1, p. 47, and p. 48), and all paths are continuous. -/
def BrownianExists : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (W : ℝ≥0 → Ω → ℝ), IsBrownianReal W P ∧ ∀ ω, Continuous fun t => W t ω

end QuantileProcess.External
