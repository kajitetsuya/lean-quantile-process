/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.Core.Cdf.Defs
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

/-!
# The quantile process in `L¹(0, 1)`: definitions

* `supportSet G = {x : 0 < G x < 1}`; for a cdf it differs from `(α_G, β_G)` by at most the two
  endpoints.
* `lsMeasure G`: the Lebesgue–Stieltjes measure `dQ` of the quantile function `Q = G⁻¹` on
  `(0, 1)`, defined as the image of Lebesgue measure on `supportSet G` under `G`. The
  identification `lsMeasure G [a, b) = Q(b) - Q(a)` for `0 < a < b < 1` is Lemma A.2
  (`lsMeasure_Ico`).
* `LocallyAbsCont Q`: `Q` is absolutely continuous on every compact subinterval of `(0, 1)`.
* `IsQuantileDensity Q q`: `q` is a density for `Q`, `Q(b) - Q(a) = ∫_a^b q` on `(0, 1)`.
* `PropertyQ μ`: Property Q of the paper, `Q` locally absolutely continuous and
  `∫_0^1 √(u(1-u)) dQ(u) < ∞`.
* `tangentSet F = T_F`: integrable `h = g ∘ F` with `g` continuous on `[0, 1]`,
  `g(0) = g(1) = 0`.
-/

namespace QuantileProcess.QuantileL1

open Set MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

/-- `{x : 0 < G x < 1}`. -/
def supportSet (G : ℝ → ℝ) : Set ℝ := {x | 0 < G x ∧ G x < 1}

/-- The Lebesgue–Stieltjes measure `dQ` of the quantile function of `G`, as the image of Lebesgue
measure on `{0 < G < 1}` under `G`. -/
noncomputable def lsMeasure (G : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (supportSet G)).map G

/-- `Q` is absolutely continuous on every compact subinterval of `(0, 1)`. -/
def LocallyAbsCont (Q : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 → AbsolutelyContinuousOnInterval Q a b

/-- `q` is a density for `Q` on `(0, 1)`: locally integrable with `Q(b) - Q(a) = ∫_a^b q`. -/
def IsQuantileDensity (Q q : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 →
    IntervalIntegrable q volume a b ∧ Q b - Q a = ∫ v in a..b, q v

/-- **Property Q**: the quantile function of `μ` is locally absolutely continuous and
`∫_0^1 √(u(1-u)) dQ(u) < ∞`. -/
def PropertyQ (μ : Measure ℝ) : Prop :=
  LocallyAbsCont (quantile μ) ∧
    ∫⁻ u, ENNReal.ofReal (√(u * (1 - u))) ∂(lsMeasure (cdf μ)) < ∞

/-- The tangent set `T_F`: integrable `h = g ∘ F` with `g` continuous on `[0, 1]` and
`g(0) = g(1) = 0`. -/
def tangentSet (F : ℝ → ℝ) : Set (ℝ → ℝ) :=
  {h | Integrable h ∧ ∃ g : ℝ → ℝ, ContinuousOn g (Icc 0 1) ∧ g 0 = 0 ∧ g 1 = 0 ∧ h = g ∘ F}

end QuantileProcess.QuantileL1
