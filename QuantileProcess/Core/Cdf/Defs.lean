/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.CDF
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Distribution functions and quantiles: definitions

Function level (the analytic maps act on functions):

* `IsCDF G`: `G : ℝ → ℝ` is a cumulative distribution function.
* `quantileFn G u = inf {x ∈ ℝ : u ≤ G x}`, the left quantile `Q_G = G⁻¹`.
* `IsIntegrableCDF G`: `G` is a cdf whose left quantile is integrable on `(0, 1)`; equivalently
  the modified cdf `G̃ = G - 1_{[0, ∞)}` lies in `L¹(ℝ)`.
* `modCdf G = G̃`, `intCdf G x = ∫_{-∞}^x G`, `intQuantileFn G u = ∫_0^u Q_G`.
* `lowerEnd G`, `upperEnd G`: the support endpoints `α_G`, `β_G` in `EReal`.
* `IsAdmissibleCDF F G`: `G` is an integrable cdf with `G = 0` below `α_F` and `G = 1` from
  `β_F` on (the domain of the inverse map at `F`).
* `extQuantile F`: the quantile on `[0, 1]` with `Q(0) = α_F`, `Q(1) = β_F`, in `EReal`.

Law level (statistical objects are indexed by the law `μ : Measure ℝ`):

* `cdf μ` is mathlib's `ProbabilityTheory.cdf μ`;
* `quantile μ = quantileFn (cdf μ)`; `genLorenz μ = intQuantileFn (cdf μ)`.
-/

namespace QuantileProcess.Core

open Set Filter Topology MeasureTheory ProbabilityTheory

/-- `G` is a cumulative distribution function: nondecreasing, right-continuous, with limits
`0` at `-∞` and `1` at `+∞`. -/
structure IsCDF (G : ℝ → ℝ) : Prop where
  mono : Monotone G
  rightCts : ∀ x, ContinuousWithinAt G (Ici x) x
  tendsto_atBot : Tendsto G atBot (𝓝 0)
  tendsto_atTop : Tendsto G atTop (𝓝 1)

/-- The left quantile `Q_G(u) = G⁻¹(u) = inf {x ∈ ℝ : u ≤ G x}`. Only `u ∈ (0, 1)` is
meaningful; elsewhere the value is the `sInf` junk value. -/
noncomputable def quantileFn (G : ℝ → ℝ) (u : ℝ) : ℝ := sInf {x | u ≤ G x}

/-- `G` is a cdf whose left quantile lies in `L¹(0, 1)` (the class `𝔻¹`). -/
def IsIntegrableCDF (G : ℝ → ℝ) : Prop := IsCDF G ∧ IntegrableOn (quantileFn G) (Ioo 0 1)

/-- The modified cdf `G̃ = G - 1_{[0, ∞)}`. -/
noncomputable def modCdf (G : ℝ → ℝ) (x : ℝ) : ℝ := G x - if 0 ≤ x then 1 else 0

/-- The primitive `(JG)(x) = ∫_{-∞}^x G(t) dt`. -/
noncomputable def intCdf (G : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in Iic x, G t

/-- The integrated quantile `u ↦ ∫_0^u Q_G`. -/
noncomputable def intQuantileFn (G : ℝ → ℝ) (u : ℝ) : ℝ := ∫ v in (0 : ℝ)..u, quantileFn G v

/-- The lower support endpoint `α_G = inf {x ∈ ℝ : G x > 0}` in `EReal`. -/
noncomputable def lowerEnd (G : ℝ → ℝ) : EReal := sInf ((↑) '' {x : ℝ | 0 < G x})

/-- The upper support endpoint `β_G = sup {x ∈ ℝ : G x < 1}` in `EReal`. -/
noncomputable def upperEnd (G : ℝ → ℝ) : EReal := sSup ((↑) '' {x : ℝ | G x < 1})

/-- The domain of the inverse map at `F`: integrable cdfs `G` with `G = 0` below `α_F` and
`G = 1` from `β_F` on. -/
def IsAdmissibleCDF (F G : ℝ → ℝ) : Prop :=
  IsIntegrableCDF G ∧ (∀ x : ℝ, (x : EReal) < lowerEnd F → G x = 0) ∧
    (∀ x : ℝ, upperEnd F ≤ (x : EReal) → G x = 1)

/-- The quantile of `G` on `[0, 1]` as an `EReal`-valued function, with prescribed endpoint
values `Q(0) = a` and `Q(1) = b`. -/
noncomputable def extQuantileWith (a b : EReal) (G : ℝ → ℝ) (u : ℝ) : EReal :=
  if u ≤ 0 then a else if 1 ≤ u then b else (quantileFn G u : EReal)

/-- The quantile of `F` on `[0, 1]` with the endpoint convention `Q(0) = α_F`, `Q(1) = β_F`. -/
noncomputable def extQuantile (F : ℝ → ℝ) : ℝ → EReal :=
  extQuantileWith (lowerEnd F) (upperEnd F) F

/-! ### Law-level objects -/

/-- The quantile function `Q = F⁻¹` of a law. -/
noncomputable def quantile (μ : Measure ℝ) : ℝ → ℝ := quantileFn (cdf μ)

/-- The generalized Lorenz curve `GL(u) = ∫_0^u Q` of a law. -/
noncomputable def genLorenz (μ : Measure ℝ) : ℝ → ℝ := intQuantileFn (cdf μ)

end QuantileProcess.Core
