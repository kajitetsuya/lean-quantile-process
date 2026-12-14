/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.BootstrapIntegral
import QuantileProcess.Core.Efficiency.Defs
import QuantileProcess.Core.Contiguity.LeCamThird

/-!
# Efficiency: the generalized Lorenz curve as a parameter

The local experiments, regularity and efficiency (`BddScore`, `tilt`, `pathLaw`,
`DiffAlongTilts`, `adjNormSq`, `IsRegular`, `IsEfficient`, `AsympNormalOn`) are defined in
`Core/Efficiency/Defs`, on the sample spaces `Fin n → ℝ` with laws `sampleLaw μ n = μ^⊗n`; the
canonical i.i.d. sequence `canonP μ` is in `Core/Empirical/Sample`.

* `genLorenzL1 G`: `J_u G⁻¹ = (u ↦ ∫_0^u G⁻¹)` as an element of `L¹(0, 1)` (`0` if not
  integrable);
* `genLorenzC R`: the generalized Lorenz curve of a law with a quantile function integrable on
  `(0, 1)`, as an element of `C([0, 1])` (`0` otherwise).
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

open Classical in
/-- `J_u G⁻¹` in `L¹(0, 1)` (`0` if `u ↦ ∫_0^u G⁻¹` is not in `L¹(0, 1)`). -/
noncomputable def genLorenzL1 (G : ℝ → ℝ) : Lp ℝ 1 unifP :=
  if h : MemLp (intQuantileFn G) 1 unifP then h.toLp _ else 0

open Classical in
/-- The generalized Lorenz curve `GL_R ∈ C([0, 1])` of a law `R` whose quantile function is
integrable on `(0, 1)` (`0` otherwise). -/
noncomputable def genLorenzC (R : Measure ℝ) : C(unitInterval, ℝ) :=
  if IsIntegrableCDF (cdf R) then intQuantileFnC (cdf R) else 0

/-- The coordinates of the canonical sequence have law `μ`. -/
theorem map_coord_canonP (μ : Measure ℝ) [IsProbabilityMeasure μ] (i : ℕ) :
    (canonP μ).map (fun ω => ω i) = μ :=
  (iidSample_canonP μ).map_eq_of i

end QuantileProcess.IntegratedQuantile
