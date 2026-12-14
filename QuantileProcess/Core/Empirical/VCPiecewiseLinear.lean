/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.Core.Empirical.VC
import EmpiricalProcess.VC.Examples

/-!
# The piecewise-linear class is VC-subgraph

`vcPiecewiseLinear : VCPiecewiseLinear`.

The class `piecewiseLinearClass` of functions on `ℝ` that are affine on each side of a break
point, `u ↦ (a + b u) 1{u ≤ c} + (d + e u) 1{u > c}`, is VC-subgraph for the subgraphs
`{(u, s) : s ≤ g(u)}` (van de Geer 2006, *Empirical Process Theory and Applications*, §4.4,
Examples (c), p. 18).

The proof is `EmpiricalProcess.isVCClass_closedSubgraph_piecewiseLinear`
(`EmpiricalProcess/VC/Examples.lean`) of the empirical-process package `EmpiricalProcess`, whose
class `EmpiricalProcess.piecewiseLinearClass` has the same definition. There the subgraph of such
a function is written as `(H ∩ S₁) ∪ (Hᶜ ∩ S₂)` with `H = {(u, s) : u ≤ c}` and `S₁`, `S₂`
subgraphs of affine functions, and van der Vaart and Wellner (2023), *Weak Convergence and
Empirical Processes*, 2nd ed., Example 2.6.1, Lemmas 2.6.16 and 2.6.19, apply. The form of a VC
class used here is converted by `isVCClass_iff_empiricalProcess` (`Core/Empirical/VC.lean`).
-/

namespace QuantileProcess.Core

/-- `piecewiseLinearClass` is `EmpiricalProcess.piecewiseLinearClass`. -/
theorem piecewiseLinearClass_eq : piecewiseLinearClass = EmpiricalProcess.piecewiseLinearClass :=
  rfl

/-- The piecewise-linear class is VC-subgraph for the subgraphs `{(u, s) : s ≤ g(u)}`
(`EmpiricalProcess.isVCClass_closedSubgraph_piecewiseLinear`). -/
theorem isVCSubgraph_piecewiseLinear : IsVCSubgraph piecewiseLinearClass :=
  isVCClass_iff_empiricalProcess.2 EmpiricalProcess.isVCClass_closedSubgraph_piecewiseLinear

/-- **VC property of piecewise-linear functions** (van de Geer 2006, *Empirical Process Theory
and Applications*, §4.4, Examples (c), p. 18): the class `piecewiseLinearClass` is
VC-subgraph. -/
def VCPiecewiseLinear : Prop := IsVCSubgraph piecewiseLinearClass

/-- **VC property of piecewise-linear functions** (van de Geer 2006, *Empirical Process Theory
and Applications*, §4.4, Examples (c), p. 18): the class `piecewiseLinearClass` is VC-subgraph
for the subgraphs `{(u, s) : s ≤ g(u)}`. -/
theorem vcPiecewiseLinear : VCPiecewiseLinear :=
  isVCSubgraph_piecewiseLinear

end QuantileProcess.Core
