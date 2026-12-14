/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.Core.Spaces.Defs
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Separability of `L¹(ℝ)` and `L¹(0, 1)`

`Lp.SecondCountableTopology` needs `Fact (p ≠ ∞)`; registering it for `p = 1` makes `L1Real`
and `L1Unit` second countable, hence their Borel σ-algebras are compatible with addition and
scalar multiplication.
-/

namespace QuantileProcess.Core

open MeasureTheory
open scoped ENNReal

example : SecondCountableTopology L1Real := inferInstance
example : SecondCountableTopology L1Unit := inferInstance
example : MeasurableAdd₂ L1Real := inferInstance

end QuantileProcess.Core
