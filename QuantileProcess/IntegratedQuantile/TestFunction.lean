/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Topology.Algebra.Support

/-!
# Test functions

`IsTest φ`: `φ ∈ C_c^∞(ℝ)`, a smooth function with compact support. Elements of the Alexiewicz
space `A` act on test functions as distributions: `H'` acts on `φ` by `-∫ H φ'`.
-/

namespace QuantileProcess.IntegratedQuantile

/-- A test function `φ ∈ C_c^∞(ℝ)`. -/
def IsTest (φ : ℝ → ℝ) : Prop := ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ

end QuantileProcess.IntegratedQuantile
