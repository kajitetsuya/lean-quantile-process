/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Le Cam's third lemma: statement

`LeCamThird`, proved as `leCamThird` (`Core/Contiguity/LeCamThird.lean`).
-/

namespace QuantileProcess.Core

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- **Le Cam's third lemma** (van der Vaart and Wellner 2023, Thm 3.11.7, p. 552), for laws
`Q_n ≪ P_n` given by densities `L_n = dQ_n/dP_n` and a separable metric space `𝔻` with its Borel
σ-algebra: if `Q_n ◁ P_n` and `(X_n, L_n) ⇝ μ` under `P_n`, then `L(B) = E 1_B(X) V`, with
`(X, V) ~ μ`, is a probability measure and `X_n ⇝ L` under `Q_n`. (For Borel maps into a
separable space, weak convergence in the sense of Hoffmann-Jørgensen is convergence in
distribution.)

This statement is proved as `leCamThird` (`Core/Contiguity/LeCamThird.lean`), from
`EmpiricalProcess.Contiguous.leCam_third`. -/
def LeCamThird : Prop :=
  ∀ {𝔻 : Type} [PseudoMetricSpace 𝔻] [SecondCountableTopology 𝔻] [MeasurableSpace 𝔻]
    [BorelSpace 𝔻] {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] (Pn Qn : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (Pn n)] [∀ n, IsProbabilityMeasure (Qn n)]
    (Ln : ∀ n, Ω n → ℝ), (∀ n, Measurable (Ln n)) → (∀ n ω, 0 ≤ Ln n ω) →
    (∀ n, Qn n = (Pn n).withDensity fun ω => ENNReal.ofReal (Ln n ω)) →
    (∀ A : ∀ n, Set (Ω n), (∀ n, MeasurableSet (A n)) →
      Tendsto (fun n => Pn n (A n)) atTop (𝓝 0) → Tendsto (fun n => Qn n (A n)) atTop (𝓝 0)) →
    ∀ (X : ∀ n, Ω n → 𝔻), (∀ n, Measurable (X n)) →
    ∀ (μ : Measure (𝔻 × ℝ)) [IsProbabilityMeasure μ],
      TendstoInDistribution (fun n ω => (X n ω, Ln n ω)) atTop id Pn μ →
      ∃ L : Measure 𝔻, ∃ _ : IsProbabilityMeasure L,
        (∀ s, MeasurableSet s → L s = ∫⁻ p, s.indicator 1 p.1 * ENNReal.ofReal p.2 ∂μ) ∧
        TendstoInDistribution X atTop id Qn L

end QuantileProcess.Core
