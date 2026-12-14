/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.Core.Bootstrap.Defs
import QuantileProcess.Core.Empirical.Sample
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# External: the bootstrap of normalized sums in a separable Banach space (Giné–Zinn 1990)
-/

namespace QuantileProcess.External

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal NNReal

/-- **Bootstrap of normalized sums in a separable Banach space.**

Giné and Zinn (1990), *Ann. Probab.* 18, Remark 2.5 (p. 860), the Banach-space corollary of
their Theorem 2.4 (p. 857); it can also be derived from van der Vaart and Wellner (2023), *Weak
Convergence and Empirical Processes*, 2nd ed., Thm 3.7.2, (i) ⇒ (iii) (p. 494), through an
isometric embedding of `B` into `ℓ^∞(ℕ)` and a McShane extension. It is proved as
`banachBootstrap` (`External/Discharge/BanachBootstrap.lean`) from
`EmpiricalProcess.ae_tendsto_dBL_banachBootLaw`.

Let `B` be a separable Banach space and `ψ : ℝ → B` Borel with `E‖ψ(X₁)‖² < ∞` and Bochner mean `E
ψ(X₁) = 0`. If `S_n = n^{-1/2} ∑_{i<n} ψ(X_i)` converges in distribution to `ν` (tight, as is every
Borel probability measure on a Polish space), then, almost surely, the conditional laws of `S_n^* =
n^{-1/2} ∑_{j<n} (ψ(X_{I_j}) - ψ(X_j)) = n^{-1/2} ∑_i (M_{ni} - 1) ψ(X_i)` converge to `ν` in
`d_BL`. Standard facts added to the cited ones: conditional laws of Efron's bootstrap are the finite
mixtures `bootLaw`, so the bootstrap expectations are measurable (`measurable_integral_unifLaw`),
and almost-sure weak convergence of these laws is `d_BL → 0` (Giné and Zinn 1990, (3.2), p. 861).
The limit `ν` in the statement is forced to be the Gaussian limit `G_X` of the source: its
one-dimensional marginals `ν ∘ L⁻¹`, `L ∈ B*`, are the centered normal laws given by the scalar
central limit theorem for `L(ψ(X_i))`, and on a separable Banach space these marginals determine the
law. The statement is for an i.i.d. sequence `X_i` on a general probability space `Ω`, whereas Giné
and Zinn work on the coordinate space `P^ℕ`; the statement depends only on the joint law of the
sample, which is the product law, so it transfers from the coordinate space.

The `L¹` case, `B = L¹(μ)` with `ψ(x) = k(x, ·)` for a jointly measurable kernel `k` satisfying
the pregaussian condition `∫ (E k(X₁, s)²)^{1/2} dμ(s) < ∞`, is proved as `banachBootstrap_l1`
(`Core/Bootstrap/L1.lean`). The general statement gives the bootstrap of the integrated quantile
process in `A(0, 1)` and in the uniform norm. -/
def BanachBootstrap : Prop :=
  ∀ {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure ℝ)
    (X : ℕ → Ω → ℝ), IIDSample μ P X →
    ∀ ψ : ℝ → B, Measurable ψ → MemLp (fun ω => ψ (X 0 ω)) 2 P → ∫ ω, ψ (X 0 ω) ∂P = 0 →
    ∀ (ν : Measure B) [IsProbabilityMeasure ν],
      TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, ψ (X i ω))
        atTop id (fun _ => P) ν →
      ∀ᵐ ω ∂P, Tendsto (fun n => dBL (bootLaw n fun I =>
        (√(n : ℝ))⁻¹ • ∑ j : Fin n, (ψ (X (I j) ω) - ψ (X j ω))) ν) atTop (𝓝 0)

end QuantileProcess.External
