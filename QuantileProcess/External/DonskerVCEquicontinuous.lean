/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.Core.Empirical.VC

/-!
# External: asymptotic equicontinuity of VC classes (van der Vaart–Wellner 2023, Thm 2.6.8)
-/

namespace QuantileProcess.External

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal NNReal

/-- **Asymptotic equicontinuity of a VC-subgraph class with square-integrable envelope.**

Source: van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed.,
Thm 2.6.8, p. 207 (PDF p. 223): a pointwise separable, `P`-pre-Gaussian VC-class of functions
with envelope `F` such that `P*(F > x) = o(x⁻²)` is `P`-Donsker; the proof on the same page notes
that under `P F² < ∞` the theorem follows from Thm 2.5.2 and pre-Gaussianity is automatic (the
proof of Thm 2.5.2, pp. 192–194, gives the `L²` form of the equicontinuity directly). Being
`P`-Donsker is equivalent to total boundedness of `(𝓕, ρ_P)` and the asymptotic equicontinuity
condition (2.1.8) (Cor. 2.3.12, (i) ⇔ (ii), p. 178, PDF p. 194; display (2.1.8), p. 139,
PDF p. 155):
`lim_{δ ↓ 0} limsup_n P*(sup_{ρ_P(f - g) < δ} |𝔾_n(f - g)| > x) = 0` for every `x > 0`.

The statement below is that conclusion, for a class `𝓕` of measurable functions on `ℝ` and an
i.i.d. sequence `X_i` with law `P ∘ X₀⁻¹`.
* VC-class: the strict subgraphs `{(u, s) : s < f(u)}` form a VC class (p. 206).
* Envelope: a measurable `F ≥ |f|` with `E F(X₀)² < ∞`; this implies `P*(F > x) = o(x⁻²)`.
* Pointwise separability (§2.3.3, foot of p. 179 to p. 180): a countable `𝓖 ⊆ 𝓕` such that every `f ∈ 𝓕` is the
  `L²`-limit of a sequence in `𝓖` that also converges at every point (so the exceptional null
  sets of the source are empty).
* Conclusion: for `x > 0` and `η > 0` there is `δ > 0` with, for all large `n`,
  `P(∃ f, g ∈ 𝓕, ‖f - g‖_{L²} < δ, |𝔾_n(f - g)| > x) ≤ η`. Here `P` of an arbitrary set is its
  outer measure, as `P*` in the source; the `L²` seminorm is at least `ρ_P`, so the event is
  smaller than that of (2.1.8). On a general `Ω` the outer probability is at most that on the
  coordinate space of the source, since the sample `(X_i)` has the product law there. -/
def DonskerVCEquicontinuous : Prop :=
  ∀ 𝓕 : Set (ℝ → ℝ), IsVCClass (subgraphLT '' 𝓕) → (∀ f ∈ 𝓕, Measurable f) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (μ : Measure ℝ) (X : ℕ → Ω → ℝ), IIDSample μ P X →
      (∃ F : ℝ → ℝ, Measurable F ∧ (∀ f ∈ 𝓕, ∀ u, |f u| ≤ F u) ∧
        MemLp (fun ω => F (X 0 ω)) 2 P) →
      (∃ 𝓖 ⊆ 𝓕, 𝓖.Countable ∧ ∀ f ∈ 𝓕, ∃ g : ℕ → ℝ → ℝ, (∀ m, g m ∈ 𝓖) ∧
        Tendsto (fun m => ∫ ω, (g m (X 0 ω) - f (X 0 ω)) ^ 2 ∂P) atTop (𝓝 0) ∧
        ∀ u, Tendsto (fun m => g m u) atTop (𝓝 (f u))) →
      ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
        P {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, ∫ ω', (f (X 0 ω') - g (X 0 ω')) ^ 2 ∂P < δ ^ 2 ∧
          x < |classEmpProc P X n (f - g) ω|} ≤ η

end QuantileProcess.External
