/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.QuantileL1.MainTheorem
import QuantileProcess.QuantileL1.BootstrapQuantile

/-!
# Theorem 3.1 without a Brownian bridge argument

The statements of Theorem 3.1 in `QuantileTheorem.lean` and `BootstrapQuantile.lean` take a
Brownian bridge `B` as an argument, and their limits are expressed through it. The paper's
Theorem 3.1 takes no bridge as given: it asserts convergence to `-qB` for a Brownian bridge `B`.
`quantileTheorem_of_brownianExists` obtains the bridge from the existence of Brownian motion
(`exists_isBrownianBridge`, from `External.brownianExists`) and bundles the three assertions, so
the statement matches the paper's:

* there is a Brownian bridge `B` on some probability space such that `φ'(B ∘ F)` is the class of
  `-qB` almost surely, and `√n (Q_n - Q) → φ'(B ∘ F)` in distribution in `L¹(0, 1)`;
* `‖√n (Q_n - Q) + q √n (F_n ∘ Q - F ∘ Q)‖_{L¹(0,1)} → 0` in probability (this assertion does not
  mention `B`, but its proof uses one);
* `d_BL(𝓛*(√n (Q_n^* - Q_n)), 𝓛(φ'(B ∘ F))) → 0` in probability, for the same `B`.
-/

namespace QuantileProcess.QuantileL1

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}

/-- **Theorem 3.1**: under Property Q, with quantile density `q`, there is a Brownian bridge `B`
such that `√n (Q_n - Q) → -qB` in distribution in `L¹(0, 1)`, the `L¹` Bahadur representation holds,
and the bootstrap quantile process converges to the same limit conditionally on the data in
probability. -/
theorem quantileTheorem_of_brownianExists (hPQ : PropertyQ μ)
    (hX : IIDSample μ P X) {q : ℝ → ℝ} (hq : IsQuantileDensity (quantile μ) q) :
    (∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (B : ℝ → Ω' → ℝ), IsBrownianBridge B P' ∧
      (∀ᵐ ω' ∂P', (derivMap (isCDF_cdf μ) hPQ.1 hq (bridgeL1 B (cdf μ) ω') : ℝ → ℝ) =ᵐ[unifP]
        fun u => -(B u ω' * q u)) ∧
      TendstoInDistribution (fun n ω => quantProcN (quantile μ) (fun i => X i ω) n) atTop
        (derivMap (isCDF_cdf μ) hPQ.1 hq ∘ bridgeL1 B (cdf μ)) (fun _ => P) P' ∧
      TendstoInMeasure P (fun n ω => dBL (bootLaw n
        (quantBootL1 (isCDF_cdf μ) hPQ.lintegral_lt_top (fun i => X i ω) n))
        (P'.map fun ω' => derivMap (isCDF_cdf μ) hPQ.1 hq (bridgeL1 B (cdf μ) ω')))
        atTop (fun _ => 0)) ∧
    TendstoInMeasure P (fun n ω => quantProcL1 (isCDF_cdf μ) hPQ.lintegral_lt_top
      (fun i => X i ω) n - derivMap (isCDF_cdf μ) hPQ.1 hq
        (empProcL1 (isCDF_cdf μ) hPQ.lintegral_lt_top (fun i => X i ω) n)) atTop (fun _ => 0) := by
  obtain ⟨Ω', _, P', _, B, hB⟩ := exists_isBrownianBridge
  exact ⟨⟨Ω', _, P', _, B, hB, coeFn_derivMap_bridgeL1 hPQ hB hq,
    tendstoInDistribution_quantProcN_bridge hPQ hX hB hq,
    tendstoInMeasure_dBL_quantBootL1 hPQ hX hB hq⟩,
    tendstoInMeasure_quantProcL1_sub_bridge hPQ hX hB hq⟩

end QuantileProcess.QuantileL1
