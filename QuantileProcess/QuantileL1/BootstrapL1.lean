/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.QuantileL1.QuantileTheorem
import QuantileProcess.Core.Bootstrap.L1

/-!
# The bootstrap empirical process in `L¹(ℝ)` (Lemma 3.2, second part)

For Efron's bootstrap with index maps `I : Fin n → Fin n` drawn uniformly, the bootstrap
empirical process is `√n (F_n^* - F_n) = n^{-1/2} ∑_{j<n} ([1(X_{I_j} ≤ ·) - F] - [1(X_j ≤ ·) - F])`.

`ae_tendsto_dBL_bootstrap_bridge_of_lintegral` (**Lemma 3.2**, second part): under (1), almost surely
the conditional laws of `√n (F_n^* - F_n)` given the data converge in the bounded-Lipschitz
distance to the law of `B ∘ F`, that is, `√n (F_n^* - F_n) → B ∘ F` conditionally on the data
almost surely. This is `banachBootstrap_l1` with the kernel `1(x ≤ ·) - F`.
-/

namespace QuantileProcess.QuantileL1

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (hPQ : PropertyQ μ)
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
  (hX : IIDSample μ P X) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
  [IsProbabilityMeasure P'] {B : ℝ → Ω' → ℝ} (hB : IsBrownianBridge B P')

include hX hB in
/-- **Lemma 3.2**, second part, under (1) alone: the bootstrap empirical process converges to
`B ∘ F` conditionally on the data, almost surely. -/
theorem ae_tendsto_dBL_bootstrap_bridge_of_lintegral
    (hPQ' : ∫⁻ x, ENNReal.ofReal √(cdf μ x * (1 - cdf μ x)) < ∞) :
    ∀ᵐ ω ∂P, Tendsto (fun n => dBL (bootLaw n fun I : Fin n → Fin n => (√(n : ℝ))⁻¹ •
      ∑ j : Fin n, (embKer (isCDF_cdf μ) hPQ' (X (I j) ω) -
        embKer (isCDF_cdf μ) hPQ' (X j ω)))
      (P'.map (bridgeL1 B (cdf μ)))) atTop (𝓝 0) := by
  have hF := isCDF_cdf μ
  have hclt := tendstoInDistribution_empProcL1_bridge_of_lintegral hX hB hPQ'
  have hZ := aemeasurable_bridgeL1 hB hF hPQ'
  have hclt' : TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ •
      ∑ i ∈ Finset.range n, (memLp_indKer hF hPQ' (X i ω)).toLp (indKer (cdf μ) (X i ω)))
      atTop id (fun _ => P) (P'.map (bridgeL1 B (cdf μ))) := by
    refine ⟨hclt.forall_aemeasurable, aemeasurable_id, ?_⟩
    have e : (⟨(P'.map (bridgeL1 B (cdf μ))).map id, inferInstance⟩ : ProbabilityMeasure L1Real) =
        ⟨P'.map (bridgeL1 B (cdf μ)), inferInstance⟩ := Subtype.ext (by simp only [Measure.map_id])
    rw [e]
    exact hclt.tendsto
  have hX0 := hX.measurable 0
  have hmean : ∀ᵐ s ∂(volume : Measure ℝ), Integrable (fun ω => indKer (cdf μ) (X 0 ω) s) P ∧
      ∫ ω, indKer (cdf μ) (X 0 ω) s ∂P = 0 := by
    refine ae_of_all _ fun s => ?_
    have hm := measurable_indKer_left (cdf μ) s
    have hint : Integrable (fun y => indKer (cdf μ) y s) (P.map (X 0)) := by
      rw [map_eq_law hX 0]; exact (memLp_indKer_left hF μ s).integrable one_le_two
    refine ⟨(integrable_map_measure hm.aestronglyMeasurable hX0.aemeasurable).mp hint, ?_⟩
    rw [← integral_map hX0.aemeasurable hm.aestronglyMeasurable, map_eq_law hX 0,
      integral_indKer_eq_zero]
  have hpg : ∫⁻ s, (∫⁻ ω, ENNReal.ofReal (indKer (cdf μ) (X 0 ω) s ^ 2) ∂P) ^ ((1 : ℝ) / 2) < ∞ := by
    refine lt_of_eq_of_lt (lintegral_congr fun s => ?_) hPQ'
    have hms : Measurable fun y : ℝ => ENNReal.ofReal (indKer (cdf μ) y s ^ 2) :=
      ((measurable_indKer_left (cdf μ) s).pow_const 2).ennreal_ofReal
    have : ∫⁻ ω, ENNReal.ofReal (indKer (cdf μ) (X 0 ω) s ^ 2) ∂P =
        ENNReal.ofReal (cdf μ s * (1 - cdf μ s)) := by
      have e2 : ∫⁻ y, ENNReal.ofReal (indKer (cdf μ) y s ^ 2) ∂(P.map (X 0)) =
          ∫⁻ y, ENNReal.ofReal (indKer (cdf μ) y s ^ 2) ∂μ := by rw [map_eq_law hX 0]
      rw [← lintegral_indKer_sq μ s, ← e2, lintegral_map hms hX0]
    rw [this, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (hF.nonneg s)
      (by linarith [hF.le_one s])) (by norm_num), ← Real.sqrt_eq_rpow]
  exact banachBootstrap_l1 P volume X hX (indKer (cdf μ))
    (measurable_indKer_uncurry (cdf μ) hF.measurable) (memLp_indKer hF hPQ') hmean hpg
    (P'.map (bridgeL1 B (cdf μ))) hclt'

include hX hB in
/-- **Lemma 3.2**, second part: the bootstrap empirical process converges to `B ∘ F`
conditionally on the data, almost surely. -/
theorem ae_tendsto_dBL_bootstrap_bridge :
    ∀ᵐ ω ∂P, Tendsto (fun n => dBL (bootLaw n fun I : Fin n → Fin n => (√(n : ℝ))⁻¹ •
      ∑ j : Fin n, (embKer (isCDF_cdf μ) hPQ.lintegral_lt_top (X (I j) ω) -
        embKer (isCDF_cdf μ) hPQ.lintegral_lt_top (X j ω)))
      (P'.map (bridgeL1 B (cdf μ)))) atTop (𝓝 0) :=
  ae_tendsto_dBL_bootstrap_bridge_of_lintegral hX hB hPQ.lintegral_lt_top

end QuantileProcess.QuantileL1
