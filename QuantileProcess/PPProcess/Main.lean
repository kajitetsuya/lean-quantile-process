/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.PPProcess.Bootstrap
import QuantileProcess.QuantileL1.BridgeExists

/-!
# The main results without a Brownian bridge argument

The proofs of Theorems 1–3 use a Brownian bridge: through Bernoulli Lemma 3.4 in Theorem 3, and
through Bernoulli Theorem 3.1 in Theorem 2. None of the paper's statements mentions one. Here the
bridge is obtained from the existence of Brownian motion (`exists_isBrownianBridge`, from
`External.brownianExists`), so the statements below match the paper's.

* `absolutelyContinuousOnInterval_ppCurve_of_brownianExists`: Theorem 3.
* `sufficiency_of_brownianExists`: Theorem 2.
* `exists_tendstoInDistribution_ppProcN_iff_of_brownianExists`: Theorem 1.
-/

namespace QuantileProcess.PPProcess

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
  QuantileProcess.QuantileL1
open scoped ENNReal

variable {μX μY : Measure ℝ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ}

/-- **Theorem 3** (necessity): if the P–P process converges in distribution in `L¹(0, 1)`, then `R`
is absolutely continuous on `[0, 1]`. -/
theorem absolutelyContinuousOnInterval_ppCurve_of_brownianExists
    (hX : IIDSample μX P X) (hY : IIDSample μY P Y)
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {Z : Ω'' → L1Unit}
    (hconv : TendstoInDistribution
      (fun n ω => ppProcN μX μY (fun i => X i ω) (fun i => Y i ω) n) atTop Z (fun _ => P) P'') :
    AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1 := by
  obtain ⟨Ω', _, P', _, B, hB⟩ := exists_isBrownianBridge
  exact absolutelyContinuousOnInterval_ppCurve hX hY hB hconv

/-- **Theorem 2** (sufficiency): if `R` is absolutely continuous, there is a centered Gaussian `ν`
on `L¹(0, 1)` with `√n (R_n - R) → ν` in distribution, with the covariance of the influence function
`ψ`, and with bootstrap consistency `d_BL(𝓛*(√n (R_n^* - R_n)), ν) → 0` in probability. -/
theorem sufficiency_of_brownianExists (h : IIDPairSample μX μY P X Y)
    (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1) :
    ∃ ν : Measure L1Unit, ∃ _ : IsGaussian ν, (∀ L : StrongDual ℝ L1Unit, ∫ f, L f ∂ν = 0) ∧
      (∀ g : ℝ → ℝ, Measurable g → ∀ C : ℝ, (∀ u, |g u| ≤ C) →
        ν.map (integralMul g) =
          gaussianReal 0 (Var[fun ω => psiInt μX μY g (X 0 ω, Y 0 ω); P]).toNNReal) ∧
      TendstoInDistribution (fun n ω => ppProcN μX μY (fun i => X i ω) (fun i => Y i ω) n)
        atTop id (fun _ => P) ν ∧
      TendstoInMeasure P (fun n ω => dBL (bootLaw n fun I =>
        ppBoot μX μY (fun i => X i ω) (fun i => Y i ω) n I) ν) atTop (fun _ => 0) := by
  obtain ⟨Ω', _, P', _, B, hB⟩ := exists_isBrownianBridge
  exact sufficiency h hB hR

/-- **Theorem 1**: the P–P process converges in distribution in `L¹(0, 1)` if and only if `R` is
absolutely continuous on `[0, 1]`. -/
theorem exists_tendstoInDistribution_ppProcN_iff_of_brownianExists
    (h : IIDPairSample μX μY P X Y) :
    (∃ (Ω'' : Type) (_ : MeasurableSpace Ω'') (P'' : Measure Ω'') (_ : IsProbabilityMeasure P'')
      (Z : Ω'' → L1Unit), TendstoInDistribution
        (fun n ω => ppProcN μX μY (fun i => X i ω) (fun i => Y i ω) n) atTop Z (fun _ => P) P'') ↔
      AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1 := by
  obtain ⟨Ω', _, P', _, B, hB⟩ := exists_isBrownianBridge
  exact exists_tendstoInDistribution_ppProcN_iff h hB

end QuantileProcess.PPProcess
