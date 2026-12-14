/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.EfficiencyConvolution
import QuantileProcess.IntegratedQuantile.TailsLimitKernel

/-!
# The regular limit of `GL_n` in `A(0, 1)`, identified by its kernel

`efficiency_alex_W` gives the regular limit `ν` of the generalized Lorenz estimator `GL_n` in
`A(0, 1)` (represented by primitives in `C([0, 1])`), under `E K(X)² < ∞` and with no finite mean,
only as a centered Gaussian measure concentrated on `C₀([0, 1])`. `efficiency_alex_W_kernel` adds
its marginals, `ν ∘ b⁻¹ = N(0, E[b(Jψ_X)²])` for every continuous linear `b` on `C([0, 1])`, and
the kernel identification `IsKernelLawA P ν`: `ν` is the centered Gaussian law with covariance
kernel `κ(u, v) = Cov(X ∧ Q(u), X ∧ Q(v))`, which determines it (`IsKernelLawA.eq_of_cov`).

The hypothesis is that of `efficiency_alex_W` (`E K(X)² < ∞`). The proof repeats its
construction of `ν` on the canonical i.i.d. sequence; the kernel comes from `limit_kernel_alex` and
the marginals from `asympLin_map_dual`, applied to the central limit theorem for
`n^{-1/2} ∑ Jψ_{X_i}`. -/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core QuantileProcess.External
open scoped ENNReal

/-- **Efficiency in `A(0, 1)` with the limit identified.** Under `E K(X)² < ∞`, with no finite
mean, `GL_n` is efficient for `GL_P` in `A(0, 1)`, regular with a centered Gaussian limit `ν`
concentrated on `C₀([0, 1])` whose marginals are `ν ∘ b⁻¹ = N(0, E[b(Jψ_X)²])` and which is the
law with covariance kernel `κ` (`IsKernelLawA`), and asymptotically linear in `L¹(0, 1)` with
influence function `ψ_x = psiL1 P x`. -/
theorem efficiency_alex_W_kernel
    (P : Measure ℝ) [IsProbabilityMeasure P] (hK : MemLp (fun x => intSurvivalFn (cdf P) x) 2 P) :
    IsEfficient P (fun R => primL1 (genLorenzL1 (cdf R)))
      (fun n x => primL1 (genLorenzL1 (empCdf (finSeq x) n))) ∧
    (∃ ν : Measure C(unitInterval, ℝ), ∃ _ : IsGaussian ν, (∀ᵐ g ∂ν, g 0 = 0) ∧
      IsRegular P (fun R => primL1 (genLorenzL1 (cdf R)))
        (fun n x => primL1 (genLorenzL1 (empCdf (finSeq x) n))) ν ∧
      (∀ b : StrongDual ℝ C(unitInterval, ℝ), ν.map b = gaussianReal 0
        (∫ x, b (primL1 (psiL1 P x)) ^ 2 ∂P).toNNReal) ∧
      IsKernelLawA P ν) ∧
    ∀ ε > 0, Tendsto (fun n : ℕ => sampleLaw P n {x | ε ≤
      ‖√(n : ℝ) • (genLorenzL1 (empCdf (finSeq x) n) - genLorenzL1 (cdf P)) -
        (√(n : ℝ))⁻¹ • ∑ i, psiL1 P (x i)‖})
      atTop (𝓝 0) := by
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  have hW : CondW P := condW_of_memLp_intSurvivalFn_id hK
  have hcan := iidSample_canonP P
  have hKQ : MemLp (fun ω : ℕ → ℝ => intSurvivalFn (cdf P) (ω 0)) 2 (canonP P) := by
    have h1 : MemLp (fun x => intSurvivalFn (cdf P) x) 2 ((canonP P).map fun ω => ω 0) := by
      rw [map_coord_canonP]
      exact hK
    exact (memLp_map_measure_iff
      (isCDF_cdf P).continuous_intSurvivalFn.aestronglyMeasurable
      (hcan.measurable 0).aemeasurable).mp h1
  obtain ⟨hiff, -, ν, hG, -, hzero, hconv, -, -⟩ := primitive_alexiewicz hcan hKQ
  have hC3 := (hiff.mp hKQ).2
  have hD := tendstoInMeasure_iqProcL1_sub_linL1_of_C3 hcan hW hC3
  have hDA : TendstoInMeasure (canonP P) (fun n (ω : ℕ → ℝ) =>
      primL1 (iqProcL1 P (fun i => ω i) n) - primL1 (linL1 P (fun i => ω i) n))
      atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm] at hD ⊢
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hD ε hε)
      (fun n => bot_le) (fun n => measure_mono fun ω hω => ?_)
    simp only [mem_ofPred_eq, sub_zero] at hω ⊢
    rw [← map_sub] at hω
    exact hω.trans (norm_primL1_apply_le _)
  have hlinA : TendstoInDistribution (fun n (ω : ℕ → ℝ) =>
      primL1 (linL1 P (fun i => ω i) n)) atTop id (fun _ => canonP P) ν :=
    tendstoInDistribution_of_sub_tendstoInMeasure hconv hDA fun n =>
      (primL1.continuous.measurable.comp (measurable_linL1 hcan.measurable hW n)).aemeasurable
  have hi := wIntegral_al_of_canon hW hD
  have hii := wIntegral_clt_of_canon primL1 hW ν hlinA
  have hA := wIntegral_alex_of_L1 P hK hi ν hii
  have hker : IsKernelLawA P ν := limit_kernel_alex hcan hW hKQ hconv
  obtain ⟨hψm, hψ2, hψ0⟩ := primL1_psiL1_props hK
  have hmarg : ∀ b : StrongDual ℝ C(unitInterval, ℝ), ν.map b = gaussianReal 0
      (∫ x, b (primL1 (psiL1 P x)) ^ 2 ∂P).toNNReal := fun b =>
    asympLin_map_dual (P := P) (ψ := fun x => primL1 (psiL1 P x)) hψm hψ2 hψ0 ν hii b
  exact ⟨hA.2, ⟨ν, hG, hzero, hA.1, hmarg, hker⟩, hi⟩

end QuantileProcess.IntegratedQuantile
