/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.Core.Bootstrap.L1
import QuantileProcess.Core.CLT.L1Pregaussian
import QuantileProcess.Core.CLT.SecondMoment
import QuantileProcess.Core.Delta.ConditionalDelta
import QuantileProcess.Core.Efficiency.Defs
import QuantileProcess.Core.Spaces.Defs
import QuantileProcess.Core.Spaces.Primitive
import QuantileProcess.External.Discharge.BanachBootstrap
import QuantileProcess.IntegratedQuantile.AlexiewiczNotL1
import QuantileProcess.IntegratedQuantile.BootstrapIntegral
import QuantileProcess.IntegratedQuantile.BootstrapMovingBase
import QuantileProcess.IntegratedQuantile.BootstrapPathwise
import QuantileProcess.IntegratedQuantile.BootstrapRemainder
import QuantileProcess.IntegratedQuantile.BootstrapRemarks
import QuantileProcess.IntegratedQuantile.BootstrapUniform
import QuantileProcess.IntegratedQuantile.ConvolutionTilt
import QuantileProcess.IntegratedQuantile.Derivative
import QuantileProcess.IntegratedQuantile.Duality
import QuantileProcess.IntegratedQuantile.EfficiencyAL
import QuantileProcess.IntegratedQuantile.EfficiencyAlexKernel
import QuantileProcess.IntegratedQuantile.EfficiencyConvolution
import QuantileProcess.IntegratedQuantile.EfficiencyGiniLorenz
import QuantileProcess.IntegratedQuantile.EfficiencyIntegral
import QuantileProcess.IntegratedQuantile.EfficiencyLAN
import QuantileProcess.IntegratedQuantile.EfficiencyUniform
import QuantileProcess.IntegratedQuantile.EfficiencyUniformConvolution
import QuantileProcess.IntegratedQuantile.EfficiencyWAL
import QuantileProcess.IntegratedQuantile.EfficiencyWIntegral
import QuantileProcess.IntegratedQuantile.EfficiencyWReg
import QuantileProcess.IntegratedQuantile.EmpiricalCLT
import QuantileProcess.IntegratedQuantile.EmpiricalCe
import QuantileProcess.IntegratedQuantile.EmpiricalPrimitive
import QuantileProcess.IntegratedQuantile.EmpiricalTight
import QuantileProcess.IntegratedQuantile.EndpointNondegen
import QuantileProcess.IntegratedQuantile.InverseMap
import QuantileProcess.IntegratedQuantile.InverseMapDelta
import QuantileProcess.IntegratedQuantile.Kernel
import QuantileProcess.IntegratedQuantile.LimitsKernel
import QuantileProcess.IntegratedQuantile.LimitsUniform
import QuantileProcess.IntegratedQuantile.LorenzBoot
import QuantileProcess.IntegratedQuantile.LorenzBootUniform
import QuantileProcess.IntegratedQuantile.LorenzEfficiency
import QuantileProcess.IntegratedQuantile.LorenzGini
import QuantileProcess.IntegratedQuantile.LorenzGiniExpansion
import QuantileProcess.IntegratedQuantile.LorenzGiniForm
import QuantileProcess.IntegratedQuantile.LorenzJoint
import QuantileProcess.IntegratedQuantile.LorenzJointRep
import QuantileProcess.IntegratedQuantile.LorenzJointUnique
import QuantileProcess.IntegratedQuantile.LorenzKernel
import QuantileProcess.IntegratedQuantile.LorenzL1
import QuantileProcess.IntegratedQuantile.LorenzSlow
import QuantileProcess.IntegratedQuantile.LorenzUniform
import QuantileProcess.IntegratedQuantile.LorenzUniformLimit
import QuantileProcess.IntegratedQuantile.ParetoStableLimit
import QuantileProcess.IntegratedQuantile.ParetoStableProperties
import QuantileProcess.IntegratedQuantile.QuantileCLT
import QuantileProcess.IntegratedQuantile.TailsAlexLinear
import QuantileProcess.IntegratedQuantile.TailsAlexiewicz
import QuantileProcess.IntegratedQuantile.TailsBeta
import QuantileProcess.IntegratedQuantile.TailsConditions
import QuantileProcess.IntegratedQuantile.TailsDecomp
import QuantileProcess.IntegratedQuantile.TailsEndpoint
import QuantileProcess.IntegratedQuantile.TailsExact
import QuantileProcess.IntegratedQuantile.TailsFiniteMean
import QuantileProcess.IntegratedQuantile.TailsKMoment
import QuantileProcess.IntegratedQuantile.TailsL1
import QuantileProcess.IntegratedQuantile.TailsL1Linear
import QuantileProcess.IntegratedQuantile.TailsLimitKernel
import QuantileProcess.IntegratedQuantile.TailsLinearBound
import QuantileProcess.IntegratedQuantile.TailsRemainderBound
import QuantileProcess.IntegratedQuantile.TailsRemarks
import QuantileProcess.IntegratedQuantile.TailsSignSums
import QuantileProcess.IntegratedQuantile.TailsStrict
import QuantileProcess.IntegratedQuantile.TailsTwoSampleSwap
import QuantileProcess.IntegratedQuantile.TailsTwoSampleVar
import QuantileProcess.IntegratedQuantile.UniformExact
import QuantileProcess.IntegratedQuantile.UniformNecessity

/-!
# The Integrated Quantile Process under Heavy Tails

Brendan K. Beare and Tetsuya Kaji, arXiv:2612.17959. Numbers refer to version 1 of
the paper on arXiv.

Entry point for readers: each result of the paper with a one-line statement, the Lean
declarations that formalize it, and its status. This file contains no declarations; it
imports every module that declares a cited name.

Status: *verified* means proved with no hypotheses beyond the paper's; *partial* means
some claims are proved and the rest are listed as open. The literature results the paper
cites are proved in this package or imported from the empirical-process package
`EmpiricalProcess` (see `QuantileProcess/External/REGISTRY.md`), so the type of every
declaration below names no literature hypothesis.

Numbered results of the paper: 35 verified.

## Numbered results

| Result | Statement | Status |
| --- | --- | --- |
| Section 2.1 | The primitive JG̃ of the modified distribution function lies in C_e, vanishes at −∞, equals minus the mean at +∞ and determines G; C_e is closed; the integrated quantile function is continuous on [0, 1] | verified |
| Lemma 2.1 (lem:domain), (2.2) | Domain of the integrated quantile function; W_n ∈ L¹(0,1) for every n if and only if (W), and then W_n and U_n are Borel random elements | verified |
| Lemma 2.2 (lem:tight-sums) | Tight normalized sums with any centering c give E ξ² < ∞ | verified |
| Theorem 2.3 (thm:empirical) | With E\|X\| < ∞, J𝔽_n is tight in C_e if and only if E X² < ∞; then J𝔽_n converges in distribution in C_e to a centered Gaussian Z, and Z(α_F) = 0 almost surely | verified |
| Lemma 2.4 (lem:decomposition), (2.4)–(2.6) | Exact decomposition of GL_G − GL_F into a linear part and a nonnegative remainder ρ, with ∫₀¹ ρ = ½ ∫ (G − F)² | verified |
| Lemma 2.5 (lem:linear), (2.7)–(2.10) | Norms of φ_x and ψ_x in L¹(0,1) and A(0,1); E\|K(X)\| ≤ E X₋ + ∫_0^∞ F̄²; ∫_0^1 ψ_x = K(x) − E K(X) under (W) | verified |
| Proposition 2.6 (prop:process-decomposition), (2.12)–(2.15) | W_n = S_n + R_n with R_n ≥ 0 and ‖R_n‖_A = ‖R_n‖₁; the endpoint identity (2.14); E‖R_n‖₁ = (2√n)⁻¹ ∫ F F̄ ≤ E\|X\|/(2√n) | verified |
| Lemma 3.1 (lem:tail-estimates), (3.1), (3.2) | E K(X₊)² = 2 ∫_0^∞ K F̄², and the tail rates under (R3) | verified |
| Lemma 3.2 (lem:K-moment) | E K(X)² < ∞ if and only if (L) and (R3), and then (W) holds | verified |
| Proposition 3.3 (prop:conditions), (3.3), (3.4) | (R1) ⇒ (R2) ⇒ (R3) strictly, with the β-family; every law in the family satisfies (W) and has an infinite mean | verified |
| Lemma 3.4 (lem:remainder), (3.5), (3.6) | The common remainder bound for F_n and F_n^*; the remainder is negligible under (W) and (R3) | verified |
| Lemma 3.5 (lem:limit-kernel), (3.8) | Every weak subsequential limit is centered Gaussian with covariance kernel κ | verified |
| Lemma 3.6 (lem:linear-process) | S_n converges weakly in A(0,1) under (L) and (R3), and in L¹(0,1) under (L) and (R2); proved within the proofs of Theorems 3.8 and 3.9 | verified |
| Lemma 3.7 (lem:two-sample), (3.10) | Under (W) and E K(X)² = ∞, no deterministic centering makes U_n(1) tight | verified |
| Theorem 3.8 (thm:alexiewicz), (3.14) | Under (W), weak convergence and tightness of W_n in A(0,1) and tightness of U_n(1) are each equivalent to E K(X)² < ∞; then U_n(1) ⇝ N(0, Var K(X)), with positive variance unless X is almost surely constant | verified |
| Theorem 3.9 (thm:l1) | Under (W), weak convergence and tightness of W_n in L¹(0,1) are each equivalent to (L) and (R2) | verified |
| Corollary 3.10 (cor:finite-mean) | With a finite mean, the process limits in L¹(0,1) and A(0,1), tightness of U_n(1) and E X₋² < ∞ are equivalent | verified |
| Proposition 4.1 (prop:duality), (4.2) | Integrated distribution/quantile duality, with the maximizers | verified |
| Theorem 4.2 (thm:inverse), (4.4) | Uniform Hadamard differentiability of the inverse map, with the derivative (4.4) and its bound | verified |
| Theorem 4.3 (thm:uniform), (4.6) | With E\|X\| < ∞, weak convergence and tightness of W_n in C_0([0,1]) are each equivalent to E X² < ∞ and Q continuous on (0,1); the limit −Z∘Q and its covariance | verified |
| Lemma 5.1 (lem:banach-bootstrap) | Bootstrap of normalized sums in a separable Banach space | verified |
| Theorem 5.2 (thm:bootstrap-integral) | Bootstrap consistency in L¹(0,1) under (L) and (R2), and in A(0,1) under E K(X)² < ∞ | verified |
| Theorem 5.3 (thm:bootstrap-uniform) | Bootstrap consistency in C_0([0,1]) under E X² < ∞ and Q continuous on (0,1) | verified |
| Theorem 6.1 (thm:lorenz), (6.2), (6.3), (6.5) | The Lorenz process in L¹(0,1) and A(0,1) | verified |
| Theorem 6.1 (thm:lorenz) | The Lorenz process in the uniform norm | verified |
| Theorem 6.1 (thm:lorenz), (6.4) | Bootstrap of the Lorenz process | verified |
| Proposition 6.2 (prop:slow), (6.9) | Lorenz limits at rates slower than √n | verified |
| Section 6.2, (6.10) | The Pareto example, 1 < α < 2 | verified |
| Corollary 6.3 (cor:gini), (6.11), (6.12) | The Gini coefficient at the √n rate and at slower rates, and its bootstrap | verified |
| Section 7.1 | Bounded tilts, differentiability along tilts, regularity and efficiency; local asymptotic normality along tilts | verified |
| Lemma 7.1 (lem:al-efficient), (7.2), (7.3) | Efficiency from asymptotic linearity, with the derivative (7.3) along the paths t → 0 | verified |
| Theorem 7.2 (thm:efficiency), (7.3)–(7.5) | Bounds, the exact identity and the derivative along bounded tilts under (W) | verified |
| Theorem 7.2 (thm:efficiency) (i), (ii) | Efficiency in A(0,1) and L¹(0,1), including laws with an infinite mean | verified |
| Theorem 7.2 (thm:efficiency) (iii) | Efficiency in the uniform norm | verified |
| Corollary 7.3 (cor:lorenz-efficiency) | Efficiency of the empirical Lorenz curve and of the Gini coefficient | verified |

-/

/-!
### Section 2.1: verified

The primitive JG̃ of the modified distribution function lies in C_e, vanishes at −∞, equals minus the mean at +∞ and determines G; C_e is closed; the integrated quantile function is continuous on [0, 1]

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `Core.prim` | none |
| `Core.prim_bot` | none |
| `Core.prim_top` | none |
| `Core.prim_coe` | none |
| `Core.eq_of_prim_eq` | none |
| `Core.intCdf_eq_prim` | none |
| `IntegratedQuantile.continuousOn_intQuantileFn` | none |
| `Core.isClosed_Ce` | none |
| `Core.hIdx` | none |

-/

/-!
### Lemma 2.1 (lem:domain), (2.2): verified

Domain of the integrated quantile function; W_n ∈ L¹(0,1) for every n if and only if (W), and then W_n and U_n are Borel random elements

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `IntegratedQuantile.integrableOn_intQuantileFn_cdf_iff` | none |
| `IntegratedQuantile.lintegral_quantile_neg_cdf_eq_top` | none |
| `IntegratedQuantile.not_integrableOn_quantile_cdf` | none |
| `IntegratedQuantile.integrableOn_quantile_cdf` | none |
| `IntegratedQuantile.lintegral_one_sub_mul_abs_quantile_cdf` | none |
| `IntegratedQuantile.integrableOn_iqProc_iff` | none |
| `IntegratedQuantile.iqProcL1` | none |
| `IntegratedQuantile.measurable_iqProcL1` | none |
| `IntegratedQuantile.primL1_iqProcL1_apply` | none |
| `IntegratedQuantile.measurable_primL1_iqProcL1` | none |

-/

/-!
### Lemma 2.2 (lem:tight-sums): verified

Tight normalized sums with any centering c give E ξ² < ∞

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `IntegratedQuantile.memLp_two_of_isTightMeasureSet_center` | none |
| `Core.memLp_two_of_isTightMeasureSet` | none |

-/

/-!
### Theorem 2.3 (thm:empirical): verified

With E|X| < ∞, J𝔽_n is tight in C_e if and only if E X² < ∞; then J𝔽_n converges in distribution in C_e to a centered Gaussian Z, and Z(α_F) = 0 almost surely

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `IntegratedQuantile.memLp_two_of_isTightMeasureSet_empPrim` | none |
| `IntegratedQuantile.memLp_two_of_isTightMeasureSet_empPrimCe` | none |
| `IntegratedQuantile.isTightMeasureSet_empPrimCe_iff` | none |
| `IntegratedQuantile.empirical_clt_lowerEnd` | none |
| `IntegratedQuantile.empirical_clt_Ce_lowerEnd` | none |
| `IntegratedQuantile.memLp_two_of_tendstoInDistribution` | none |
| `IntegratedQuantile.tendstoInDistribution_of_memLp_two` | none |
| `IntegratedQuantile.empirical_clt_iff` | none |
| `IntegratedQuantile.empirical_clt_Ce` | none |
| `IntegratedQuantile.empPrim_eq_integral` | none |
| `IntegratedQuantile.measurable_empPrim` | none |
| `IntegratedQuantile.empPrimCe` | none |

-/

/-!
### Lemma 2.4 (lem:decomposition), (2.4)–(2.6): verified

Exact decomposition of GL_G − GL_F into a linear part and a nonnegative remainder ρ, with ∫₀¹ ρ = ½ ∫ (G − F)²

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `IntegratedQuantile.pathwise_decomposition` | none |
| `IntegratedQuantile.lintegral_pathwise_remainder` | none |
| `IntegratedQuantile.remainderKernel_le` | none |
| `IntegratedQuantile.iqProc_decomposition` | none |
| `IntegratedQuantile.remainderProc_nonneg` | none |
| `IntegratedQuantile.lintegral_remainderProc` | none |
| `IntegratedQuantile.integrable_empProc_sq` | none |
| `IntegratedQuantile.integrableOn_remainderProc` | none |

-/

/-!
### Lemma 2.5 (lem:linear), (2.7)–(2.10): verified

Norms of φ_x and ψ_x in L¹(0,1) and A(0,1); E|K(X)| ≤ E X₋ + ∫_0^∞ F̄²; ∫_0^1 ψ_x = K(x) − E K(X) under (W)

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `IntegratedQuantile.lintegral_intSurvivalFn_pos_eq` | none |
| `IntegratedQuantile.lintegral_abs_intSurvivalFn_le` | none |
| `IntegratedQuantile.integral_abs_intSurvivalFn_le` | none |
| `IntegratedQuantile.integral_psiL_eq_intSurvivalFn` | none |
| `IntegratedQuantile.psiL1_props` | none |
| `IntegratedQuantile.phiL_nonneg_iff` | none |
| `IntegratedQuantile.memLp_phiL` | none |
| `IntegratedQuantile.integral_abs_phiL_sub` | none |
| `IntegratedQuantile.meanL_eq_integral` | none |
| `IntegratedQuantile.neg_integral_finiteCdf_sub` | none |
| `IntegratedQuantile.norm_primL1_phiL` | none |
| `IntegratedQuantile.norm_primL1_phiL_sub` | none |
| `IntegratedQuantile.norm_primL1_psiL1_le` | none |

-/

/-!
### Proposition 2.6 (prop:process-decomposition), (2.12)–(2.15): verified

W_n = S_n + R_n with R_n ≥ 0 and ‖R_n‖_A = ‖R_n‖₁; the endpoint identity (2.14); E‖R_n‖₁ = (2√n)⁻¹ ∫ F F̄ ≤ E|X|/(2√n)

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `IntegratedQuantile.lintegral_lintegral_remainderProc` | none |
| `IntegratedQuantile.lintegral_norm_remainderProc` | none |
| `IntegratedQuantile.lintegral_norm_remainderProc_le` | none |
| `IntegratedQuantile.integral_norm_remainderProc_le` | none |
| `IntegratedQuantile.linear_part_eq` | none |
| `IntegratedQuantile.integrable_psiL_and_integral_eq_zero` | none |
| `IntegratedQuantile.integral_iqProc` | none |
| `IntegratedQuantile.integrable_intSurvivalFn` | none |

-/

/-!
### Lemma 3.1 (lem:tail-estimates), (3.1), (3.2): verified

E K(X₊)² = 2 ∫_0^∞ K F̄², and the tail rates under (R3)

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `IntegratedQuantile.k_square` | none |
| `IntegratedQuantile.three_halves` | none |

-/

/-!
### Lemma 3.2 (lem:K-moment): verified

E K(X)² < ∞ if and only if (L) and (R3), and then (W) holds

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `IntegratedQuantile.memLp_intSurvivalFn_iff` | none |
| `IntegratedQuantile.condW_of_memLp_intSurvivalFn` | none |

-/

/-!
### Proposition 3.3 (prop:conditions), (3.3), (3.4): verified

(R1) ⇒ (R2) ⇒ (R3) strictly, with the β-family; every law in the family satisfies (W) and has an infinite mean

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `IntegratedQuantile.TailsStrict.condW_lawB` | none |
| `IntegratedQuantile.TailsStrict.lawB_family` | none |
| `IntegratedQuantile.condC1_imp_condC2` | none |
| `IntegratedQuantile.condC2_imp_condC3` | none |
| `IntegratedQuantile.condC3_imp_condC4` | none |
| `IntegratedQuantile.exists_condC2_not_condC1` | none |
| `IntegratedQuantile.exists_condC3_not_condC2` | none |
| `IntegratedQuantile.exists_condC4_not_condC3` | none |
| `IntegratedQuantile.condC1_lawB_iff_gt` | none |
| `IntegratedQuantile.condC2_lawB_iff_gt` | none |
| `IntegratedQuantile.condC3_lawB_iff_gt` | none |

-/

/-!
### Lemma 3.4 (lem:remainder), (3.5), (3.6): verified

The common remainder bound for F_n and F_n^*; the remainder is negligible under (W) and (R3)

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `IntegratedQuantile.integral_remainderProc_eq` | none |
| `IntegratedQuantile.measure_remainder_gt_tail_le` | none |
| `IntegratedQuantile.integral_bootMean_ite_tail_le` | none |
| `IntegratedQuantile.tendsto_bootMean_remainder_of_C3` | none |
| `IntegratedQuantile.norm_primL1_iqProcL1_sub_linL1` | none |
| `IntegratedQuantile.tendstoInMeasure_primL1_iqProcL1_sub_linL1_of_C3` | none |
| `IntegratedQuantile.tendstoInMeasure_iqProcL1_sub_linL1_of_C3` | none |

-/

/-!
### Lemma 3.5 (lem:limit-kernel), (3.8): verified

Every weak subsequential limit is centered Gaussian with covariance kernel κ

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `IntegratedQuantile.limit_kernel_l1_subseq` | none |
| `IntegratedQuantile.limit_kernel_alex_subseq` | none |
| `IntegratedQuantile.integrable_limKernel` | none |

-/

/-!
### Lemma 3.6 (lem:linear-process): verified

S_n converges weakly in A(0,1) under (L) and (R3), and in L¹(0,1) under (L) and (R2); proved within the proofs of Theorems 3.8 and 3.9

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `Core.l1PregaussianCLT` | none |
| `IntegratedQuantile.lintegral_sqrt_psiL_lt_top` | none |
| `IntegratedQuantile.primitive_l1` | none |
| `IntegratedQuantile.primitive_alexiewicz` | none |

-/

/-!
### Lemma 3.7 (lem:two-sample), (3.10): verified

Under (W) and E K(X)² = ∞, no deterministic centering makes U_n(1) tight

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `IntegratedQuantile.two_sample` | none |
| `IntegratedQuantile.not_isTightMeasureSet_of_not_memLp` | none |
| `IntegratedQuantile.measureReal_twoSample_ge` | none |
| `IntegratedQuantile.tendsto_measureReal_condVar_le` | none |
| `IntegratedQuantile.sign_sum_card` | none |
| `IntegratedQuantile.paley_zygmund` | none |

-/

/-!
### Theorem 3.8 (thm:alexiewicz), (3.14): verified

Under (W), weak convergence and tightness of W_n in A(0,1) and tightness of U_n(1) are each equivalent to E K(X)² < ∞; then U_n(1) ⇝ N(0, Var K(X)), with positive variance unless X is almost surely constant

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `IntegratedQuantile.alexiewicz_exact` | none |
| `IntegratedQuantile.alexiewicz_exact_limit` | none |
| `IntegratedQuantile.alexiewicz_exact_limit_kernel` | none |
| `IntegratedQuantile.limit_kernel_alex` | none |
| `IntegratedQuantile.primitive_alexiewicz` | none |
| `IntegratedQuantile.memLp_intSurvivalFn_of_isTightMeasureSet_primL1` | none |
| `IntegratedQuantile.variance_intSurvivalFn_pos_iff` | none |
| `IntegratedQuantile.endpoint_limit` | none |
| `IntegratedQuantile.endpoint_limit_nondegenerate` | none |
| `IntegratedQuantile.intSurvivalFn_strictMonoOn` | none |
| `IntegratedQuantile.ae_coe_le_upperEnd` | none |
| `IntegratedQuantile.gaussianReal_variance_intSurvivalFn_ne_dirac` | none |
| `IntegratedQuantile.alexiewicz_exact_limit_nondegenerate` | none |

-/

/-!
### Theorem 3.9 (thm:l1): verified

Under (W), weak convergence and tightness of W_n in L¹(0,1) are each equivalent to (L) and (R2)

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `IntegratedQuantile.l1_exact` | none |
| `IntegratedQuantile.primitive_l1` | none |
| `IntegratedQuantile.primitive_l1_kernel` | none |
| `IntegratedQuantile.limit_kernel_l1` | none |
| `IntegratedQuantile.IsKernelLawL1.unique` | none |
| `IntegratedQuantile.leftSecondMoment_condC2_of_isTightMeasureSet` | none |

-/

/-!
### Corollary 3.10 (cor:finite-mean): verified

With a finite mean, the process limits in L¹(0,1) and A(0,1), tightness of U_n(1) and E X₋² < ∞ are equivalent

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `IntegratedQuantile.finite_mean_exact_of_l1` | none |
| `IntegratedQuantile.finite_mean_exact_limits_of_l1` | none |
| `IntegratedQuantile.endpoint_limit` | none |
| `IntegratedQuantile.finite_mean_exact` | none |
| `IntegratedQuantile.finite_mean_exact_limits` | none |
| `IntegratedQuantile.finite_mean_exact_limits_kernel` | none |
| `IntegratedQuantile.memLp_intSurvivalFn_of_isTightMeasureSet` | none |
| `IntegratedQuantile.tails_nonneg` | none |

-/

/-!
### Proposition 4.1 (prop:duality), (4.2): verified

Integrated distribution/quantile duality, with the maximizers

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `IntegratedQuantile.integratedDuality` | none |
| `IntegratedQuantile.IntegratedDuality` | none |

-/

/-!
### Theorem 4.2 (thm:inverse), (4.4): verified

Uniform Hadamard differentiability of the inverse map, with the derivative (4.4) and its bound

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `IntegratedQuantile.uniformHadamardDiffAt_inverse` | none |
| `IntegratedQuantile.hadamard_inverse_moving` | none |
| `IntegratedQuantile.hadamardDiffAt_inverse` | none |
| `IntegratedQuantile.hadamard_inverse` | none |
| `IntegratedQuantile.invDeriv` | none |
| `IntegratedQuantile.norm_invDeriv_le` | none |

-/

/-!
### Theorem 4.3 (thm:uniform), (4.6): verified

With E|X| < ∞, weak convergence and tightness of W_n in C_0([0,1]) are each equivalent to E X² < ∞ and Q continuous on (0,1); the limit −Z∘Q and its covariance

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `IntegratedQuantile.uniform_exact` | none |
| `IntegratedQuantile.uniform_exact_limit` | none |
| `IntegratedQuantile.quantile_clt` | none |
| `IntegratedQuantile.quantile_necessity` | none |
| `IntegratedQuantile.minQ` | none |
| `IntegratedQuantile.quantProcL1` | none |
| `IntegratedQuantile.primL1_quantProcL1` | none |
| `IntegratedQuantile.hIdx_extQuantile_eq_minQ` | none |
| `IntegratedQuantile.ae_eval_zero_of_tendstoInDistribution` | none |
| `IntegratedQuantile.uniform_exact_cov` | none |
| `IntegratedQuantile.uniform_exact_quantProcL1` | none |
| `IntegratedQuantile.uniform_exact_limit_cov` | none |

-/

/-!
### Lemma 5.1 (lem:banach-bootstrap): verified

Bootstrap of normalized sums in a separable Banach space

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `External.banachBootstrap` | none |
| `Core.banachBootstrap_l1` | none |

-/

/-!
### Theorem 5.2 (thm:bootstrap-integral): verified

Bootstrap consistency in L¹(0,1) under (L) and (R2), and in A(0,1) under E K(X)² < ∞

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `IntegratedQuantile.bootstrap_integral_l1` | none |
| `IntegratedQuantile.bootstrap_integral_alexiewicz` | none |
| `IntegratedQuantile.tendsto_bootMean_remainder` | none |

-/

/-!
### Theorem 5.3 (thm:bootstrap-uniform): verified

Bootstrap consistency in C_0([0,1]) under E X² < ∞ and Q continuous on (0,1)

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `IntegratedQuantile.bootstrap_uniform` | none |
| `IntegratedQuantile.measurable_bootIqProcC` | none |
| `Core.condDeltaMethodAS` | none |

-/

/-!
### Theorem 6.1 (thm:lorenz), (6.2), (6.3), (6.5): verified

The Lorenz process in L¹(0,1) and A(0,1)

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `IntegratedQuantile.lorenz_exact_integral` | none |
| `IntegratedQuantile.lorenz_exact_integral_of_forall_nonneg` | none |
| `IntegratedQuantile.lorenz_limit_l1` | none |
| `IntegratedQuantile.IsLorenzLawL1.unique` | none |
| `IntegratedQuantile.lorenz_l1_clt` | none |
| `IntegratedQuantile.IsLorenzLawL1.cov_kernel` | none |
| `IntegratedQuantile.IsLorenzLawA.cov_eval` | none |
| `IntegratedQuantile.IsLorenzLawL1.eq_of_cov` | none |
| `IntegratedQuantile.IsLorenzLawA.eq_of_cov` | none |
| `IntegratedQuantile.IsLorenzLawA.unique` | none |
| `IntegratedQuantile.lorenz_limit_l1_kernel` | none |
| `IntegratedQuantile.lorenz_limit_alex_kernel` | none |
| `IntegratedQuantile.lorenz_joint_l1` | none |
| `IntegratedQuantile.lorenz_joint_l1_image` | none |
| `IntegratedQuantile.lorenz_joint_l1_unique` | none |
| `IntegratedQuantile.jointRepMap` | none |
| `IntegratedQuantile.jointRepMap_empPrimCe` | none |
| `IntegratedQuantile.lorenz_joint_l1_rep` | none |
| `IntegratedQuantile.lorenz_joint_l1_rep_var` | none |
| `IntegratedQuantile.lorenz_joint_l1_rep_clt` | none |
| `IntegratedQuantile.empirical_clt_Ce` | none |

-/

/-!
### Theorem 6.1 (thm:lorenz): verified

The Lorenz process in the uniform norm

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `IntegratedQuantile.lorenz_exact_uniform` | none |
| `IntegratedQuantile.lorenz_exact_uniform_limit` | none |
| `IntegratedQuantile.lorenz_exact_uniform_limit_cov` | none |
| `IntegratedQuantile.lorenz_uniform_necessity` | none |
| `IntegratedQuantile.lorenz_uniform_of_tendsto` | none |
| `IntegratedQuantile.lorenz_uniform_limit_endpoints` | none |

-/

/-!
### Theorem 6.1 (thm:lorenz), (6.4): verified

Bootstrap of the Lorenz process

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `IntegratedQuantile.lorenz_bootstrap_l1` | none |
| `IntegratedQuantile.lorenz_bootstrap_alex` | none |
| `IntegratedQuantile.lorenz_bootstrap_uniform` | none |

-/

/-!
### Proposition 6.2 (prop:slow), (6.9): verified

Lorenz limits at rates slower than √n

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `IntegratedQuantile.lorenzSlow_tendsto_L1` | none |
| `IntegratedQuantile.lorenzSlow_tendsto_A` | none |
| `IntegratedQuantile.lorenzSlow_not_unifAsympTight` | none |
| `IntegratedQuantile.lorenzSlow_of_nonneg` | none |

-/

/-!
### Section 6.2, (6.10): verified

The Pareto example, 1 < α < 2

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `IntegratedQuantile.lorenzSlow_pareto` | none |
| `IntegratedQuantile.paretoStableCLT` | none |
| `IntegratedQuantile.lorenzSlow_pareto_of_paretoStableCLT` | none |
| `IntegratedQuantile.lorenzSlow_pareto_stable_properties` | none |
| `IntegratedQuantile.gini_of_paretoTail` | none |
| `IntegratedQuantile.quantile_of_paretoTail` | none |
| `IntegratedQuantile.lorenz_of_paretoTail` | none |
| `IntegratedQuantile.not_memLp_two_of_paretoTail` | none |

-/

/-!
### Corollary 6.3 (cor:gini), (6.11), (6.12): verified

The Gini coefficient at the √n rate and at slower rates, and its bootstrap

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `IntegratedQuantile.gini_limit` | none |
| `IntegratedQuantile.gini_tight_iff` | none |
| `IntegratedQuantile.gini_tight_iff_of_forall_nonneg` | none |
| `IntegratedQuantile.gini_bootstrap` | none |
| `IntegratedQuantile.giniInfl_eq_of_nonneg` | none |
| `IntegratedQuantile.integral_intSurvivalFn_eq_mean_mul` | none |
| `IntegratedQuantile.giniInfl` | none |
| `IntegratedQuantile.gini_expansion` | none |
| `IntegratedQuantile.gini_law` | none |
| `IntegratedQuantile.lorenzSlow_gini` | none |

-/

/-!
### Section 7.1: verified

Bounded tilts, differentiability along tilts, regularity and efficiency; local asymptotic normality along tilts

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `Core.IsEfficient` | none |
| `Core.BddScore` | none |
| `Core.tilt` | none |
| `Core.pathLaw` | none |
| `Core.DiffAlongTilts` | none |
| `Core.IsRegular` | none |
| `IntegratedQuantile.tiltDQM` | none |
| `IntegratedQuantile.lan_expansion` | none |
| `IntegratedQuantile.contiguous` | none |

-/

/-!
### Lemma 7.1 (lem:al-efficient), (7.2), (7.3): verified

Efficiency from asymptotic linearity, with the derivative (7.3) along the paths t → 0

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `IntegratedQuantile.asympLin_regular_efficient` | none |
| `Core.DiffAlongTilts` | none |
| `Core.IsEfficient` | none |
| `IntegratedQuantile.asympLin_diffAlongTilts` | none |
| `IntegratedQuantile.tendsto_tilt_of_pos` | none |
| `IntegratedQuantile.tendsto_tilt_of_sq_bound` | none |
| `Core.tendsto_tiltPaths_of_pos` | none |
| `IntegratedQuantile.convolution_banach` | none |

-/

/-!
### Theorem 7.2 (thm:efficiency), (7.3)–(7.5): verified

Bounds, the exact identity and the derivative along bounded tilts under (W)

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `IntegratedQuantile.wIntegral_integral_tiltH_sq_le` | none |
| `IntegratedQuantile.wIntegral_norm_genLorenzL1_tilt_sub` | none |
| `IntegratedQuantile.wIntegral_exists_diffAlongTilts_iff` | none |
| `IntegratedQuantile.wIntegral_tendsto_genLorenzL1_tilt` | none |
| `IntegratedQuantile.tendsto_tilt_of_pos` | none |
| `IntegratedQuantile.tendsto_primL1_genLorenzL1_tilt` | none |

-/

/-!
### Theorem 7.2 (thm:efficiency) (i), (ii): verified

Efficiency in A(0,1) and L¹(0,1), including laws with an infinite mean

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `IntegratedQuantile.efficiency_integral_W` | none |
| `IntegratedQuantile.efficiency_integral_reg` | none |
| `IntegratedQuantile.efficiency_alex_W` | none |
| `IntegratedQuantile.efficiency_alex_W_kernel` | none |
| `IntegratedQuantile.efficiency_integral_W_convolution` | none |
| `IntegratedQuantile.efficiency_alex_W_convolution` | none |

-/

/-!
### Theorem 7.2 (thm:efficiency) (iii): verified

Efficiency in the uniform norm

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `IntegratedQuantile.efficiency_uniform_reg` | none |
| `IntegratedQuantile.efficiency_uniform_reg_tilt` | none |
| `IntegratedQuantile.tendsto_genLorenzC_tilt` | none |
| `IntegratedQuantile.hadamardDiffAt_inverse` | none |

-/

/-!
### Corollary 7.3 (cor:lorenz-efficiency): verified

Efficiency of the empirical Lorenz curve and of the Gini coefficient

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `IntegratedQuantile.tendsto_mean_tilt` | none |
| `IntegratedQuantile.tendsto_inv_smul_quotient` | none |
| `IntegratedQuantile.lorenz_efficient_l1` | none |
| `IntegratedQuantile.lorenz_efficient_alex` | none |
| `IntegratedQuantile.uniform_psi_endpoints` | none |
| `IntegratedQuantile.empGini_regular_efficient` | none |
| `IntegratedQuantile.giniEst_eq_empGini` | none |
| `IntegratedQuantile.giniCoef_eq_gini` | none |
| `IntegratedQuantile.giniGrad_eq_giniInfl` | none |
| `IntegratedQuantile.lorenz_efficient_unif` | none |
| `IntegratedQuantile.lorenz_efficient_unif_ell` | none |
| `IntegratedQuantile.lorenz_no_regular_of_not_memLp` | none |
| `IntegratedQuantile.lorenz_not_regular_l1` | none |
| `IntegratedQuantile.lorenz_not_regular_alex` | none |
| `IntegratedQuantile.lorenz_not_regular_unif` | none |
| `IntegratedQuantile.gini_not_regular_gini` | none |

-/
