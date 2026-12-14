/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.Core.Empirical.KSMoment
import QuantileProcess.Core.Empirical.Sample
import QuantileProcess.Core.Spaces.Defs
import QuantileProcess.PPProcess.Bootstrap
import QuantileProcess.PPProcess.Composition
import QuantileProcess.PPProcess.Covariance
import QuantileProcess.PPProcess.Defs
import QuantileProcess.PPProcess.IntroClaims
import QuantileProcess.PPProcess.LimitIdent
import QuantileProcess.PPProcess.LimitMain
import QuantileProcess.PPProcess.LimitPair
import QuantileProcess.PPProcess.Main
import QuantileProcess.PPProcess.Necessity
import QuantileProcess.PPProcess.PlotQuantile
import QuantileProcess.PPProcess.SecondMoment
import QuantileProcess.PPProcess.Sufficiency
import QuantileProcess.PPProcess.TwoBoot
import QuantileProcess.PPProcess.TwoMain
import QuantileProcess.PPProcess.TwoNecessity
import QuantileProcess.PPProcess.TwoSample

/-!
# Convergence in Distribution of the P–P Process in L¹[0,1]

Brendan K. Beare and Tetsuya Kaji, *Stat* 15 (2026), e70177, doi:10.1002/sta4.70177. Theorem
numbers and pages refer to the published version.

Entry point for readers: each result of the paper with a one-line statement, the Lean
declarations that formalize it, and its status. This file contains no declarations; it
imports every module that declares a cited name.

Status: *verified* means proved with no hypotheses beyond the paper's; *partial* means
some claims are proved and the rest are listed as open. The literature results the paper
cites are proved in this package or imported from the empirical-process package
`EmpiricalProcess` (see `QuantileProcess/External/REGISTRY.md`), so the type of every
declaration below names no literature hypothesis.

Results: 11 verified, 2 out of scope. Passages that describe other work, or proof devices that the formalization
replaces, are out of scope and are not listed.

## Summary

| Result | Statement | Status |
| --- | --- | --- |
| Definitions (p. 1) | The P–P curve R = F∘Q and the P–P plot R_n = F_n∘Q_n, with their endpoint limits, and the P–P process √n(R_n − R) as an element of L¹[0,1]. | verified |
| Theorem 1 (main) (p. 1) | √n(R_n − R) converges in distribution in L¹[0,1] if and only if R is absolutely continuous. | verified |
| Introduction (p. 2) | The limit is B₁∘R − r B₂, where (B₁, B₂) are the margins of a tied-down Brownian sheet with intensity a copula C of (X, Y); its law does not depend on the copula or the sheet. | verified |
| Introduction (p. 2) | R can be absolutely continuous although F and G are discontinuous; with a different F, R is not absolutely continuous. | verified |
| Introduction (p. 2) | Every sample path u ↦ b₁(R(u)) − r(u) b₂(u) with b₁, b₂ continuous is integrable on (0,1). | verified |
| Lemma 1 (p. 3) | The composition map (A, B) ↦ B∘A is Hadamard differentiable into L¹[0,1] at (I, B), for B absolutely continuous with density b, tangentially to C[0,1] × C[0,1], with derivative (α, β) ↦ β + b α. | verified |
| Theorem 2 (sufficiency) (p. 3) | If R is absolutely continuous, √n(R_n − R) converges in distribution in L¹[0,1] to a centered Gaussian limit, and the bootstrap is consistent (d_BL, in probability). | verified |
| Lemma 2 (p. 6) | The left limit of R is the quantile function of F(Y_i), and F∘Q_n is the empirical quantile function of F(Y_1), …, F(Y_n). | verified |
| Lemma 3 (p. 6) | The second moments of √n‖R_n − R‖₁ are bounded uniformly in n; in particular the sequence is uniformly integrable. | verified |
| Theorem 3 (necessity) (p. 6) | If √n(R_n − R) converges in distribution in L¹[0,1], then R is absolutely continuous. | verified |
| Section 4 (p. 8) | Theorems 1–3 for two independent samples of sizes m(n) and n with n/(m(n)+n) → ρ ∈ [0,1). | verified |

-/

/-!
### Definitions (p. 1): verified

The P–P curve R = F∘Q and the P–P plot R_n = F_n∘Q_n, with their endpoint limits, and the P–P process √n(R_n − R) as an element of L¹[0,1].

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `PPProcess.ppCurve` | none |
| `PPProcess.ppPlot` | none |
| `PPProcess.endExt` | none |
| `PPProcess.monotone_ppCurve` | none |
| `PPProcess.monotone_ppPlot` | none |
| `PPProcess.ppProcN` | none |
| `Core.L1Unit` | none |
| `PPProcess.coeFn_ppProcN` | none |

-/

/-!
### Theorem 1 (main) (p. 1): conditional

√n(R_n − R) converges in distribution in L¹[0,1] if and only if R is absolutely continuous.

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `PPProcess.exists_tendstoInDistribution_ppProcN_iff_of_brownianExists` | none |
| `PPProcess.exists_tendstoInDistribution_ppProcN_iff` | none |
| `PPProcess.IIDPairSample` | none |

-/

/-!
### Introduction (p. 2): conditional

The limit is B₁∘R − r B₂, where (B₁, B₂) are the margins of a tied-down Brownian sheet with intensity a copula C of (X, Y); its law does not depend on the copula or the sheet.

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `PPProcess.tendstoInDistribution_ppProcN_sheet` | none |
| `External.IsCopula` | none |
| `PPProcess.limitL1` | none |
| `PPProcess.map_limitL1_sheet_eq` | none |
| `PPProcess.exists_tendstoInDistribution_ppProcN_sheet` | none |
| `PPProcess.map_limitL1_eq` | none |
| `PPProcess.tendstoInMeasure_dBL_ppBoot_sheet` | none |

-/

/-!
### Introduction (p. 2): verified

R can be absolutely continuous although F and G are discontinuous; with a different F, R is not absolutely continuous.

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `PPProcess.ac_without_continuity` | none |
| `PPProcess.exG` | none |
| `PPProcess.ppCurve` | none |
| `PPProcess.exF` | none |

-/

/-!
### Introduction (p. 2): verified

Every sample path u ↦ b₁(R(u)) − r(u) b₂(u) with b₁, b₂ continuous is integrable on (0,1).

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `PPProcess.integrableOn_limitPath` | none |
| `PPProcess.integrableOn_limitPath_bridge` | none |

-/

/-!
### Lemma 1 (p. 3): verified

The composition map (A, B) ↦ B∘A is Hadamard differentiable into L¹[0,1] at (I, B), for B absolutely continuous with density b, tangentially to C[0,1] × C[0,1], with derivative (α, β) ↦ β + b α.

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `PPProcess.tendsto_lintegral_comp_perturbation` | none |
| `PPProcess.tendsto_lintegral_density_quotient` | none |

-/

/-!
### Theorem 2 (sufficiency) (p. 3): conditional

If R is absolutely continuous, √n(R_n − R) converges in distribution in L¹[0,1] to a centered Gaussian limit, and the bootstrap is consistent (d_BL, in probability).

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `PPProcess.sufficiency_of_brownianExists` | none |
| `PPProcess.sufficiency` | none |
| `PPProcess.ppProcN` | none |
| `PPProcess.map_integralMul_eq_gaussianReal` | none |
| `PPProcess.tendstoInMeasure_dBL_ppBoot` | none |
| `PPProcess.IIDPairSample` | none |

-/

/-!
### Lemma 2 (p. 6): verified

The left limit of R is the quantile function of F(Y_i), and F∘Q_n is the empirical quantile function of F(Y_1), …, F(Y_n).

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `PPProcess.quantile_map_eq_leftLim` | none |
| `PPProcess.quantile_map_ae_eq` | none |
| `PPProcess.empQuantile_comp` | none |

-/

/-!
### Lemma 3 (p. 6): verified

The second moments of √n‖R_n − R‖₁ are bounded uniformly in n; in particular the sequence is uniformly integrable.

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `PPProcess.lintegral_sq_ppProcN_le` | none |
| `Core.ksSqBound` | none |
| `PPProcess.ofReal_setNorm_ppProcN_le` | none |

-/

/-!
### Theorem 3 (necessity) (p. 6): conditional

If √n(R_n − R) converges in distribution in L¹[0,1], then R is absolutely continuous.

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `PPProcess.absolutelyContinuousOnInterval_ppCurve_of_brownianExists` | none |
| `PPProcess.absolutelyContinuousOnInterval_ppCurve` | none |
| `PPProcess.ppCurve` | none |
| `PPProcess.ppProcN` | none |
| `Core.L1Unit` | none |

-/

/-!
### Section 4 (p. 8): conditional

Theorems 1–3 for two independent samples of sizes m(n) and n with n/(m(n)+n) → ρ ∈ [0,1).

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `PPProcess.ppPlot2` | none |
| `PPProcess.ppProc2` | none |
| `PPProcess.sufficiency2` | none |
| `PPProcess.limitL1` | none |
| `PPProcess.isLimitPair_prod` | none |
| `PPProcess.ppBoot2` | none |
| `PPProcess.sufficiency2_of_brownianExists` | none |
| `PPProcess.absolutelyContinuousOnInterval_ppCurve2_of_ratio` | none |
| `Core.IIDSample` | none |
| `PPProcess.absolutelyContinuousOnInterval_ppCurve2_of_brownianExists` | none |
| `PPProcess.lintegral_sq_ppProc2_le` | none |
| `PPProcess.exists_tendstoInDistribution_ppProc2_iff` | none |
| `PPProcess.exists_tendstoInDistribution_ppProc2_iff_of_brownianExists` | none |

-/
