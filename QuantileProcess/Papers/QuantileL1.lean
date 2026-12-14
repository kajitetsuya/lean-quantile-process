/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.Core.Empirical.L1Distance
import QuantileProcess.QuantileL1.BootstrapL1
import QuantileProcess.QuantileL1.BootstrapQuantile
import QuantileProcess.QuantileL1.BridgeExists
import QuantileProcess.QuantileL1.BridgeIntegral
import QuantileProcess.QuantileL1.Defs
import QuantileProcess.QuantileL1.DerivativeBound
import QuantileProcess.QuantileL1.GeneralizedInverse
import QuantileProcess.QuantileL1.Hadamard
import QuantileProcess.QuantileL1.Hoeffding
import QuantileProcess.QuantileL1.HoeffdingA2
import QuantileProcess.QuantileL1.IntroClaims
import QuantileProcess.QuantileL1.IntroCorollaries
import QuantileProcess.QuantileL1.LowerBound
import QuantileProcess.QuantileL1.MainTheorem
import QuantileProcess.QuantileL1.Necessity
import QuantileProcess.QuantileL1.Parzen
import QuantileProcess.QuantileL1.ParzenProcess
import QuantileProcess.QuantileL1.PerturbationFormula
import QuantileProcess.QuantileL1.QuantileCLT
import QuantileProcess.QuantileL1.QuantileMap
import QuantileProcess.QuantileL1.QuantileTheorem
import QuantileProcess.QuantileL1.Theorem31

/-!
# A Necessary and Sufficient Condition for Convergence in Distribution of the Quantile Process in L¹(0,1)

Brendan K. Beare and Tetsuya Kaji, *Bernoulli*, forthcoming, doi:10.3150/26-BEJ2003. The
preprint arXiv:2502.01254 is titled “Necessary and Sufficient Conditions for Convergence in
Distribution of Quantile and P-P Processes in L¹(0,1)”. Theorem numbers and pages refer to the
journal version.

Entry point for readers: each result of the paper with a one-line statement, the Lean
declarations that formalize it, and its status. This file contains no declarations; it
imports every module that declares a cited name.

Status: *verified* means proved with no hypotheses beyond the paper's; *partial* means
some claims are proved and the rest are listed as open. The literature results the paper
cites are proved in this package or imported from the empirical-process package
`EmpiricalProcess` (see `QuantileProcess/External/REGISTRY.md`), so the type of every
declaration below names no literature hypothesis.

Results: 17 verified, 2 partial.

## Summary

| Result | Statement | Status |
| --- | --- | --- |
| Property Q (p. 1, (1)) | Q is locally absolutely continuous on (0,1) and ∫₀¹ √(u(1−u)) dQ(u) < ∞; it implies condition (1), ∫ √(F(1−F)) < ∞. | verified |
| Introduction: Bernoulli counterexample (p. 2) | A Bernoulli law satisfies (1), but its quantile function is not locally absolutely continuous and √n(Q_n − Q) does not converge in distribution in L¹(0,1). | verified |
| Introduction (p. 2) | ∫₀¹ \|Q_n − Q\| = ∫ \|F_n − F\|; more generally ∫₀¹ \|G⁻¹ − H⁻¹\| = ∫ \|G − H\| for any two cdfs. | verified |
| Introduction (p. 2) | Under (1), √n ∫₀¹ \|Q_n − Q\| converges in distribution to ‖B∘F‖₁. | verified |
| Introduction: Hoeffding moment comparisons (p. 1) | Condition (1) implies ∫₀¹ Q² < ∞, and ∫₀¹ Q² [log(1+\|Q\|)]^(1+δ) < ∞ for some δ > 0 implies (1). | verified |
| Introduction: Parzen estimator, display (4) (p. 3) | The two identities (4) for the Parzen (linearly interpolated) quantile estimator Q̌_n, and their consequence for √n(Q̌_n − Q) when Q ∈ L²(0,1). | partial |
| Theorem 2.1 (p. 5) | The inverse map is Hadamard differentiable into L¹(0,1) at a cdf F whose quantile function is locally absolutely continuous with density q, along integrable perturbations, with derivative h ↦ −(h∘Q) q. | verified |
| Lemma 2.1 (p. 5) | For integrable Borel h, (h∘Q) q ∈ L¹(0,1) and ‖(h∘Q) q‖₁ ≤ ‖h‖₁. | verified |
| Lemma 2.2 (p. 5) | The difference G⁻¹(u) − F⁻¹(u) of two quantile functions as an integral against dQ. | verified |
| Lemma 2.3 (p. 6) | An L¹ bound, by ∫ \|h₁ − h₂\|, on the difference of two perturbation integrands. | verified |
| Lemma 3.1 (p. 15) | For a Brownian bridge B, ∫₀¹ \|B\| dQ < ∞ almost surely if and only if ∫₀¹ √(u(1−u)) dQ(u) < ∞. | verified |
| Theorem 3.1 (p. 15) | Under Property Q, √n(Q_n − Q) converges in distribution in L¹(0,1) to −qB, the L¹ Bahadur representation holds, and the bootstrap quantile process is consistent (d_BL, in probability). | verified |
| Lemma 3.2 (p. 15) | Under (1), √n(F_n − F) converges in distribution in L¹(ℝ) to B∘F, and the bootstrap empirical process converges to the same limit conditionally on the data, almost surely. | verified |
| Theorem 3.2 (p. 16) | If √n(Q_n − Q) converges in distribution in L¹(0,1), then Property Q holds; with Theorem 3.1, Property Q is necessary and sufficient. | verified |
| Lemma 3.3 (p. 16) | Two results of del Barrio, Giné and Matrán (1999) on √n‖F_n − F‖₁: (i) stochastic boundedness forces (1); (ii) convergence of its second moment. | partial |
| Lemma 3.4 (p. 16) | Under (1), for 0 ≤ a ≤ b ≤ 1, E ∫ 1(a < F < b) \|B∘F\| ≤ liminf_n E √n ∫_a^b \|Q_n − Q\|. | verified |
| Lemma A.1 (p. 19) | Properties of the generalized inverse of a cdf: G(x) ≥ u iff G⁻¹(u) ≤ x, G(G⁻¹(u)) = u on the range of G, and G⁻¹(G(x)) = x under continuity of G⁻¹. | verified |
| Lemma A.2 (p. 19) | Lebesgue–Stieltjes integration against dQ, with dQ[a,b) = Q(b) − Q(a). | verified |
| Lemma A.3 (p. 19) | F(Q(u)) = u for dQ-almost every u. | verified |

-/

/-!
### Property Q (p. 1, (1)): verified

Q is locally absolutely continuous on (0,1) and ∫₀¹ √(u(1−u)) dQ(u) < ∞; it implies condition (1), ∫ √(F(1−F)) < ∞.

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `QuantileL1.PropertyQ` | none |
| `QuantileL1.PropertyQ.lintegral_lt_top` | none |

-/

/-!
### Introduction: Bernoulli counterexample (p. 2): conditional

A Bernoulli law satisfies (1), but its quantile function is not locally absolutely continuous and √n(Q_n − Q) does not converge in distribution in L¹(0,1).

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `QuantileL1.bernoulli_lintegral_lt_top` | none |
| `QuantileL1.bernoulli_not_locallyAbsCont` | none |
| `QuantileL1.bernoulli_not_tendstoInDistribution` | none |
| `Core.l1DistTightNecessity` | none |
| `Core.l1DistSecondMoment` | none |
| `QuantileL1.not_tendstoInDistribution_of_not_continuousOn` | none |

-/

/-!
### Introduction (p. 2): verified

∫₀¹ |Q_n − Q| = ∫ |F_n − F|; more generally ∫₀¹ |G⁻¹ − H⁻¹| = ∫ |G − H| for any two cdfs.

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `QuantileL1.lintegral_empQuantile_sub_eq` | none |
| `QuantileL1.lintegral_quantileFn_sub_eq` | none |

-/

/-!
### Introduction (p. 2): verified

Under (1), √n ∫₀¹ |Q_n − Q| converges in distribution to ‖B∘F‖₁.

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `QuantileL1.tendstoInDistribution_sqrt_lintegral_quantile_sub` | none |
| `QuantileL1.toReal_sqrt_lintegral_quantile_sub_eq_norm` | none |

-/

/-!
### Introduction: Hoeffding moment comparisons (p. 1): verified

Condition (1) implies ∫₀¹ Q² < ∞, and ∫₀¹ Q² [log(1+|Q|)]^(1+δ) < ∞ for some δ > 0 implies (1).

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `QuantileL1.lintegral_sq_quantileFn_lt_top` | none |
| `QuantileL1.memLp_two_quantileFn` | none |
| `QuantileL1.lintegral_sdWeight_lt_top_of_log_moment` | none |

-/

/-!
### Introduction: Parzen estimator, display (4) (p. 3): partial

The two identities (4) for the Parzen (linearly interpolated) quantile estimator Q̌_n, and their consequence for √n(Q̌_n − Q) when Q ∈ L²(0,1).

Not formalized: the remark, stated in the paper without proof, that √n ∫₀¹ (Q̌_n − Q) does not converge in distribution when Q ∉ L²(0,1).

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `QuantileL1.integral_abs_parzen_sub` | none |
| `QuantileL1.integral_parzen_sub_quantile` | none |
| `QuantileL1.ordStat_eq_sup'` | none |
| `QuantileL1.ordStat_one_eq_inf'` | none |
| `QuantileL1.tendstoInMeasure_parzenProcN_sub` | none |
| `QuantileL1.propertyQ_iff_parzen` | none |

-/

/-!
### Theorem 2.1 (p. 5): verified

The inverse map is Hadamard differentiable into L¹(0,1) at a cdf F whose quantile function is locally absolutely continuous with density q, along integrable perturbations, with derivative h ↦ −(h∘Q) q.

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `QuantileL1.tendsto_lintegral_quantile_perturbation` | none |

-/

/-!
### Lemma 2.1 (p. 5): verified

For integrable Borel h, (h∘Q) q ∈ L¹(0,1) and ‖(h∘Q) q‖₁ ≤ ‖h‖₁.

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `QuantileL1.integrableOn_comp_quantileFn_mul_density` | none |

-/

/-!
### Lemma 2.2 (p. 5): verified

The difference G⁻¹(u) − F⁻¹(u) of two quantile functions as an integral against dQ.

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `QuantileL1.quantileFn_sub_eq_integral_lsMeasure` | none |

-/

/-!
### Lemma 2.3 (p. 6): verified

An L¹ bound, by ∫ |h₁ − h₂|, on the difference of two perturbation integrands.

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `QuantileL1.lintegral_perturbation_le` | none |

-/

/-!
### Lemma 3.1 (p. 15): verified

For a Brownian bridge B, ∫₀¹ |B| dQ < ∞ almost surely if and only if ∫₀¹ √(u(1−u)) dQ(u) < ∞.

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `QuantileL1.ae_lintegral_bridge_lt_top_iff` | none |

-/

/-!
### Theorem 3.1 (p. 15): conditional

Under Property Q, √n(Q_n − Q) converges in distribution in L¹(0,1) to −qB, the L¹ Bahadur representation holds, and the bootstrap quantile process is consistent (d_BL, in probability).

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `QuantileL1.quantileTheorem_of_brownianExists` | none |
| `QuantileL1.exists_isBrownianBridge` | none |
| `QuantileL1.tendstoInDistribution_quantProcL1_bridge` | none |
| `QuantileL1.derivMap` | none |
| `QuantileL1.coeFn_derivMap_bridgeL1` | none |
| `QuantileL1.tendstoInMeasure_quantProcL1_sub_bridge` | none |
| `QuantileL1.tendstoInMeasure_dBL_quantBootL1` | none |

-/

/-!
### Lemma 3.2 (p. 15): verified

Under (1), √n(F_n − F) converges in distribution in L¹(ℝ) to B∘F, and the bootstrap empirical process converges to the same limit conditionally on the data, almost surely.

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `QuantileL1.tendstoInDistribution_empProcL1_bridge_of_lintegral` | none |
| `QuantileL1.ae_tendsto_dBL_bootstrap_bridge_of_lintegral` | none |

-/

/-!
### Theorem 3.2 (p. 16): conditional

If √n(Q_n − Q) converges in distribution in L¹(0,1), then Property Q holds; with Theorem 3.1, Property Q is necessary and sufficient.

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `QuantileL1.propertyQ_of_tendstoInDistribution_of_brownianExists` | none |
| `Core.l1DistTightNecessity` | none |
| `Core.l1DistSecondMoment` | none |
| `QuantileL1.exists_isBrownianBridge` | none |
| `QuantileL1.propertyQ_of_tendstoInDistribution` | none |
| `QuantileL1.propertyQ_iff_exists_tendstoInDistribution` | none |
| `QuantileL1.quantProcN` | none |
| `QuantileL1.measurable_quantProcN` | none |

-/

/-!
### Lemma 3.3 (p. 16): partial

Two results of del Barrio, Giné and Matrán (1999) on √n‖F_n − F‖₁: (i) stochastic boundedness forces (1); (ii) convergence of its second moment.

Proved: the "only if" direction of (i), and (ii) as convergence of E ζ_n² to a finite limit. Not formalized: the "if" direction of (i), and the identification of the limit in (ii) as E(∫ |B∘F|)².

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `Core.l1DistTightNecessity` | none |
| `Core.L1DistTightNecessity` | none |
| `Core.l1DistSecondMoment` | none |
| `Core.L1DistSecondMoment` | none |
| `Core.L1Distance.tendsto_lintegral_sq` | none |

-/

/-!
### Lemma 3.4 (p. 16): verified

Under (1), for 0 ≤ a ≤ b ≤ 1, E ∫ 1(a < F < b) |B∘F| ≤ liminf_n E √n ∫_a^b |Q_n − Q|.

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `QuantileL1.lintegral_bridge_le_liminf` | none |

-/

/-!
### Lemma A.1 (p. 19): verified

Properties of the generalized inverse of a cdf: G(x) ≥ u iff G⁻¹(u) ≤ x, G(G⁻¹(u)) = u on the range of G, and G⁻¹(G(x)) = x under continuity of G⁻¹.

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `Core.IsCDF.le_apply_iff_quantileFn_le` | none |
| `Core.IsCDF.apply_quantileFn_of_mem_range` | none |
| `Core.IsCDF.quantileFn_apply_of_continuousOn` | none |

-/

/-!
### Lemma A.2 (p. 19): verified

Lebesgue–Stieltjes integration against dQ, with dQ[a,b) = Q(b) − Q(a).

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `Core.IsCDF.integral_lsMeasure` | none |
| `Core.IsCDF.integral_lsMeasure_supportIoo` | none |
| `Core.IsCDF.setIntegral_lsMeasure_Ico` | none |
| `Core.IsCDF.lsMeasure_Ico` | none |

-/

/-!
### Lemma A.3 (p. 19): verified

F(Q(u)) = u for dQ-almost every u.

| Lean declaration | Literature hypotheses in its type |
| --- | --- |
| `Core.IsCDF.ae_apply_quantileFn_eq` | none |

-/
