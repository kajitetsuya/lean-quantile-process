/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.QuantileL1.Defs
import QuantileProcess.QuantileL1.GeneralizedInverse
import QuantileProcess.QuantileL1.Density
import QuantileProcess.QuantileL1.DerivativeBound
import QuantileProcess.QuantileL1.PerturbationFormula
import QuantileProcess.QuantileL1.KernelEstimates
import QuantileProcess.QuantileL1.ZetaConvergence
import QuantileProcess.QuantileL1.Hadamard
import QuantileProcess.QuantileL1.QuantileMap
import QuantileProcess.QuantileL1.EmpiricalL1
import QuantileProcess.QuantileL1.QuantileCLT
import QuantileProcess.QuantileL1.Grid
import QuantileProcess.QuantileL1.CharBound
import QuantileProcess.QuantileL1.BridgeBasic
import QuantileProcess.QuantileL1.BridgeL1
import QuantileProcess.QuantileL1.BridgeExists
import QuantileProcess.QuantileL1.EmpiricalCharFun
import QuantileProcess.QuantileL1.Identification
import QuantileProcess.QuantileL1.QuantileTheorem
import QuantileProcess.QuantileL1.BootstrapL1
import QuantileProcess.QuantileL1.IntroClaims
import QuantileProcess.QuantileL1.LowerBound
import QuantileProcess.QuantileL1.MeasureCompare
import QuantileProcess.QuantileL1.Necessity
import QuantileProcess.QuantileL1.BootstrapQuantile
import QuantileProcess.QuantileL1.BridgeIntegral
import QuantileProcess.QuantileL1.IntroCorollaries
import QuantileProcess.QuantileL1.MainTheorem
import QuantileProcess.QuantileL1.Theorem31
import QuantileProcess.QuantileL1.Hoeffding
import QuantileProcess.QuantileL1.HoeffdingA2
import QuantileProcess.QuantileL1.Parzen
import QuantileProcess.QuantileL1.ParzenProcess

/-!
# `QuantileProcess.QuantileL1`

The quantile process in L¹(0,1) (Beare and Kaji, *Bernoulli*): a necessary and sufficient
condition for convergence in distribution.

* `Defs`: support set, `dQ`, local absolute continuity, quantile densities, Property Q, `T_F`.
* `GeneralizedInverse`: Appendix A (Lemmas A.1-A.3).
* `Density`: local absolute continuity and densities, `dQ = q du`.
* `DerivativeBound`: Lemma 2.1.
* `PerturbationFormula`: Lemmas 2.2-2.3.
* `KernelEstimates`, `ZetaConvergence`: the core convergence in the proof of Theorem 2.1.
* `Hadamard`: Theorem 2.1.
* `QuantileMap`: the quantile map between `L¹` spaces, its derivative, Theorem 2.1 in delta-method form.
* `EmpiricalL1`: the empirical process in `L¹(ℝ)` and its CLT (Lemma 3.2, first part).
* `QuantileCLT`: Theorem 3.1, first two assertions, by the delta method, for a given limit.
* `Grid`, `CharBound`, `BridgeBasic`, `BridgeL1`, `EmpiricalCharFun`, `Identification`: the limit
  of the empirical process in `L¹(ℝ)` is the law of `B ∘ F` (Lemma 3.2, first part).
* `BridgeExists`: a Brownian bridge exists, by the existence of Brownian motion
  (`External.brownianExists`).
* `QuantileTheorem`: Lemma 3.2 (first part) and Theorem 3.1 (first two assertions) with the
  Brownian bridge limit.
* `BootstrapL1`: Lemma 3.2, second part (the bootstrap empirical process).
* `IntroClaims`: the identity ∫|Q_n - Q| = ∫|F_n - F| (p. 2).
* `LowerBound`: Lemma 3.4, under (1) alone.
* `MeasureCompare`: comparing finite measures on intervals; `dQ ≪ λ` gives local absolute
  continuity of `Q`.
* `Necessity`: Theorem 3.2 (necessity of Property Q), from Lemma 3.3.
* `BridgeIntegral`: Lemma 3.1 (`∫|B| dQ < ∞` a.s. iff (1)), proved directly.
* `IntroCorollaries`: convergence of `√n ∫|Q_n - Q|` under (1); the Bernoulli example.
* `MainTheorem`: Property Q iff `√n (Q_n - Q)` converges in distribution in `L¹(0, 1)`;
  measurability of the quantile process.
* `Hoeffding`, `HoeffdingA2`: (1) implies `Q ∈ L²(0, 1)`, and the log-moment condition implies
  (1) (Hoeffding 1973, Appendix (A1), (A2)).
* `Parzen`, `ParzenProcess`: Parzen's estimator, display (4), and Property Q iff the Parzen
  process converges when `Q ∈ L²(0, 1)`.
* `BootstrapQuantile`: Theorem 3.1, final assertion (the bootstrap quantile process, conditional
  convergence in probability).
-/
