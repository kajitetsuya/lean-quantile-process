/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.TestFunction
import QuantileProcess.IntegratedQuantile.Derivative
import QuantileProcess.IntegratedQuantile.Polya
import QuantileProcess.IntegratedQuantile.Duality
import QuantileProcess.IntegratedQuantile.InverseMap
import QuantileProcess.IntegratedQuantile.InverseMapDelta
import QuantileProcess.IntegratedQuantile.EmpiricalPrimitive
import QuantileProcess.IntegratedQuantile.EmpiricalCLT
import QuantileProcess.IntegratedQuantile.Distribution
import QuantileProcess.IntegratedQuantile.EmpiricalCe
import QuantileProcess.IntegratedQuantile.BrownianBridge
import QuantileProcess.IntegratedQuantile.EmpiricalBridge
import QuantileProcess.IntegratedQuantile.IntegratedQuantileProcess
import QuantileProcess.IntegratedQuantile.QuantileCLT
import QuantileProcess.IntegratedQuantile.UniformNecessity
import QuantileProcess.IntegratedQuantile.UniformExact
import QuantileProcess.IntegratedQuantile.Kernel
import QuantileProcess.IntegratedQuantile.TailsDefs
import QuantileProcess.IntegratedQuantile.TailsConditions
import QuantileProcess.IntegratedQuantile.TailsStrict
import QuantileProcess.IntegratedQuantile.TailsBeta
import QuantileProcess.IntegratedQuantile.TailsKMoment
import QuantileProcess.IntegratedQuantile.TailsDecomp
import QuantileProcess.IntegratedQuantile.TailsRemainder
import QuantileProcess.IntegratedQuantile.TailsL1Linear
import QuantileProcess.IntegratedQuantile.TailsL1
import QuantileProcess.IntegratedQuantile.TailsGamma
import QuantileProcess.IntegratedQuantile.TailsAlexLinear
import QuantileProcess.IntegratedQuantile.TailsAlexiewicz
import QuantileProcess.IntegratedQuantile.TailsBlock
import QuantileProcess.IntegratedQuantile.TailsBlockLaw
import QuantileProcess.IntegratedQuantile.TailsSignSums
import QuantileProcess.IntegratedQuantile.TailsDyadic
import QuantileProcess.IntegratedQuantile.TailsTwoSampleDet
import QuantileProcess.IntegratedQuantile.TailsTwoSampleSwap
import QuantileProcess.IntegratedQuantile.TailsTwoSampleVar
import QuantileProcess.IntegratedQuantile.TailsFiniteMean
import QuantileProcess.IntegratedQuantile.TailsTightL1
import QuantileProcess.IntegratedQuantile.TailsExact
import QuantileProcess.IntegratedQuantile.TailsRemarks
import QuantileProcess.IntegratedQuantile.TailsL1Marginal
import QuantileProcess.IntegratedQuantile.EndpointNondegen
import QuantileProcess.IntegratedQuantile.TailsEndpoint
import QuantileProcess.IntegratedQuantile.EmpiricalTight
import QuantileProcess.IntegratedQuantile.BootstrapMovingBase
import QuantileProcess.IntegratedQuantile.BootstrapGC
import QuantileProcess.IntegratedQuantile.BootstrapUniform
import QuantileProcess.IntegratedQuantile.BootstrapRemainder
import QuantileProcess.IntegratedQuantile.BootstrapPathwise
import QuantileProcess.IntegratedQuantile.BootstrapIntegral
import QuantileProcess.IntegratedQuantile.BootstrapRemarks
import QuantileProcess.IntegratedQuantile.TailsLinearBound
import QuantileProcess.IntegratedQuantile.TailsRemainderBound
import QuantileProcess.IntegratedQuantile.AlexiewiczNotL1
import QuantileProcess.IntegratedQuantile.TailsLimitKernel
import QuantileProcess.IntegratedQuantile.LimitsKernel
import QuantileProcess.IntegratedQuantile.LimitsUniform
import QuantileProcess.IntegratedQuantile.EfficiencyDefs
import QuantileProcess.IntegratedQuantile.EfficiencyLAN
import QuantileProcess.IntegratedQuantile.EfficiencyAL
import QuantileProcess.IntegratedQuantile.ConvolutionTilt
import QuantileProcess.IntegratedQuantile.EfficiencyIrregular
import QuantileProcess.IntegratedQuantile.EfficiencyUniform
import QuantileProcess.IntegratedQuantile.EfficiencyIntegral
import QuantileProcess.IntegratedQuantile.EfficiencyLevel
import QuantileProcess.IntegratedQuantile.EfficiencyWAL
import QuantileProcess.IntegratedQuantile.EfficiencyFunctionals
import QuantileProcess.IntegratedQuantile.EfficiencyGini
import QuantileProcess.IntegratedQuantile.EfficiencyGiniL2
import QuantileProcess.IntegratedQuantile.EfficiencyWReg
import QuantileProcess.IntegratedQuantile.EfficiencyWIntegral
import QuantileProcess.IntegratedQuantile.ShortfallAtom
import QuantileProcess.IntegratedQuantile.EfficiencyRemarks
import QuantileProcess.IntegratedQuantile.EfficiencyTilt
import QuantileProcess.IntegratedQuantile.EfficiencyTiltPreserve
import QuantileProcess.IntegratedQuantile.EfficiencyConvolution
import QuantileProcess.IntegratedQuantile.EfficiencyConvolutionDirac
import QuantileProcess.IntegratedQuantile.EfficiencyUniformConvolution
import QuantileProcess.IntegratedQuantile.EfficiencyCompareW
import QuantileProcess.IntegratedQuantile.LorenzDefs
import QuantileProcess.IntegratedQuantile.LorenzBasic
import QuantileProcess.IntegratedQuantile.LorenzL1
import QuantileProcess.IntegratedQuantile.LorenzKernel
import QuantileProcess.IntegratedQuantile.LorenzGini
import QuantileProcess.IntegratedQuantile.LorenzBoot
import QuantileProcess.IntegratedQuantile.LorenzGiniExpansion
import QuantileProcess.IntegratedQuantile.LorenzUniform
import QuantileProcess.IntegratedQuantile.LorenzBootUniform
import QuantileProcess.IntegratedQuantile.LorenzUniformLimit
import QuantileProcess.IntegratedQuantile.LorenzJoint
import QuantileProcess.IntegratedQuantile.LorenzJointUnique
import QuantileProcess.IntegratedQuantile.LorenzJointRep
import QuantileProcess.IntegratedQuantile.LorenzSlow
import QuantileProcess.IntegratedQuantile.ParetoStable
import QuantileProcess.IntegratedQuantile.ParetoStableCharFun
import QuantileProcess.IntegratedQuantile.ParetoStableLimit
import QuantileProcess.IntegratedQuantile.ParetoStableProperties
import QuantileProcess.IntegratedQuantile.LorenzEfficiency
import QuantileProcess.IntegratedQuantile.EfficiencyGiniLorenz
import QuantileProcess.IntegratedQuantile.LorenzGiniForm
import QuantileProcess.IntegratedQuantile.EfficiencyAlexKernel
import QuantileProcess.IntegratedQuantile.NoTwoThirdsLaw
import QuantileProcess.IntegratedQuantile.NoTwoThirdsMoment
import QuantileProcess.IntegratedQuantile.OneSidedEndpoint
import QuantileProcess.IntegratedQuantile.TailsLStatistics

/-!
# `QuantileProcess.IntegratedQuantile`

The integrated quantile process under heavy tails (Beare and Kaji), in `L¹(0, 1)`,
in `A(0, 1)` through primitives, and in the uniform norm.

* `Derivative`: the derivative `invDeriv F` of the inverse map, `H ↦ H(α_F) - H ∘ Q`.
* `Polya`: Pólya's theorem for monotone functions (`polyaMonotone`).
* `Duality`: the integrated distribution/quantile duality (`integratedDuality`).
* `InverseMap`: Hadamard differentiability of the inverse map in the Alexiewicz norm
  (`hadamard_inverse`).
* `InverseMapDelta`: the same in the form used by the functional delta method
  (`hadamardDiffAt_inverse`).
* `EmpiricalPrimitive`: the primitive `J𝔽_n = empPrim μ x n` of the empirical process.
* `EmpiricalCLT`: `J𝔽_n` converges in distribution in `C(EReal, ℝ)` iff `E X₁² < ∞`
  (`empirical_clt_iff`).
* `Distribution`: elements of `A` as distributions on test functions (`distPair`).
* `EmpiricalCe`: the same convergence in `C_e`, i.e. of `𝔽_n` in `A` (`empirical_clt_Ce`).
* `BrownianBridge`: Brownian bridges with a.s. continuous paths and their weighted integrals.
* `EmpiricalBridge`: the limit is `𝔹 ∘ F` on test functions (`empirical_clt_bridge`).
* `IntegratedQuantileProcess`: the integrated quantile process in `C([0, 1])` (`iqProcC`).
* `QuantileCLT`: `W_n → -Z ∘ Q` in distribution in `C([0, 1])` when `E X₁² < ∞` and `Q` is
  continuous on `(0, 1)` (`quantile_clt`).
* `UniformNecessity`: tightness of `W_n` in `C([0, 1])` forces both conditions
  (`quantile_necessity`).
* `UniformExact`: convergence, tightness and the two conditions are equivalent
  (`uniform_exact`, `uniform_exact_limit`).
* `Kernel`: the remainder kernel `r(u; a, b)` and its bounds (`remainderKernel`).
* `TailsDefs`: the function `K = intSurvivalFn F`, conditions (W), (R1)–(R3) and (C4) on the law,
  the operator `Γ`.
* `TailsConditions`, `TailsStrict`, `TailsBeta`, `TailsKMoment`: (R1) ⇒ (R2) ⇒ (R3) ⇒ (C4), strict
  by the family `lawB β`; `E K(X)² < ∞` iff `E X₋² < ∞` and (R3).
* `TailsDecomp`, `TailsRemainder`, `TailsL1Linear`, `TailsL1`: well-definedness, the decomposition
  `W_n = Λ_n + R_n`, the endpoint identity, and convergence in `L¹(0, 1)` (`primitive_l1`).
* `TailsGamma`, `TailsAlexLinear`, `TailsAlexiewicz`: convergence of the primitive in `C([0, 1])`
  (`primitive_alexiewicz`).
* `TailsBlock`, `TailsBlockLaw`, `TailsSignSums`, `TailsDyadic`, `TailsTwoSample*`,
  `TailsFiniteMean`, `TailsTightL1`, `TailsExact`: exactness of the conditions (`l1_exact`,
  `alexiewicz_exact`, `finite_mean_exact`, `two_sample`).
* `TailsRemarks`, `TailsL1Marginal`, `EndpointNondegen`, `TailsEndpoint`, `EmpiricalTight`: remarks,
  linear marginals of the `L¹` limit, the endpoint limit and its nondegeneracy, tightness of `J𝔽_n`.
* `BootstrapMovingBase`: differentiability of the inverse map along moving base points
  (`uniformHadamardDiffAt_inverse`).
* `BootstrapGC`: `J F̃_n → J F̃` almost surely (`ae_tendsto_primEmb_admEmpCdf`).
* `BootstrapUniform`: the bootstrap of `J_u𝓠_n` in the uniform norm (`bootstrap_uniform`).
* `BootstrapRemainder`, `BootstrapPathwise`, `BootstrapIntegral`: the bootstrap remainder, the
  pathwise decomposition and the linear part, and the bootstrap in `L¹(0, 1)` and `A(0, 1)`
  (`bootstrap_integral_l1`, `bootstrap_integral_alexiewicz`).
* `BootstrapRemarks`: the scope of the integral bootstrap (`lawTQ`), the linear part in
  `A(0, 1)`, and the multinomial model of the resample.
* `TailsLinearBound`, `TailsRemainderBound`: moment bounds for the linear term and the remainder,
  and a common remainder bound for the sample and the bootstrap.
* `AlexiewiczNotL1`: convergence in `A(0, 1)` but not in `L¹(0, 1)`
  (`IntegratedQuantile.alexiewicz_not_l1`).
* `TailsLimitKernel`, `LimitsKernel`: the limit laws and their covariance kernel `κ`
  (`limit_kernel_l1`, `limit_kernel_alex`, every subsequential limit), and the finite-mean
  corollary through `L¹(0, 1)` (`finite_mean_exact_of_l1`).
* `LimitsUniform`: the covariance of the uniform limit through `X ∧ Q(u)` and `ℚ_n` in
  `A(0, 1)` (`uniform_exact_cov`, `uniform_exact_quantProcL1`).
* `EfficiencyDefs`: the generalized Lorenz curve as a parameter (`genLorenzC`, `genLorenzL1`);
  the local experiments and efficiency are defined in `Core/Efficiency/Defs`.
* `EfficiencyLAN`: local asymptotic normality and mutual contiguity of the bounded tilts
  (`lan_expansion`, `contiguous`, `lan_asympNormal`).
* `EfficiencyAL`, `EfficiencyWAL`: asymptotically linear estimators are regular and efficient
  (`IntegratedQuantile.asympLin_regular_efficient`).
* `ConvolutionTilt`: the convolution theorem on a one-dimensional tilt submodel
  (`convolutionTilt1`) and in a separable Banach space (`convolution_banach`).
* `EfficiencyIrregular`: no regular estimator when the gradient is not in `L²(P)`
  (`not_isRegular_of_not_memLp`).
* `EfficiencyUniform`, `EfficiencyIntegral`, `EfficiencyWIntegral`, `EfficiencyWReg`: efficiency of
  `GL_n` in `C([0, 1])` (`efficiency_uniform_reg`), in `L¹(0, 1)` and `A(0, 1)`
  (`efficiency_integral_reg`, `efficiency_integral_W`, `efficiency_alex_W`).
* `EfficiencyLevel`: efficiency at a single level (`efficiency_level_reg`).
* `EfficiencyFunctionals`: continuous linear functionals and the area (`IsEfficient.comp_dual`,
  `efficiency_functional_uniform_reg`, `efficiency_functional_integral_W`, `efficiency_area_W`).
* `EfficiencyGini`, `EfficiencyGiniL2`: the Gini coefficient (`gini_regular_efficient`,
  `gini_not_regular`), and differentiability along tilts iff the gradient is in `L²(P)`.
* `ShortfallAtom`, `EfficiencyRemarks`, `EfficiencyTilt`: the expected shortfall at an atom
  (`IntegratedQuantile.shortfall_atom`), comparison of the norms and limits, and the exact `O(t²)`
  remainder of `GL` in `L¹(0, 1)` along every tilt.
* `EfficiencyTiltPreserve`: bounded tilts preserve (W), `E X₋² < ∞`, `E|X| < ∞`, (R2) and
  `E K(X)² < ∞`; differentiability along tilts in `A(0, 1)` (`diffAlongTilts_genLorenz_tfae`); the
  constant and adjoint of asymptotic linearity (`IntegratedQuantile.asympLin_adjoint`); the explicit
  DQM bound (`lan_dqm_bound`).
* `EfficiencyConvolution`, `EfficiencyConvolutionDirac`, `EfficiencyUniformConvolution`: the
  convolution representation for `GL_n` without a finite mean, in `L¹(0, 1)`, `A(0, 1)` and
  `C([0, 1])`, and `W = δ₀` for an efficient estimator (`efficiency_integral_W_convolution`,
  `efficiency_integral_W_conv_dirac`, `efficiency_uniform_convolution`).
* `EfficiencyCompareW`: norm bounds for `ψ_x` under (W).
* `LorenzDefs`, `LorenzBasic`, `LorenzL1`: Lorenz curves, the Gini coefficient, the normalization
  identity, and the Lorenz process in `L¹(0, 1)` (`lorenz_limit_l1`, `lorenz_exact_integral`).
* `LorenzKernel`, `LorenzGini`, `LorenzGiniExpansion`: the covariance kernel of the Lorenz limit
  (`lorenz_limit_l1_kernel`, `lorenz_limit_alex_kernel`) and the Gini limit (`gini_limit`,
  `gini_tight_iff`, `gini_expansion`, `gini_law`).
* `LorenzBoot`, `LorenzBootUniform`: the bootstrap of the Lorenz process and the Gini coefficient
  (`lorenz_bootstrap_l1`, `lorenz_bootstrap_alex`, `lorenz_bootstrap_uniform`, `gini_bootstrap`).
* `LorenzUniform`, `LorenzUniformLimit`: the Lorenz process in `C([0, 1])`
  (`lorenz_exact_uniform`, `lorenz_exact_uniform_limit_cov`).
* `LorenzJoint`, `LorenzJointUnique`: joint convergence with the sample mean in
  `L¹(0, 1) × ℝ` (`lorenz_joint_l1`, `lorenz_joint_l1_image`, `lorenz_joint_l1_unique`).
* `LorenzJointRep`: the joint limit is `(W, V) = (-Z ∘ Q, -Z(∞))`, the image of the limit of
  `J𝔽_n` under `jointRepMap` (`lorenz_joint_l1_rep`, `lorenz_joint_l1_rep_var`,
  `lorenz_joint_l1_rep_clt`).
* `LorenzSlow`: slower rates (`lorenzSlow_tendsto_L1`, `lorenzSlow_tendsto_A`,
  `lorenzSlow_not_unifAsympTight`).
* `ParetoStable`, `ParetoStableCharFun`, `ParetoStableLimit`, `ParetoStableProperties`: the stable
  limit for Pareto tails, proved (`paretoStableCLT`), and the Pareto example (`lorenzSlow_pareto`,
  `lorenzSlow_pareto_stable_properties`).
* `LorenzEfficiency`, `EfficiencyGiniLorenz`: efficiency of `L̂_n` and `ĝ_n`
  (`lorenz_efficient_l1`, `lorenz_efficient_unif_ell`, `empGini_regular_efficient`,
  `lorenz_not_regular_l1`).
* `EfficiencyAlexKernel`: the regular limit of `GL_n` in `A(0, 1)` identified by its marginals
  and its covariance kernel (`efficiency_alex_W_kernel`).
* `NoTwoThirdsLaw`, `NoTwoThirdsMoment`: a law with `E[X^{2/3}] = ∞` for which `W_n` converges in
  `L¹(0, 1)`, with the limit identified on bounded test functions (`no_two_thirds`).
* `OneSidedEndpoint`: a nonnegative law with (W) whose endpoint value `U_n(1)` is not tight under
  any deterministic recentering (`one_sided_endpoint`).
* `TailsLStatistics`: the remainder in the Vervaat form, the endpoint value as an L-statistic
  (order statistics, the Mason–Shorack key function, the Li–Rao–Tomkins statistic), and tightness
  of the endpoint value forcing a finite variance (`memLp_two_of_isTightMeasureSet_iqProcC`).
-/
