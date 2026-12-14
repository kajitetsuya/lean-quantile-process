/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.Core.Bootstrap.Defs
import QuantileProcess.Core.Bootstrap.L1
import QuantileProcess.Core.Bootstrap.Mean
import QuantileProcess.Core.CLT.Defs
import QuantileProcess.Core.CLT.L1Pregaussian
import QuantileProcess.Core.CLT.Moments
import QuantileProcess.Core.CLT.Multivariate
import QuantileProcess.Core.CLT.SecondMoment
import QuantileProcess.Core.Cdf.Defs
import QuantileProcess.Core.Cdf.Law
import QuantileProcess.Core.Cdf.Quantile
import QuantileProcess.Core.Contiguity.Defs
import QuantileProcess.Core.Contiguity.LeCamThird
import QuantileProcess.Core.Delta.ConditionalDelta
import QuantileProcess.Core.Delta.Defs
import QuantileProcess.Core.Delta.FunctionalDelta
import QuantileProcess.Core.Delta.Tangential
import QuantileProcess.Core.Delta.MixtureRemainder
import QuantileProcess.Core.Efficiency.Defs
import QuantileProcess.Core.Empirical.Cdf
import QuantileProcess.Core.Empirical.Defs
import QuantileProcess.Core.Empirical.DonskerContinuous
import QuantileProcess.Core.Empirical.DonskerKS
import QuantileProcess.Core.Empirical.KSMoment
import QuantileProcess.Core.Empirical.L1Distance
import QuantileProcess.Core.Empirical.Modulus
import QuantileProcess.Core.Empirical.BootModulus
import QuantileProcess.Core.Empirical.Sample
import QuantileProcess.Core.Empirical.VC
import QuantileProcess.Core.Empirical.VCPiecewiseLinear
import QuantileProcess.Core.Spaces.Defs
import QuantileProcess.Core.Spaces.Primitive
import QuantileProcess.Core.Spaces.Separable
import QuantileProcess.Core.Weak.DBL
import QuantileProcess.Core.Weak.Shift
import QuantileProcess.Core.Weak.Tight
import QuantileProcess.Core.Weak.TightSequence

/-!
# Aggregator for `QuantileProcess.Core`

Imported only by the root aggregator `QuantileProcess`; paper libraries import the individual
Core modules they use.
-/
