/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import QuantileProcess.PPProcess.Composition
import QuantileProcess.PPProcess.Defs
import QuantileProcess.PPProcess.PlotQuantile
import QuantileProcess.PPProcess.SecondMoment
import QuantileProcess.PPProcess.Necessity
import QuantileProcess.PPProcess.Remainder
import QuantileProcess.PPProcess.Linearization
import QuantileProcess.PPProcess.Measurability
import QuantileProcess.PPProcess.Sufficiency
import QuantileProcess.PPProcess.Covariance
import QuantileProcess.PPProcess.BootstrapLin
import QuantileProcess.PPProcess.BootstrapRem
import QuantileProcess.PPProcess.Bootstrap
import QuantileProcess.PPProcess.IntroClaims
import QuantileProcess.PPProcess.Main
import QuantileProcess.PPProcess.LimitPair
import QuantileProcess.PPProcess.LimitGrid
import QuantileProcess.PPProcess.LimitModel
import QuantileProcess.PPProcess.LimitIdent
import QuantileProcess.PPProcess.LimitMain
import QuantileProcess.PPProcess.TwoSample
import QuantileProcess.PPProcess.TwoRemainder
import QuantileProcess.PPProcess.TwoLinear
import QuantileProcess.PPProcess.TwoCLT
import QuantileProcess.PPProcess.TwoNecessity
import QuantileProcess.PPProcess.TwoMain
import QuantileProcess.PPProcess.TwoBootDBL
import QuantileProcess.PPProcess.TwoBootLin
import QuantileProcess.PPProcess.TwoBootRem
import QuantileProcess.PPProcess.TwoBoot

/-!
# `QuantileProcess.PPProcess`

The P–P process in L¹[0,1] (Beare and Kaji, *Stat*): convergence in distribution.

This file is the library root and imports the paper's modules.
-/
