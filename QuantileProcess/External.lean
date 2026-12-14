/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.External.BanachBootstrap
import QuantileProcess.External.BrownianExists
import QuantileProcess.External.DonskerVCEquicontinuous
import QuantileProcess.External.TiedDownSheet
import QuantileProcess.External.Discharge.BanachBootstrap
import QuantileProcess.External.Discharge.BrownianExists
import QuantileProcess.External.Discharge.DonskerVCEquicontinuous
import QuantileProcess.External.Discharge.TiedDownSheet

/-!
# Aggregator for `QuantileProcess.External`

The literature results the papers cite, one `Prop` per file, each with the source's statement; see
`External/REGISTRY.md`. The files in `External/Discharge/` prove them from the empirical-process
package `EmpiricalProcess`, a Lake dependency of this package.
-/
