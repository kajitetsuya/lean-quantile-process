# Literature results

Each literature result the papers cite is stated as a `Prop`, never as an `axiom`, with the
source, the locator, and the steps that bridge the source's formulation and the Lean statement in
its docstring. Every one is proved, so no theorem of the package takes a literature result as a
hypothesis. Some proofs are imported from the empirical-process package
[lean-empirical-process](https://github.com/kajitetsuya/lean-empirical-process), version 0.1.0,
a Lake dependency of this package; the rest are proved here.

## Imported from lean-empirical-process

The statements are in this folder; the files in `Discharge/` derive them from the theorem named.

| `Prop` | Proof | Source | Theorem of lean-empirical-process |
| --- | --- | --- | --- |
| `DonskerVCEquicontinuous` | `donskerVCEquicontinuous` (`Discharge/DonskerVCEquicontinuous.lean`) | van der Vaart and Wellner (2023), Thm 2.6.8 p. 207, with Cor. 2.3.12 (i) ⇔ (ii) p. 178 and display (2.1.8) p. 139 | `eventually_measure_empProc_le_of_vc_of_forall` |
| `BanachBootstrap` | `banachBootstrap` (`Discharge/BanachBootstrap.lean`) | Giné and Zinn (1990), Remark 2.5 p. 860 and Thm 2.4 p. 857 | `ae_tendsto_dBL_banachBootLaw` |
| `BrownianExists` | `brownianExists` (`Discharge/BrownianExists.lean`) | Karatzas and Shreve (1991), Cor. 2.2.11 p. 55 | `exists_brownianBridge` |
| `TiedDownSheetExists` | `tiedDownSheetExists` (`Discharge/TiedDownSheet.lean`) | Definition and covariance: Gänssler and Stute (1987), *Seminar on Empirical Processes*, p. 52, as cited by the P–P paper. Continuous paths: the Kolmogorov–Chentsov criterion on `[0, 1]²` | `exists_tiedDownBrownianSheet` |
| `FunctionalDeltaMethod` | `functionalDeltaMethod` (`Core/Delta/FunctionalDelta.lean`) | van der Vaart and Wellner (2023), Thm 3.10.4 | `HadamardDirDiff.deltaMethod'` |
| `CondDeltaMethodAS` | `condDeltaMethodAS` (`Core/Delta/ConditionalDelta.lean`) | van der Vaart and Wellner (2023), Thm 3.10.13 | `UniformHadamardDirDiff.conditionalDeltaMethod_ae_of_continuous` |
| `LeCamThird` | `leCamThird` (`Core/Contiguity/LeCamThird.lean`) | van der Vaart and Wellner (2023), Thm 3.11.7 | `Contiguous.leCam_third` |
| `VCPiecewiseLinear` | `vcPiecewiseLinear` (`Core/Empirical/VCPiecewiseLinear.lean`) | van de Geer (2006), §4.4, Examples (c), p. 18 | `isVCClass_closedSubgraph_piecewiseLinear` |

`DonskerVCContinuous` (Core) is derived from `DonskerVCEquicontinuous` by
`donskerVCContinuous_of_equicontinuous`, and proved as `donskerVCContinuous`: van de Geer (2006),
Thm 6.5.4.1; equivalently van de Geer (2000), Thms 3.11 p. 40 and 6.2 p. 89.

`DonskerVCEquicontinuous` and `BanachBootstrap` are stated for an i.i.d. sequence through
`IIDSample μ P X`, with the law `μ` universally quantified. This is equivalent to stating them
for an arbitrary i.i.d. sequence of random variables, with `μ = P ∘ X₀⁻¹`.

General tools are also imported rather than proved here: the bounded Lipschitz distance `dBL`
and the uniform mixtures `unifLaw` (the same constants as in lean-empirical-process), the
multivariate central limit theorem, the converse central limit theorem behind
`memLp_two_of_isTightMeasureSet`, and tightness of convergent sequences.

## Proved in this package

| `Prop` | Proof | Source |
| --- | --- | --- |
| `L1PregaussianCLT` | `l1PregaussianCLT` (`Core/CLT/L1Pregaussian.lean`) | Ledoux and Talagrand (1991), Thm 10.7 |
| `DonskerKS` | `donskerKS`, `donskerKS_iid` (`Core/Empirical/DonskerKS.lean`), with explicit constants | van der Vaart (1998), Thm 19.3 |
| `L1DistTightNecessity` | `l1DistTightNecessity` (`Core/Empirical/L1Distance.lean`); the proof replaces the source's maximal inequalities by a Paley–Zygmund bound on bounded intervals | del Barrio, Giné and Matrán (1999), Thm 2.1(b) p. 1014, "only if"; (2.1) ⇔ (2.1') p. 1014 |
| `L1DistSecondMoment` | `l1DistSecondMoment` (`Core/Empirical/L1Distance.lean`), for p = r = 2, with the limit as a double integral of Gaussian moments (`L1Distance.tendsto_lintegral_sq`) | del Barrio, Giné and Matrán (1999), Thm 2.4(a) p. 1025, (2.33) with p = r = 2; L_{2,1} ⊂ L₂ p. 1014 |

The functional delta method tangentially to a subset (`functionalDeltaMethod_tangent`,
`Core/Delta/Tangential.lean`) is also proved here, because it needs neither separability of the
limit nor a closed tangent set.
