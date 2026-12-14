/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.External.TiedDownSheet
import EmpiricalProcess.Probability.BrownianBridgeExists

/-!
# Proof of `TiedDownSheetExists`

The sheet comes from the separate empirical-process package `EmpiricalProcess`, a Lake path
dependency of this package: `EmpiricalProcess.exists_tiedDownBrownianSheet` gives, for every law
`κ` on `ℝ²` whose marginals are the uniform law `volume.restrict [0, 1]`, a process
`(X_p)_{p ∈ [0, 1]²}` with measurable coordinates and every path continuous, which is a Gaussian
process with `E X_p = 0` and covariance `C(u ∧ u', v ∧ v') − C(u, v) C(u', v')`, where
`C(u, v) = κ((−∞, u] × (−∞, v])`. The bridging steps are:

* the marginals of `IsCopula` are `volume.restrict (0, 1)`, which equals
  `volume.restrict [0, 1]` since the endpoints are Lebesgue-null;
* the sheet is extended from `[0, 1]²` to `ℝ²` by clamping each coordinate to `[0, 1]`
  (`Set.projIcc`), which keeps every path continuous;
* the centred second moment `∫ S S` is the covariance, since the means vanish.
-/

namespace QuantileProcess.External

open Set MeasureTheory ProbabilityTheory

/-- **Existence of a tied-down Brownian sheet with every path continuous** (Gänssler and Stute
1987, p. 52), from the separate empirical-process package. -/
theorem tiedDownSheetExists : TiedDownSheetExists := by
  intro C ⟨κ, hκ, hfst, hsnd, hC⟩
  have hU : volume.restrict (Ioo (0 : ℝ) 1) = volume.restrict (Icc (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  obtain ⟨Ω, _, P, X, hP, hXm, hXc, -, hXg, hXi, hXcov⟩ :=
    EmpiricalProcess.exists_tiedDownBrownianSheet κ (hfst.trans hU) (hsnd.trans hU)
  let p : ℝ → Icc (0 : ℝ) 1 := projIcc 0 1 zero_le_one
  let S : ℝ → ℝ → Ω → ℝ := fun u v => X (p u, p v)
  have hS : ∀ q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1, S q.1 q.2 = X q := fun q => by
    simp only [S, p, projIcc_val]
  have hSg : (fun q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 => S q.1 q.2) = X := funext hS
  refine ⟨Ω, inferInstance, P, hP, S, ⟨fun u v => hXm _, hSg ▸ hXg, ?_, ?_, ?_⟩⟩
  · intro u hu v hv
    exact hXi _
  · intro u hu v hv u' hu' v' hv'
    have hmem : ∀ q, MemLp (X q) 2 P := fun q => (hXg.hasGaussianLaw_eval q).memLp_two
    have hcov := hXcov (⟨u, hu⟩, ⟨v, hv⟩) (⟨u', hu'⟩, ⟨v', hv'⟩)
    rw [covariance_eq_sub (hmem _) (hmem _), hXi, hXi, mul_zero, sub_zero] at hcov
    have e1 := hS (⟨u, hu⟩, ⟨v, hv⟩)
    have e2 := hS (⟨u', hu'⟩, ⟨v', hv'⟩)
    simp only at e1 e2
    rw [e1, e2, hC, hC, hC]
    exact hcov
  · intro ω
    exact (((hXc ω).comp ((continuous_projIcc.comp continuous_fst).prodMk
      (continuous_projIcc.comp continuous_snd)))).continuousOn

end QuantileProcess.External
