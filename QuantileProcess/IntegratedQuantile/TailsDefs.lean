/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.Core.Empirical.Defs
import QuantileProcess.Core.Cdf.Quantile
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.UnitInterval

/-!
# Tail conditions for the integrated quantile process

For a law `μ` on `ℝ` with cdf `F = cdf μ` and survival function `F̄ = 1 - F`:

* `intSurvivalFn F x = K(x) = ∫_0^x F̄` (oriented), for a function `F : ℝ → ℝ`;
* `CondW μ`: condition (W), `E[X₋] < ∞` and `∫_0^∞ F̄² < ∞`;
* `LeftSecondMoment μ`: `E[X₋²] < ∞`;
* `CondC1 μ` … `CondC4 μ`: the right-tail conditions (R1)–(R3) of the paper, and the
  auxiliary condition (C4), which the paper does not name:
  (R1) `E[X₊^{2/3}] < ∞`, (R2) `∫_0^∞ F̄^{3/2} < ∞`, (R3) `E[K(X₊)²] < ∞`,
  (C4) `E[X₊^r] < ∞` for every `r ∈ (0, 2/3)`;
* the operator `Γ` (`gammaFun`), which for `k : ℝ → EReal` monotone on `(0, 1)` and
  `f ∈ C(EReal, ℝ)` is
  `(Γf)(u) = -(1 - u) ∫_0^u f(k(w)) (1 - w)^{-2} dw` for `u < 1` and
  `(Γf)(u) = -f(sup_{w ∈ (0,1)} k(w))` for `u ≥ 1`; it is applied with
  `k = K ∘ Q` (`intSurvivalQuantile F`).

The integrated quantile process is Core's `iqProc μ x n u = √n (∫_0^u Q_n - ∫_0^u Q)` and the
empirical process Core's `empProc μ x n`.

Moments are stated with `MemLp`/`Integrable`, so a finite moment is never a Bochner-integral
default. For a measurable random variable `X₀` on `(Ω, P)`, the conditions on its law
`P.map X₀` are restated on `Ω` by the `…_map_iff` lemmas, and `cdf (P.map X₀) x = P(X₀ ≤ x)`
(`cdf_map_eq_measureReal`).
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core

/-- `K(x) = ∫_0^x (1 - F(t)) dt`, oriented. -/
noncomputable def intSurvivalFn (F : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, (1 - F t)

/-- Condition (W): `E[X₋] < ∞` and `∫_0^∞ F̄² < ∞`. -/
def CondW (μ : Measure ℝ) : Prop :=
  Integrable (fun x => max (-x) 0) μ ∧ IntegrableOn (fun x => (1 - cdf μ x) ^ 2) (Ioi 0)

/-- `E[X₋²] < ∞`. -/
def LeftSecondMoment (μ : Measure ℝ) : Prop :=
  MemLp (fun x => max (-x) 0) 2 μ

/-- (R1): `E[X₊^{2/3}] < ∞`. -/
def CondC1 (μ : Measure ℝ) : Prop :=
  Integrable (fun x => (max x 0) ^ ((2 : ℝ) / 3)) μ

/-- (R2): `∫_0^∞ F̄^{3/2} < ∞`. -/
def CondC2 (μ : Measure ℝ) : Prop :=
  IntegrableOn (fun x => (1 - cdf μ x) ^ ((3 : ℝ) / 2)) (Ioi 0)

/-- (R3): `E[K(X₊)²] < ∞`. -/
def CondC3 (μ : Measure ℝ) : Prop :=
  MemLp (fun x => intSurvivalFn (cdf μ) (max x 0)) 2 μ

/-- (C4): `E[X₊^r] < ∞` for every `r ∈ (0, 2/3)`. -/
def CondC4 (μ : Measure ℝ) : Prop :=
  ∀ r ∈ Ioo (0 : ℝ) (2 / 3), Integrable (fun x => (max x 0) ^ r) μ

/-- The endpoint `sup_{w ∈ (0, 1)} k(w)`, in `EReal`. -/
noncomputable def gammaTop (k : ℝ → EReal) : EReal := ⨆ w ∈ Ioo (0 : ℝ) 1, k w

/-- `(Γf)(u) = -(1 - u) ∫_0^u f(k(w)) (1 - w)^{-2} dw` for `u < 1`, and `-f(sup k)` for
`u ≥ 1`. -/
noncomputable def gammaFun (k : ℝ → EReal) (f : C(EReal, ℝ)) (u : ℝ) : ℝ :=
  if u < 1 then -((1 - u) * ∫ w in Ioo 0 u, f (k w) / (1 - w) ^ 2) else -f (gammaTop k)

/-- `w ↦ K(Q(w))`, with `K = intSurvivalFn F` and `Q` the quantile function of `F`, in
`EReal`. -/
noncomputable def intSurvivalQuantile (F : ℝ → ℝ) (w : ℝ) : EReal :=
  ((intSurvivalFn F (quantileFn F w) : ℝ) : EReal)

/-! ### `K` is continuous for a cdf -/

theorem continuous_intSurvivalFn {F : ℝ → ℝ} (hF : Monotone F) :
    Continuous (intSurvivalFn F) := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun t => 1 - F t) volume a b := fun a b =>
    (show Antitone fun t => 1 - F t from fun x y h => by simp only; linarith [hF h]
      ).intervalIntegrable
  exact intervalIntegral.continuous_primitive hi 0

theorem continuous_intSurvivalFn_cdf (μ : Measure ℝ) : Continuous (intSurvivalFn (cdf μ)) :=
  continuous_intSurvivalFn (cdf μ).mono

/-! ### Conditions on the law of a random variable -/

section Map

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X₀ : Ω → ℝ}

/-- `F(x) = P(X₀ ≤ x)` for the law of a measurable `X₀`. -/
theorem cdf_map_eq_measureReal [IsProbabilityMeasure P] (hm : Measurable X₀) (x : ℝ) :
    cdf (P.map X₀) x = P.real {ω | X₀ ω ≤ x} := by
  rw [cdf_eq_real, map_measureReal_apply hm measurableSet_Iic]
  rfl

theorem condW_map_iff (hm : Measurable X₀) :
    CondW (P.map X₀) ↔ Integrable (fun ω => max (-X₀ ω) 0) P ∧
      IntegrableOn (fun x => (1 - cdf (P.map X₀) x) ^ 2) (Ioi 0) := by
  unfold CondW
  rw [integrable_map_measure (by fun_prop) hm.aemeasurable]
  rfl

theorem leftSecondMoment_map_iff (hm : Measurable X₀) :
    LeftSecondMoment (P.map X₀) ↔ MemLp (fun ω => max (-X₀ ω) 0) 2 P := by
  unfold LeftSecondMoment
  rw [memLp_map_measure_iff (by fun_prop) hm.aemeasurable]
  rfl

theorem condC1_map_iff (hm : Measurable X₀) :
    CondC1 (P.map X₀) ↔ Integrable (fun ω => (max (X₀ ω) 0) ^ ((2 : ℝ) / 3)) P := by
  unfold CondC1
  rw [integrable_map_measure (by fun_prop) hm.aemeasurable]
  rfl

theorem condC3_map_iff (hm : Measurable X₀) :
    CondC3 (P.map X₀) ↔
      MemLp (fun ω => intSurvivalFn (cdf (P.map X₀)) (max (X₀ ω) 0)) 2 P := by
  unfold CondC3
  exact memLp_map_measure_iff (f := X₀)
    (g := fun x => intSurvivalFn (cdf (P.map X₀)) (max x 0)) ((continuous_intSurvivalFn_cdf _).comp
    (continuous_id.max continuous_const)).aestronglyMeasurable hm.aemeasurable

end Map

end QuantileProcess.IntegratedQuantile
