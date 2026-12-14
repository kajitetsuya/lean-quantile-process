/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.EfficiencyGini

/-!
# Differentiability along bounded tilts exactly when `φ ∈ L²(P)`

Let `θ` be a real parameter whose difference quotients along bounded tilts converge,
`(θ(P_{t,h}) - θ(P))/t → P[φh]` as `t → 0` for every `h ∈ 𝓗`, with `φ` measurable, `φ ∈ L¹(P)`
and `Pφ = 0`. Then `θ` is differentiable along bounded tilts (`DiffAlongTilts`, which requires
`θ̇` linear on `𝓗` with `‖θ̇ h‖ ≤ C ‖h‖_{P,2}`) if and only if `φ ∈ L²(P)`; in that case the
derivative is `h ↦ P[φh]`, and it is the only possible one
(`diffAlongTilts_integral_mul_iff`, `exists_diffAlongTilts_iff_memLp`).

* "if": Cauchy–Schwarz, `|P[φh]| ≤ ‖φ‖_{P,2} ‖h‖_{P,2}` (`asympLin_diffAlongTilts`).
* "only if": the limit along `P_{n,h}` identifies `θ̇ h = P[φh]` (`diffAlongTilts_apply_eq`); if
  `Pφ² = ∞`, the centered truncations `h_M = φ 1{|φ| ≤ M} - P[φ 1{|φ| ≤ M}]` (as in the proof of
  `not_isRegular_of_not_memLp`) make `|P[φh]| / ‖h‖_{P,2}` unbounded on `𝓗`
  (`exists_bddScore_lt_abs_integral_mul`), so no constant `C` works.

Applied to the Gini coefficient with `φ_G = giniGrad P` (`gini_exists_diffAlongTilts_iff`) and to the upper expected shortfall with
`φ⁺ = esUpperGrad α P` (`esUpper_exists_diffAlongTilts_iff`), under
the hypotheses of `gini_deriv` and `esUpper_deriv`. The moment forms: `φ_G ∈ L²(P)` iff
`E X₁² < ∞` when `X₁ ≥ 0` (`⇐` without the sign restriction, `memLp_giniGrad_of_memLp`), and `φ⁺ ∈ L²(P)` iff `E[X₊²] < ∞` (`memLp_esUpperGrad_iff`).
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core QuantileProcess.External

variable {P : Measure ℝ} [IsProbabilityMeasure P]

/-! ### The general statement -/

omit [IsProbabilityMeasure P] in
/-- The limit of `(θ(P_{t,h}) - θ(P))/t` identifies the derivative: `θ̇ h = P[φh]` on `𝓗`. -/
theorem diffAlongTilts_apply_eq {θ : Measure ℝ → ℝ} {φ : ℝ → ℝ}
    (hθ : ∀ h, BddScore P h → Tendsto (fun t => (θ (tilt P h t) - θ P) / t) (𝓝[≠] 0)
      (𝓝 (∫ x, φ x * h x ∂P)))
    {θdot : (ℝ → ℝ) → ℝ} (hd : DiffAlongTilts P θ θdot) {h : ℝ → ℝ} (hh : BddScore P h) :
    θdot h = ∫ x, φ x * h x ∂P := by
  rw [tendsto_nhds_unique (hd.2.2.2 h hh) (tendsto_tilt_of_kappa P θ φ hθ hh)]
  simp only [mul_comm]

/-- If `Pφ² = ∞`, then `h ↦ P[φh]` is not bounded for `‖·‖_{P,2}` on `𝓗`: for every `C` some
`h ∈ 𝓗` has `|P[φh]| > C ‖h‖_{P,2}`. -/
theorem exists_bddScore_lt_abs_integral_mul {φ : ℝ → ℝ} (hφm : Measurable φ)
    (hφ1 : Integrable φ P) (hφ0 : ∫ x, φ x ∂P = 0) (hφ2 : ¬ MemLp φ 2 P) (C : ℝ) :
    ∃ h, BddScore P h ∧ C * √(∫ x, h x ^ 2 ∂P) < |∫ x, φ x * h x ∂P| := by
  obtain ⟨h, hh, hpos, hK⟩ := exists_bddScore_ratio_ge hφm hφ1 hφ0 hφ2 (C ^ 2 + 1)
  refine ⟨h, hh, ?_⟩
  set v := ∫ x, h x ^ 2 ∂P
  set a := ∫ x, φ x * h x ∂P
  rw [le_div_iff₀ hpos] at hK
  by_contra hle
  push Not at hle
  have hsq : |a| ^ 2 ≤ (C * √v) ^ 2 := pow_le_pow_left₀ (abs_nonneg a) hle 2
  rw [sq_abs, mul_pow, Real.sq_sqrt hpos.le] at hsq
  nlinarith

/-- **"Only if"**: a parameter differentiable along bounded tilts, with difference quotients
tending to `P[φh]`, has `φ ∈ L²(P)`. -/
theorem memLp_two_of_diffAlongTilts {θ : Measure ℝ → ℝ} {φ : ℝ → ℝ} (hφm : Measurable φ)
    (hφ1 : Integrable φ P) (hφ0 : ∫ x, φ x ∂P = 0)
    (hθ : ∀ h, BddScore P h → Tendsto (fun t => (θ (tilt P h t) - θ P) / t) (𝓝[≠] 0)
      (𝓝 (∫ x, φ x * h x ∂P)))
    {θdot : (ℝ → ℝ) → ℝ} (hd : DiffAlongTilts P θ θdot) : MemLp φ 2 P := by
  by_contra hφ2
  obtain ⟨C, hC⟩ := hd.2.2.1
  obtain ⟨h, hh, hlt⟩ := exists_bddScore_lt_abs_integral_mul hφm hφ1 hφ0 hφ2 C
  have hb := hC h hh
  rw [diffAlongTilts_apply_eq hθ hd hh, Real.norm_eq_abs] at hb
  linarith

/-- **"If"**: for `φ ∈ L²(P)`, `h ↦ P[φh]` is the derivative along bounded tilts. -/
theorem diffAlongTilts_of_memLp_two {θ : Measure ℝ → ℝ} {φ : ℝ → ℝ} (hφ2 : MemLp φ 2 P)
    (hθ : ∀ h, BddScore P h → Tendsto (fun t => (θ (tilt P h t) - θ P) / t) (𝓝[≠] 0)
      (𝓝 (∫ x, φ x * h x ∂P))) :
    DiffAlongTilts P θ (fun h => ∫ x, φ x * h x ∂P) := by
  have hiii : ∀ h, BddScore P h → Tendsto (fun t : ℝ => t⁻¹ • (θ (tilt P h t) - θ P))
      (𝓝[≠] 0) (𝓝 (∫ x, h x • φ x ∂P)) := fun h hh => by
    simpa only [smul_eq_mul] using tendsto_tilt_of_kappa P θ φ hθ hh
  have hd := asympLin_diffAlongTilts (P := P) (ψ := φ) θ hφ2 hiii
  have e : (fun h : ℝ → ℝ => ∫ x, h x • φ x ∂P) = fun h => ∫ x, φ x * h x ∂P := by
    funext h
    simp only [smul_eq_mul, mul_comm]
  rwa [e] at hd

/-- `h ↦ P[φh]` is the derivative along bounded tilts exactly when `φ ∈ L²(P)`. -/
theorem diffAlongTilts_integral_mul_iff {θ : Measure ℝ → ℝ} {φ : ℝ → ℝ} (hφm : Measurable φ)
    (hφ1 : Integrable φ P) (hφ0 : ∫ x, φ x ∂P = 0)
    (hθ : ∀ h, BddScore P h → Tendsto (fun t => (θ (tilt P h t) - θ P) / t) (𝓝[≠] 0)
      (𝓝 (∫ x, φ x * h x ∂P))) :
    DiffAlongTilts P θ (fun h => ∫ x, φ x * h x ∂P) ↔ MemLp φ 2 P :=
  ⟨fun hd => memLp_two_of_diffAlongTilts hφm hφ1 hφ0 hθ hd,
    fun hφ2 => diffAlongTilts_of_memLp_two hφ2 hθ⟩

/-- `θ` is differentiable along bounded tilts (with any derivative) exactly when `φ ∈ L²(P)`. -/
theorem exists_diffAlongTilts_iff_memLp {θ : Measure ℝ → ℝ} {φ : ℝ → ℝ} (hφm : Measurable φ)
    (hφ1 : Integrable φ P) (hφ0 : ∫ x, φ x ∂P = 0)
    (hθ : ∀ h, BddScore P h → Tendsto (fun t => (θ (tilt P h t) - θ P) / t) (𝓝[≠] 0)
      (𝓝 (∫ x, φ x * h x ∂P))) :
    (∃ θdot : (ℝ → ℝ) → ℝ, DiffAlongTilts P θ θdot) ↔ MemLp φ 2 P :=
  ⟨fun ⟨_, hd⟩ => memLp_two_of_diffAlongTilts hφm hφ1 hφ0 hθ hd,
    fun hφ2 => ⟨_, diffAlongTilts_of_memLp_two hφ2 hθ⟩⟩

/-! ### The Gini coefficient -/

theorem measurable_giniGrad : Measurable (giniGrad P) := by
  unfold giniGrad
  exact (measurable_const.mul (gini_measurable_intSurvivalFn.sub measurable_const)).add
    (measurable_const.mul (measurable_id.sub measurable_const))

/-- **The Gini coefficient**: the Gini coefficient is differentiable along bounded tilts
(with any derivative) exactly when `φ_G ∈ L²(P)`. -/
theorem gini_exists_diffAlongTilts_iff (hP1 : Integrable id P) (hμ : 0 < ∫ x, x ∂P) :
    (∃ θdot : (ℝ → ℝ) → ℝ, DiffAlongTilts P giniCoef θdot) ↔ MemLp (giniGrad P) 2 P := by
  obtain ⟨h1, h0, hθ⟩ := gini_deriv hP1 hμ
  exact exists_diffAlongTilts_iff_memLp measurable_giniGrad (memLp_one_iff_integrable.mp h1) h0 hθ

/-- `E X₁² < ∞` gives `φ_G ∈ L²(P)` (no sign restriction). -/
theorem memLp_giniGrad_of_memLp (hP2 : MemLp id 2 P) : MemLp (giniGrad P) 2 P := by
  have hK2 : MemLp (fun x => intSurvivalFn (cdf P) x) 2 P :=
    hP2.of_le gini_measurable_intSurvivalFn.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (isCDF_cdf (P)).abs_intSurvivalFn_le_abs x)
  unfold giniGrad
  exact ((hK2.sub (memLp_const _)).const_mul _).add ((hP2.sub (memLp_const _)).const_mul _)

/-! ### The upper expected shortfall -/

/-- The gradient `φ⁺(x) = ((x - q)₊ - E(X₁ - q)₊)/(1 - α)`, `q = Q(α)`. -/
noncomputable def esUpperGrad (α : ℝ) (P : Measure ℝ) (x : ℝ) : ℝ :=
  (max (x - quantileFn (cdf P) α) 0 - ∫ y, max (y - quantileFn (cdf P) α) 0 ∂P) / (1 - α)

omit [IsProbabilityMeasure P] in
theorem measurable_esUpperGrad (α : ℝ) : Measurable (esUpperGrad α P) :=
  (((measurable_id.sub measurable_const).max measurable_const).sub measurable_const).div_const _

theorem integrable_esUpperGrad (hP1 : Integrable id P) (α : ℝ) :
    Integrable (esUpperGrad α P) P :=
  ((esUpper_integrable_max hP1 _).sub (integrable_const _)).div_const _

theorem integral_esUpperGrad (hP1 : Integrable id P) (α : ℝ) :
    ∫ x, esUpperGrad α P x ∂P = 0 := by
  unfold esUpperGrad
  rw [integral_div, integral_sub (esUpper_integrable_max hP1 _) (integrable_const _), integral_const,
    probReal_univ, one_smul, sub_self, zero_div]

/-- **The upper expected shortfall**: `ES⁺_α` is differentiable along bounded tilts (with any
derivative) exactly when `φ⁺ ∈ L²(P)`. -/
theorem esUpper_exists_diffAlongTilts_iff (hP1 : Integrable id P) (h2 : LeftSecondMoment P)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hQα : ContinuousAt (quantileFn (cdf P)) α) :
    (∃ θdot : (ℝ → ℝ) → ℝ, DiffAlongTilts P (esUpper α) θdot) ↔
      MemLp (esUpperGrad α P) 2 P :=
  exists_diffAlongTilts_iff_memLp (measurable_esUpperGrad α) (integrable_esUpperGrad hP1 α)
    (integral_esUpperGrad hP1 α) (esUpper_deriv hP1 h2 hα hQα)

/-- For `α < 1`, `φ⁺ ∈ L²(P)` iff `E[X₊²] < ∞`. -/
theorem memLp_esUpperGrad_iff {α : ℝ} (hα : α < 1) :
    MemLp (esUpperGrad α P) 2 P ↔ MemLp (fun x => max x 0) 2 P := by
  have hc : 1 - α ≠ 0 := by linarith
  set q := quantileFn (cdf P) α with hq
  set m := ∫ y, max (y - q) 0 ∂P with hm
  have hg : esUpperGrad α P = fun x => (1 - α)⁻¹ * (max (x - q) 0 - m) := by
    funext x
    simp only [esUpperGrad, ← hq, ← hm]
    rw [div_eq_inv_mul]
  rw [hg]
  constructor
  · intro hφ
    have hmax : MemLp (fun x : ℝ => max (x - q) 0) 2 P := by
      have e : (fun x : ℝ => max (x - q) 0) = fun x =>
          (1 - α) * ((1 - α)⁻¹ * (max (x - q) 0 - m)) + m := by
        funext x
        field_simp
        ring
      rw [e]
      exact (hφ.const_mul _).add (memLp_const _)
    have hsum : MemLp (fun x : ℝ => max (x - q) 0 + |q|) 2 P := hmax.add (memLp_const |q|)
    refine hsum.of_le (measurable_id.max measurable_const).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _),
      abs_of_nonneg (by positivity : 0 ≤ max (x - q) 0 + |q|)]
    rcases le_total x 0 with hx | hx
    · rw [max_eq_right hx]
      positivity
    · rw [max_eq_left hx]
      linarith [le_max_left (x - q) 0, le_abs_self q]
  · intro hP2
    have hsum : MemLp (fun x : ℝ => max x 0 + |q|) 2 P := hP2.add (memLp_const |q|)
    have hmax : MemLp (fun y : ℝ => max (y - q) 0) 2 P :=
      hsum.of_le ((measurable_id.sub measurable_const).max measurable_const).aestronglyMeasurable
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _),
            abs_of_nonneg (by positivity : 0 ≤ max x 0 + |q|)]
          rcases le_total (x - q) 0 with hx | hx
          · rw [max_eq_right hx]
            positivity
          · rw [max_eq_left hx]
            linarith [le_max_left x 0, neg_abs_le q])
    exact (hmax.sub (memLp_const _)).const_mul _

end QuantileProcess.IntegratedQuantile
