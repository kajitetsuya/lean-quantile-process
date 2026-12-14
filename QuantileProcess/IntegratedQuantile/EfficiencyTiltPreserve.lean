/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.EfficiencyTilt
import QuantileProcess.IntegratedQuantile.ConvolutionTilt

/-!
# Differentiability along bounded tilts in `A(0, 1)`, and what the tilts preserve

Let `P` be a law on `ℝ` with cdf `F`, `K(x) = ∫_0^x (1 - F)` (`intSurvivalFn (cdf P)`),
`GL_R ∈ L¹(0, 1)` the generalized Lorenz curve of `R` (`genLorenzL1 (cdf R)`), `ψ_x = psiL1 P x`
its influence function, `ι = primL1 : L¹(0, 1) → C([0, 1])` the primitive (so that the
Alexiewicz norm of `f` is `‖ι f‖_∞`), and `P_{t,h} = (1 + t h) P` the bounded tilt by a bounded
mean-zero score `h` (`BddScore P h`, `|h| ≤ S`).

* `diffAlongTilts_comp`: differentiability along bounded tilts is preserved by a continuous
  linear map.
* `diffAlongTilts_primL1_genLorenzL1`: under `E K(X)² < ∞`, `R ↦ ι GL_R` is differentiable along
  bounded tilts at `P`, with derivative `h ↦ ι P[hψ]`; `primL1_integral_smul_psiL1`:
  `ι P[hψ] = P[h ι ψ]`. `exists_diffAlongTilts_primL1_iff`: under (W), `R ↦ ι GL_R` is
  differentiable along bounded tilts iff `E K(X)² < ∞`; `diffAlongTilts_genLorenz_tfae`: the
  three conditions `E K(X)² < ∞`, differentiability in `L¹(0, 1)`, differentiability in
  `A(0, 1)` are equivalent under (W).
* `condW_tilt`: `P_{t,h}` satisfies (W) for every real `t` with `|t| S ≤ 1`.
* `tilt_le_one_add_smul`: `P_{t,h} ≤ (1 + |t| S) P`; consequences: the tilts preserve
  `E X₋² < ∞` (`leftSecondMoment_tilt`), `E |X| < ∞` (`integrable_id_tilt`), (R2)
  (`condC2_tilt`) and `E K(X)² < ∞` (`memLp_intSurvivalFn_tilt`), with
  `1 - F_t ≤ (1 + |t| S) (1 - F)` (`one_sub_cdf_tilt_le`) and `|K_t| ≤ (1 + |t| S) |K|`
  (`abs_intSurvivalFn_tilt_le`).
* `norm_integral_smul_le_sqrt`: `‖P[hψ]‖ ≤ (E‖ψ‖²)^{1/2} ‖h‖_{L²(P)}` for any square-integrable
  `ψ` with values in a Banach space; `asympLin_adjoint`: for `θ̇ h = P[hψ]` and `b* ∈ B*`, the adjoint
  is `θ̇* b* = b* ∘ ψ`: `b* ∘ ψ ∈ L²₀(P)`, `b* θ̇(h) = ⟨b* ∘ ψ, h⟩` for bounded scores `h`,
  `b* ∘ ψ` is the only element of `L²₀(P)` with this property (up to `P`-null sets), and
  `‖θ̇* b*‖² = P(b*ψ)²`. The uniqueness rests on `ae_eq_zero_of_orthogonal_bddScore`.
* `lan_dqm_bound`, `lan_dqm_bound_nat`: the explicit bound in the differentiability in quadratic
  mean of the tilts, `∫ [(dP_{t,h}^{1/2} - dP^{1/2})/t - ½ h dP^{1/2}]² ≤ t² ‖h‖_∞⁴` for
  `|t| ‖h‖_∞ ≤ ½`, and `≤ ‖h‖_∞⁴ / n` at `t = n^{-1/2}`.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core QuantileProcess.External
open scoped ENNReal

/-! ### Composition with a continuous linear map -/

section Comp

variable {B E : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- Differentiability along bounded tilts is preserved by a continuous linear map `Φ`. -/
theorem diffAlongTilts_comp {P : Measure ℝ} {θ : Measure ℝ → B} {θdot : (ℝ → ℝ) → B}
    (hd : DiffAlongTilts P θ θdot) (Φ : B →L[ℝ] E) :
    DiffAlongTilts P (fun R => Φ (θ R)) (fun h => Φ (θdot h)) := by
  obtain ⟨hadd, hsmul, ⟨C, hC⟩, hlim⟩ := hd
  refine ⟨fun h g hh hg => by
      show Φ (θdot (h + g)) = Φ (θdot h) + Φ (θdot g)
      rw [hadd h g hh hg, map_add],
    fun c h hh => by
      show Φ (θdot (c • h)) = c • Φ (θdot h)
      rw [hsmul c h hh, map_smul], ⟨‖Φ‖ * C, fun h hh => ?_⟩, fun h hh => ?_⟩
  · calc ‖Φ (θdot h)‖ ≤ ‖Φ‖ * ‖θdot h‖ := Φ.le_opNorm _
      _ ≤ ‖Φ‖ * (C * √(∫ x, h x ^ 2 ∂P)) := mul_le_mul_of_nonneg_left (hC h hh) (norm_nonneg _)
      _ = ‖Φ‖ * C * √(∫ x, h x ^ 2 ∂P) := by ring
  · refine ((Φ.continuous.tendsto _).comp (hlim h hh)).congr fun n => ?_
    simp only [Function.comp_apply, map_smul, map_sub]

end Comp

/-! ### Differentiability in `A(0, 1)` -/

section Alex

variable {P : Measure ℝ} [IsProbabilityMeasure P]

/-- **Differentiability in `A(0, 1)`**: under `E K(X)² < ∞` (which implies (W)), `R ↦ ι GL_R` is
differentiable along bounded tilts at `P` in `A(0, 1)` (represented by primitives in `C([0, 1])`
through `primL1`), with derivative `h ↦ ι P[hψ]`. -/
theorem diffAlongTilts_primL1_genLorenzL1 (hK : MemLp (fun x => intSurvivalFn (cdf P) x) 2 P) :
    DiffAlongTilts P (fun R => primL1 (genLorenzL1 (cdf R)))
      (fun h => primL1 (∫ x, h x • psiL1 P x ∂P)) :=
  diffAlongTilts_comp (wIntegral_diffAlongTilts_genLorenzL1 hK) primL1

/-- The derivative in `A(0, 1)` in the form `P[h ι ψ]` (Bochner integrals commute with `ι`). -/
theorem primL1_integral_smul_psiL1 (hW : CondW P) {h : ℝ → ℝ} (hh : BddScore P h) :
    primL1 (∫ x, h x • psiL1 P x ∂P) = ∫ x, h x • primL1 (psiL1 P x) ∂P := by
  obtain ⟨C, hC⟩ := hh.2.1
  have hint := (effInt_integral_smul_psiL1_ae_eq hW hh.1 hC).1
  rw [← primL1.integral_comp_comm hint]
  simp only [map_smul]

/-- Under (W), `R ↦ ι GL_R` is differentiable along bounded tilts in `A(0, 1)` (with some
derivative) iff `E K(X)² < ∞`. -/
theorem exists_diffAlongTilts_primL1_iff (hW : CondW P) :
    (∃ θdot : (ℝ → ℝ) → C(unitInterval, ℝ),
      DiffAlongTilts P (fun R => primL1 (genLorenzL1 (cdf R))) θdot) ↔
      MemLp (fun x => intSurvivalFn (cdf P) x) 2 P :=
  ⟨fun ⟨_, hd⟩ => wIntegral_memLp_intSurvivalFn_of_diffAlongTilts_alex hW hd,
    fun hK => ⟨_, diffAlongTilts_primL1_genLorenzL1 hK⟩⟩

/-- Under (W), the following are equivalent: `E K(X)² < ∞`; `R ↦ GL_R` is differentiable along
bounded tilts in `L¹(0, 1)`; `R ↦ ι GL_R` is differentiable along bounded tilts in `A(0, 1)`. -/
theorem diffAlongTilts_genLorenz_tfae (hW : CondW P) :
    [MemLp (fun x => intSurvivalFn (cdf P) x) 2 P,
      ∃ θdot : (ℝ → ℝ) → MeasureTheory.Lp ℝ 1 unifP,
        DiffAlongTilts P (fun R => genLorenzL1 (cdf R)) θdot,
      ∃ θdot : (ℝ → ℝ) → C(unitInterval, ℝ),
        DiffAlongTilts P (fun R => primL1 (genLorenzL1 (cdf R))) θdot].TFAE := by
  tfae_have 1 ↔ 2 := (wIntegral_exists_diffAlongTilts_iff hW).symm
  tfae_have 1 ↔ 3 := (exists_diffAlongTilts_primL1_iff hW).symm
  tfae_finish

end Alex

/-! ### The tilted laws -/

section Tilt

variable {P : Measure ℝ} [IsProbabilityMeasure P] {h : ℝ → ℝ}

/-- **The tilts satisfy (W), for every sign of `t`**: under (W), for a bounded score `h` with
`|h| ≤ S` and `|t| S ≤ 1`, the tilt `P_{t,h}` satisfies (W). The case `t < 0` reduces to `t > 0`
through `P_{t,h} = P_{-t,-h}`. -/
theorem condW_tilt (hW : CondW P) (hh : BddScore P h) {S : ℝ} (hS : ∀ x, |h x| ≤ S)
    {t : ℝ} (htS : |t| * S ≤ 1) [IsProbabilityMeasure (tilt P h t)] :
    CondW (tilt P h t) := by
  rcases le_or_gt 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0] at htS
    exact wIntegral_condW_tilt hW hh hS ht0 htS
  · have hh' := tilt_bddScore_neg hh
    have hS' : ∀ x, |(-h) x| ≤ S := fun x => by simpa using hS x
    have e := gini_tilt_neg (P := P) (h := h) t
    have : IsProbabilityMeasure (tilt P (-h) (-t)) := by rw [← e]; infer_instance
    have k := wIntegral_condW_tilt hW hh' hS' (t := -t) (by linarith)
      (by rw [abs_of_neg ht0] at htS; linarith)
    rw [← e] at k
    exact k

omit [IsProbabilityMeasure P] in
/-- The density bound `1 + t h ≤ 1 + |t| S`. -/
theorem tilt_density_le {S : ℝ} (hS : ∀ x, |h x| ≤ S) (t : ℝ) (x : ℝ) :
    1 + t * h x ≤ 1 + |t| * S := by
  have h1 : t * h x ≤ |t * h x| := le_abs_self _
  rw [abs_mul] at h1
  nlinarith [mul_le_mul_of_nonneg_left (hS x) (abs_nonneg t)]

omit [IsProbabilityMeasure P] in
/-- **`P_{t,h} ≤ (1 + |t| S) P`** as measures, for `|h| ≤ S`. -/
theorem tilt_le_one_add_smul {S : ℝ} (hS : ∀ x, |h x| ≤ S) (t : ℝ) :
    tilt P h t ≤ ENNReal.ofReal (1 + |t| * S) • P := by
  rw [tilt, ← withDensity_const]
  exact withDensity_mono (ae_of_all _ fun x =>
    ENNReal.ofReal_le_ofReal (tilt_density_le hS t x))

omit [IsProbabilityMeasure P] in
/-- The tilts preserve `E X₋² < ∞`. -/
theorem leftSecondMoment_tilt (h2 : LeftSecondMoment P) {S : ℝ}
    (hS : ∀ x, |h x| ≤ S) (t : ℝ) : LeftSecondMoment (tilt P h t) :=
  MemLp.of_measure_le_smul ENNReal.ofReal_ne_top (tilt_le_one_add_smul hS t) h2

omit [IsProbabilityMeasure P] in
/-- The tilts preserve `E |X| < ∞`. -/
theorem integrable_id_tilt (h1 : Integrable id P) {S : ℝ} (hS : ∀ x, |h x| ≤ S) (t : ℝ) :
    Integrable id (tilt P h t) :=
  Integrable.of_measure_le_smul ENNReal.ofReal_ne_top (tilt_le_one_add_smul hS t) h1

/-- `0 ≤ 1 - F_t ≤ (1 + |t| S) (1 - F)`, `F_t` the cdf of `P_{t,h}`, for `|h| ≤ S`,
`|t| S ≤ 1`. -/
theorem one_sub_cdf_tilt_le (hh : BddScore P h) {S : ℝ} (hS : ∀ x, |h x| ≤ S) {t : ℝ}
    (htS : |t| * S ≤ 1) [IsProbabilityMeasure (tilt P h t)] (x : ℝ) :
    0 ≤ 1 - cdf (tilt P h t) x ∧
      1 - cdf (tilt P h t) x ≤ (1 + |t| * S) * (1 - cdf P x) := by
  have hpos : ∀ x, 0 ≤ 1 + t * h x := fun x => by
    have h1 := neg_abs_le (t * h x)
    rw [abs_mul] at h1
    nlinarith [mul_le_mul_of_nonneg_left (hS x) (abs_nonneg t)]
  have hGc : IsCDF (cdf (tilt P h t)) := isCDF_cdf _
  refine ⟨hGc.fbar_nonneg x, ?_⟩
  rw [effInt_cdf_tilt hh.1 hS hpos x]
  have hb := wIntegral_abs_tiltH_le_fbar hh hS x
  have hF := isCDF_cdf P
  have ha : 0 ≤ 1 - cdf P x := hF.fbar_nonneg x
  have h1 : -(t * effInt_tiltH P h x) ≤ |t| * (S * (1 - cdf P x)) := by
    calc -(t * effInt_tiltH P h x) ≤ |t * effInt_tiltH P h x| := neg_le_abs _
      _ = |t| * |effInt_tiltH P h x| := abs_mul _ _
      _ ≤ |t| * (S * (1 - cdf P x)) := mul_le_mul_of_nonneg_left hb (abs_nonneg t)
  nlinarith

/-- The tilts preserve (R2): `∫_0^∞ (1 - F_t)^{3/2} ≤ (1 + |t| S)^{3/2} ∫_0^∞ (1 - F)^{3/2} < ∞`. -/
theorem condC2_tilt (hC2 : CondC2 P) (hh : BddScore P h) {S : ℝ}
    (hS : ∀ x, |h x| ≤ S) {t : ℝ} (htS : |t| * S ≤ 1) [IsProbabilityMeasure (tilt P h t)] :
    CondC2 (tilt P h t) := by
  have hGc : IsCDF (cdf (tilt P h t)) := isCDF_cdf _
  have hc0 : 0 ≤ 1 + |t| * S := by
    have := (abs_nonneg (h 0)).trans (hS 0)
    positivity
  unfold CondC2
  refine (hC2.const_mul ((1 + |t| * S) ^ ((3 : ℝ) / 2))).mono'
    (((measurable_const.sub hGc.mono.measurable).pow_const _).aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  obtain ⟨h0, h1⟩ := one_sub_cdf_tilt_le hh hS htS x
  have hF := isCDF_cdf P
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h0 _),
    ← Real.mul_rpow hc0 (hF.fbar_nonneg x)]
  exact Real.rpow_le_rpow h0 h1 (by norm_num)

/-- `|K_G(x)| ≤ c |K_F(x)|` when `1 - G ≤ c (1 - F)` (`F`, `G` cdfs). -/
theorem abs_intSurvivalFn_le_of_one_sub_le {F G : ℝ → ℝ} (hF : IsCDF F) (hG : IsCDF G) {c : ℝ}
    (hGF : ∀ x, 1 - G x ≤ c * (1 - F x)) (x : ℝ) :
    |intSurvivalFn G x| ≤ c * |intSurvivalFn F x| := by
  have hFi := hF.intervalIntegrable_fbar
  have hGi := hG.intervalIntegrable_fbar
  rcases le_total 0 x with hx | hx
  · have hKG := hG.intSurvivalFn_nonneg hx
    have hKF := hF.intSurvivalFn_nonneg hx
    rw [abs_of_nonneg hKG, abs_of_nonneg hKF]
    unfold intSurvivalFn
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hx (hGi 0 x) ((hFi 0 x).const_mul c)
      fun y _ => hGF y
  · have e : ∀ H : ℝ → ℝ, intSurvivalFn H x = -∫ y in x..0, (1 - H y) := fun H =>
      intervalIntegral.integral_symm _ _
    have nG : 0 ≤ ∫ y in x..0, (1 - G y) :=
      intervalIntegral.integral_nonneg hx fun y _ => hG.fbar_nonneg y
    have nF : 0 ≤ ∫ y in x..0, (1 - F y) :=
      intervalIntegral.integral_nonneg hx fun y _ => hF.fbar_nonneg y
    rw [e G, e F, abs_neg, abs_neg, abs_of_nonneg nG, abs_of_nonneg nF,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hx (hGi x 0) ((hFi x 0).const_mul c)
      fun y _ => hGF y

/-- `|K_t(x)| ≤ (1 + |t| S) |K(x)|`, `K_t(x) = ∫_0^x (1 - F_t)`. -/
theorem abs_intSurvivalFn_tilt_le (hh : BddScore P h) {S : ℝ} (hS : ∀ x, |h x| ≤ S) {t : ℝ}
    (htS : |t| * S ≤ 1) [IsProbabilityMeasure (tilt P h t)] (x : ℝ) :
    |intSurvivalFn (cdf (tilt P h t)) x| ≤ (1 + |t| * S) * |intSurvivalFn (cdf P) x| :=
  abs_intSurvivalFn_le_of_one_sub_le (isCDF_cdf _) (isCDF_cdf _)
    (fun y => (one_sub_cdf_tilt_le hh hS htS y).2) x

/-- The tilts preserve `E K(X)² < ∞`: `P_{t,h} K_t² ≤ (1 + |t| S)³ P K²`. -/
theorem memLp_intSurvivalFn_tilt (hK : MemLp (fun x => intSurvivalFn (cdf P) x) 2 P)
    (hh : BddScore P h) {S : ℝ} (hS : ∀ x, |h x| ≤ S) {t : ℝ} (htS : |t| * S ≤ 1)
    [IsProbabilityMeasure (tilt P h t)] :
    MemLp (fun x => intSurvivalFn (cdf (tilt P h t)) x) 2 (tilt P h t) := by
  have hK' : MemLp (fun x => intSurvivalFn (cdf P) x) 2 (tilt P h t) :=
    MemLp.of_measure_le_smul ENNReal.ofReal_ne_top (tilt_le_one_add_smul hS t) hK
  refine (hK'.const_mul (1 + |t| * S)).mono
    (isCDF_cdf (tilt P h t)).continuous_intSurvivalFn.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  have hc0 : 0 ≤ 1 + |t| * S := by
    have := (abs_nonneg (h 0)).trans (hS 0)
    positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc0]
  exact abs_intSurvivalFn_tilt_le hh hS htS x

end Tilt

/-! ### The constant and the adjoint of an asymptotically linear derivative -/

section Adjoint

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  [MeasurableSpace B] [BorelSpace B] {P : Measure ℝ} [IsProbabilityMeasure P] {ψ : ℝ → B}

omit [CompleteSpace B] [MeasurableSpace B] [BorelSpace B] in
/-- **The constant**: `‖P[hψ]‖ ≤ (E‖ψ‖²)^{1/2} (Ph²)^{1/2}`. -/
theorem norm_integral_smul_le_sqrt (hψ2 : MemLp ψ 2 P) {h : ℝ → ℝ} (hh : BddScore P h) :
    ‖∫ x, h x • ψ x ∂P‖ ≤ √(∫ x, ‖ψ x‖ ^ 2 ∂P) * √(∫ x, h x ^ 2 ∂P) := by
  have hcs := asympLin_sq_integral_mul_le (hh.memLp 2).norm hψ2.norm
  have e1 : ∫ x, ‖h x‖ ^ 2 ∂P = ∫ x, h x ^ 2 ∂P := by
    congr 1; funext x; rw [Real.norm_eq_abs, sq_abs]
  rw [e1] at hcs
  calc ‖∫ x, h x • ψ x ∂P‖ ≤ ∫ x, ‖h x‖ * ‖ψ x‖ ∂P := by
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        simp [norm_smul]
    _ ≤ |∫ x, ‖h x‖ * ‖ψ x‖ ∂P| := le_abs_self _
    _ ≤ √((∫ x, h x ^ 2 ∂P) * ∫ x, ‖ψ x‖ ^ 2 ∂P) := Real.abs_le_sqrt hcs
    _ = √(∫ x, ‖ψ x‖ ^ 2 ∂P) * √(∫ x, h x ^ 2 ∂P) := by
        rw [Real.sqrt_mul (integral_nonneg fun x => sq_nonneg _), mul_comm]

/-- An element `d ∈ L²(P)` with `P d = 0` and `P[h d] = 0` for every bounded score `h` vanishes
`P`-a.e. (the bounded scores are dense in `L²₀(P)`). -/
theorem ae_eq_zero_of_orthogonal_bddScore {d : ℝ → ℝ} (hdm : Measurable d)
    (hd2 : MemLp d 2 P) (hd0 : ∫ x, d x ∂P = 0)
    (horth : ∀ h, BddScore P h → ∫ x, h x * d x ∂P = 0) : d =ᵐ[P] 0 := by
  set S : ℕ → Set ℝ := fun M => {x | |d x| ≤ M} with hSdef
  have hSm : ∀ M, MeasurableSet (S M) := fun M =>
    measurableSet_le (f := fun x => |d x|) (by fun_prop) measurable_const
  have hM : ∀ M : ℕ, ∀ᵐ x ∂P, (S M).indicator (fun y => d y ^ 2) x = 0 := by
    intro M
    set f : ℝ → ℝ := (S M).indicator d with hfdef
    have hfm : Measurable f := hdm.indicator (hSm M)
    have hfb : ∀ x, |f x| ≤ M := by
      intro x
      by_cases hx : x ∈ S M
      · rw [hfdef, indicator_of_mem hx]; exact hx
      · rw [hfdef, indicator_of_notMem hx, abs_zero]; exact Nat.cast_nonneg M
    have hf2 : MemLp f 2 P := MemLp.of_bound hfm.aestronglyMeasurable M
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hfb x)
    have hfi : Integrable f P := hf2.integrable one_le_two
    set c := ∫ x, f x ∂P with hc
    have hMs : BddScore P (fun x => f x - c) := by
      refine ⟨hfm.sub_const _, ⟨M + |c|, fun x => ?_⟩, ?_⟩
      · exact (abs_sub _ _).trans (add_le_add (hfb x) le_rfl)
      · rw [integral_sub hfi (integrable_const c)]
        simp [hc]
    have hfd : ∀ x, f x * d x = (S M).indicator (fun y => d y ^ 2) x := by
      intro x
      by_cases hx : x ∈ S M
      · rw [hfdef, indicator_of_mem hx, indicator_of_mem hx, sq]
      · rw [hfdef, indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
    have hcov : ∫ x, (f x - c) * d x ∂P = ∫ x, (S M).indicator (fun y => d y ^ 2) x ∂P := by
      have e : ∀ x, (f x - c) * d x = f x * d x - c * d x := fun x => by ring
      simp_rw [e]
      have i1 : Integrable (fun x => f x * d x) P := hf2.integrable_mul hd2
      have i2 : Integrable (fun x => c * d x) P := (hd2.integrable one_le_two).const_mul c
      rw [integral_sub i1 i2, integral_const_mul, hd0, mul_zero, sub_zero]
      simp_rw [hfd]
    have h0 : ∫ x, (S M).indicator (fun y => d y ^ 2) x ∂P = 0 := by
      rw [← hcov]; exact horth _ hMs
    have hint : Integrable (fun x => (S M).indicator (fun y => d y ^ 2) x) P :=
      hd2.integrable_sq.indicator (hSm M)
    exact (integral_eq_zero_iff_of_nonneg
      (fun x => indicator_nonneg (fun y _ => sq_nonneg (d y)) x) hint).mp h0
  filter_upwards [ae_all_iff.mpr hM] with x hx
  have hmem : x ∈ S ⌈|d x|⌉₊ := show |d x| ≤ _ from Nat.le_ceil _
  have := hx ⌈|d x|⌉₊
  rw [indicator_of_mem hmem] at this
  simpa using this

/-- **The adjoint `θ̇* b* = b* ∘ ψ`**: for `θ̇ h = P[hψ]` with `ψ` Borel, square integrable and
centered, and `b* ∈ B*`: `b* ∘ ψ ∈ L²₀(P)`, `b* θ̇(h) = P[h · b* ∘ ψ]` for every bounded score
`h`, `b* ∘ ψ` is the unique element of `L²₀(P)` with this property (up to `P`-null sets), and
`‖θ̇* b*‖² = P(b*ψ)²`. -/
theorem asympLin_adjoint (hψm : Measurable ψ) (hψ2 : MemLp ψ 2 P)
    (hψ0 : ∫ x, ψ x ∂P = 0) (b : StrongDual ℝ B) :
    Measurable (fun x => b (ψ x)) ∧ MemLp (fun x => b (ψ x)) 2 P ∧ ∫ x, b (ψ x) ∂P = 0 ∧
    (∀ h, BddScore P h → b (∫ x, h x • ψ x ∂P) = ∫ x, h x * b (ψ x) ∂P) ∧
    (∀ g : ℝ → ℝ, Measurable g → MemLp g 2 P → ∫ x, g x ∂P = 0 →
      (∀ h, BddScore P h → b (∫ x, h x • ψ x ∂P) = ∫ x, h x * g x ∂P) →
      g =ᵐ[P] fun x => b (ψ x)) ∧
    adjNormSq P (fun h => ∫ x, h x • ψ x ∂P) b = ∫ x, b (ψ x) ^ 2 ∂P := by
  have hgm : Measurable fun x => b (ψ x) := b.continuous.measurable.comp hψm
  have hg2 : MemLp (fun x => b (ψ x)) 2 P := b.comp_memLp' hψ2
  have hg0 : ∫ x, b (ψ x) ∂P = 0 := by
    rw [b.integral_comp_comm (hψ2.integrable one_le_two), hψ0, map_zero]
  have hrep : ∀ h, BddScore P h → b (∫ x, h x • ψ x ∂P) = ∫ x, h x * b (ψ x) ∂P :=
    fun h hh => asympLin_dual_integral_smul hψ2 hh b
  refine ⟨hgm, hg2, hg0, hrep, fun g hgm' hg2' hg0' hg => ?_, asympLin_adjNormSq hψm hψ2 hψ0 b⟩
  have hd := ae_eq_zero_of_orthogonal_bddScore (P := P) (d := fun x => g x - b (ψ x))
    (hgm'.sub hgm) (hg2'.sub hg2) (by rw [integral_sub (hg2'.integrable one_le_two)
      (hg2.integrable one_le_two), hg0', hg0, sub_zero])
    (fun h hh => by
      have i1 : Integrable (fun x => h x * g x) P := (hh.memLp 2).integrable_mul hg2'
      have i2 : Integrable (fun x => h x * b (ψ x)) P := (hh.memLp 2).integrable_mul hg2
      have e : ∀ x, h x * (g x - b (ψ x)) = h x * g x - h x * b (ψ x) := fun x => by ring
      simp_rw [e]
      rw [integral_sub i1 i2, ← hg h hh, ← hrep h hh, sub_self])
  filter_upwards [hd] with x hx
  simpa [sub_eq_zero] using hx

end Adjoint

/-! ### Differentiability in quadratic mean: the explicit bound -/

section LAN

variable {P : Measure ℝ} [IsProbabilityMeasure P] {h : ℝ → ℝ}

/-- **The explicit DQM bound**: for a bounded score `h`, `t ≠ 0` and `|t| ‖h‖_∞ ≤ ½`,
`∫ [(dP_{t,h}^{1/2} - dP^{1/2})/t - ½ h dP^{1/2}]² = ∫ ((√(1 + t h) - 1)/t - h/2)² dP
≤ t² ‖h‖_∞⁴`; the pointwise step is `|√(1 + y) - 1 - y/2| ≤ y²` (for `y ≥ -1`). -/
theorem lan_dqm_bound (hh : BddScore P h) {t : ℝ} (ht0 : t ≠ 0)
    (ht : |t| * supNorm h ≤ 1 / 2) :
    ∫ x, ((√(1 + t * h x) - 1) / t - h x / 2) ^ 2 ∂P ≤ t ^ 2 * supNorm h ^ 4 ∧
    ∀ y : ℝ, -1 ≤ y → |√(1 + y) - 1 - y / 2| ≤ y ^ 2 :=
  ⟨tilt_dqm_bound hh ht0 ht, fun _ hy => abs_sqrt_one_add_sub_le hy⟩

/-- **The DQM bound along `t = n^{-1/2}`** (the form of (3.11.10) in van der Vaart and Wellner):
for `n ≥ 4 ‖h‖_∞²`, `n > 0`, `∫ (√n (√(1 + h/√n) - 1) - h/2)² dP ≤ ‖h‖_∞⁴ / n`. -/
theorem lan_dqm_bound_nat (hh : BddScore P h) {n : ℕ} (hn0 : 0 < n)
    (hn : 4 * supNorm h ^ 2 ≤ n) :
    ∫ x, (√(n : ℝ) * (√(1 + (√(n : ℝ))⁻¹ * h x) - 1) - h x / 2) ^ 2 ∂P ≤
      supNorm h ^ 4 / n := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnr
  have hS0 := supNorm_nonneg hh
  have ht0 : (√(n : ℝ))⁻¹ ≠ 0 := inv_ne_zero hsq.ne'
  have ht : |(√(n : ℝ))⁻¹| * supNorm h ≤ 1 / 2 := by
    rw [abs_of_pos (inv_pos.mpr hsq), inv_mul_le_iff₀ hsq]
    have h2 : 2 * supNorm h ≤ √(n : ℝ) := by
      rw [show 2 * supNorm h = √((2 * supNorm h) ^ 2) from
        (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_le_sqrt (by nlinarith)
    linarith
  have hb := tilt_dqm_bound hh ht0 ht
  have e : ∀ x, (√(1 + (√(n : ℝ))⁻¹ * h x) - 1) / (√(n : ℝ))⁻¹ - h x / 2 =
      √(n : ℝ) * (√(1 + (√(n : ℝ))⁻¹ * h x) - 1) - h x / 2 := fun x => by
    rw [div_inv_eq_mul, mul_comm]
  simp_rw [e] at hb
  refine hb.trans_eq ?_
  rw [inv_pow, Real.sq_sqrt hnr.le]
  field_simp

end LAN

end QuantileProcess.IntegratedQuantile
