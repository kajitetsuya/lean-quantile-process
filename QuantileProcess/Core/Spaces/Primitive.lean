/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.Core.Cdf.Law
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The primitive `JG̃` of a modified cdf

* `hIdx x u = h_x(u)`: the index functions, `h_{-∞} = 0`, `h_x(u) = u ∧ x - x 1{x < 0}` for
  real `x`, `h_∞(u) = u`, written through clamps so that continuity in `x ∈ EReal` is evident;
  `hC u = h_·(u) ∈ C(EReal, ℝ)`.
* `meanC μ = (x ↦ ∫ h_x dμ) ∈ C(EReal, ℝ)` for an integrable law `μ` (junk `0` otherwise).
* `prim G = JG̃ = -meanC (law of Q_G)`: for `IsIntegrableCDF G`, the primitive
  `(JG̃)(x) = ∫_{-∞}^x (G(t) - 1{t ≥ 0}) dt` extended continuously to `EReal`; it vanishes at
  `-∞`, equals minus the mean at `+∞`, and determines `G` (`eq_of_prim_eq`).
* `integral_Iic_cdf`: Tonelli, `∫_{-∞}^x P(X₀ ≤ t) dt = E (x - X₀)₊`.
-/

namespace QuantileProcess.Core

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### The index functions -/

/-- `clampE x a b = max a (min x b)` as a real number, for `x ∈ EReal`. -/
noncomputable def clampE (x : EReal) (a b : ℝ) : ℝ := (max (a : EReal) (min x b)).toReal

theorem clampE_coe {x a b : ℝ} : clampE x a b = max a (min x b) := by
  simp only [clampE]
  rw [← EReal.coe_strictMono.monotone.map_min, ← EReal.coe_strictMono.monotone.map_max,
    EReal.toReal_coe]

@[simp] theorem clampE_bot {a b : ℝ} : clampE ⊥ a b = a := by simp [clampE]

theorem clampE_top {a b : ℝ} (hab : a ≤ b) : clampE ⊤ a b = b := by
  simp [clampE, EReal.coe_le_coe_iff.mpr hab]

theorem continuous_clampE (a b : ℝ) (hab : a ≤ b) : Continuous fun x : EReal => clampE x a b := by
  have hc : Continuous fun x : EReal => max (a : EReal) (min x b) :=
    continuous_const.max (continuous_id.min continuous_const)
  refine continuous_iff_continuousAt.mpr fun x => ?_
  refine (EReal.continuousOn_toReal.continuousAt ?_).comp hc.continuousAt
  have h1 : (a : EReal) ≤ max (a : EReal) (min x b) := le_max_left _ _
  have h2 : max (a : EReal) (min x b) ≤ b := max_le (EReal.coe_le_coe_iff.mpr hab) (min_le_right _ _)
  refine IsOpen.mem_nhds (isOpen_compl_iff.mpr (Set.toFinite _).isClosed) ?_
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
  exact ⟨ne_bot_of_le_ne_bot (EReal.coe_ne_bot a) h1, ne_top_of_le_ne_top (EReal.coe_ne_top b) h2⟩

/-- The index function `h_x(u)`. -/
noncomputable def hIdx (x : EReal) (u : ℝ) : ℝ :=
  clampE x 0 (max u 0) + (min u 0 - clampE x (min u 0) 0)

@[simp] theorem hIdx_bot (u : ℝ) : hIdx ⊥ u = 0 := by simp [hIdx]

@[simp] theorem hIdx_top (u : ℝ) : hIdx ⊤ u = u := by
  simp only [hIdx, clampE_top (le_max_right u 0), clampE_top (min_le_right u 0)]
  rcases le_total u 0 with h | h <;> simp [h]

/-- For real `x`, `h_x(u) = u ∧ x - x 1{x < 0}`. -/
theorem hIdx_coe (x u : ℝ) : hIdx x u = min u x - if x < 0 then x else 0 := by
  simp only [hIdx, clampE_coe]
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem continuous_hIdx (u : ℝ) : Continuous fun x : EReal => hIdx x u :=
  (continuous_clampE 0 (max u 0) (le_max_right u 0)).add
    (continuous_const.sub (continuous_clampE (min u 0) 0 (min_le_right u 0)))

/-- `|h_x(u) - h_x(v)| ≤ |u - v|`. -/
theorem abs_hIdx_sub_le (x : EReal) (u v : ℝ) : |hIdx x u - hIdx x v| ≤ |u - v| := by
  induction x using EReal.rec with
  | bot => simp
  | top => simp
  | coe x =>
    rw [hIdx_coe, hIdx_coe]
    rw [abs_le]
    constructor <;> (rw [min_def, min_def]; split_ifs <;>
      first | (rw [abs_eq_max_neg, max_def]; split_ifs <;> linarith))

/-- The envelope bound `|h_x(u)| ≤ |u|`. -/
theorem abs_hIdx_le (x : EReal) (u : ℝ) : |hIdx x u| ≤ |u| := by
  have h := abs_hIdx_sub_le x u 0
  have h0 : hIdx x 0 = 0 := by
    induction x using EReal.rec with
    | bot => simp
    | top => simp
    | coe x =>
      rw [hIdx_coe]
      rcases lt_or_ge x 0 with hx | hx
      · rw [ite_eq_left hx, min_eq_right hx.le]; ring
      · rw [ite_eq_right (not_lt.mpr hx), min_eq_left hx]; ring
  rwa [h0, sub_zero, sub_zero] at h

theorem continuous_hIdx_right (x : EReal) : Continuous (hIdx x) :=
  LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun u v => by
    simpa [Real.dist_eq] using abs_hIdx_sub_le x u v)

/-- `h_·(u)` as an element of `C(EReal, ℝ)`. -/
noncomputable def hC (u : ℝ) : C(EReal, ℝ) := ⟨fun x => hIdx x u, continuous_hIdx u⟩

@[simp] theorem hC_apply (u : ℝ) (x : EReal) : hC u x = hIdx x u := rfl

theorem continuous_hC : Continuous hC := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun u v => ?_)
  rw [NNReal.coe_one, one_mul]
  refine (ContinuousMap.dist_le dist_nonneg).mpr fun x => ?_
  simpa [Real.dist_eq] using abs_hIdx_sub_le x u v

/-! ### The mean primitive of a law -/

open Classical in
/-- The mean `x ↦ ∫ h_x dμ`, continuous on `EReal` when `μ` has a finite first moment (junk `0`
otherwise). -/
noncomputable def meanC (μ : Measure ℝ) : C(EReal, ℝ) :=
  if h : Integrable id μ then
    ⟨fun x => ∫ y, hIdx x y ∂μ, continuous_of_dominated
      (fun x => (continuous_hIdx_right x).measurable.aestronglyMeasurable)
      (fun x => ae_of_all _ fun y => by
        rw [Real.norm_eq_abs]
        exact abs_hIdx_le x y)
      h.abs (ae_of_all _ fun y => continuous_hIdx y)⟩
  else 0

theorem meanC_apply {μ : Measure ℝ} (h : Integrable id μ) (x : EReal) :
    meanC μ x = ∫ y, hIdx x y ∂μ := by
  rw [meanC, dite_eq_left h]
  rfl

theorem meanC_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X₀ : Ω → ℝ}
    (hX₀ : Integrable X₀ P) (hm : Measurable X₀) (x : EReal) :
    meanC (P.map X₀) x = ∫ ω, hIdx x (X₀ ω) ∂P := by
  rw [meanC_apply ((integrable_map_measure aestronglyMeasurable_id hm.aemeasurable).mpr hX₀),
    integral_map hm.aemeasurable (continuous_hIdx_right x).aestronglyMeasurable]

/-! ### Tonelli for the integrated cdf -/

section Tonelli

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem ite_le_eq_indicator (u : ℝ) :
    (fun t : ℝ => if u ≤ t then (1 : ℝ) else 0) = (Ici u).indicator fun _ => 1 := by
  funext t
  simp [Set.indicator, mem_Ici]

/-- `∫_{-∞}^x 1{u ≤ t} dt = (x - u)₊`. -/
theorem integral_Iic_indicator (x u : ℝ) :
    ∫ t in Iic x, (if u ≤ t then (1 : ℝ) else 0) = max (x - u) 0 := by
  rw [ite_le_eq_indicator, integral_indicator_const _ measurableSet_Ici,
    measureReal_restrict_apply measurableSet_Ici, Ici_inter_Iic, Real.volume_real_Icc,
    smul_eq_mul, mul_one]

theorem integrableOn_Iic_indicator (x u : ℝ) :
    IntegrableOn (fun t : ℝ => if u ≤ t then (1 : ℝ) else 0) (Iic x) := by
  rw [ite_le_eq_indicator, IntegrableOn, integrable_indicator_iff measurableSet_Ici]
  refine integrableOn_const ?_
  rw [Measure.restrict_apply measurableSet_Ici, Ici_inter_Iic]
  exact measure_Icc_lt_top.ne

theorem ofReal_max_sub (a : ℝ) : ENNReal.ofReal a = ENNReal.ofReal (max a 0) := by
  rcases le_total a 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
  · rw [max_eq_left h]

/-- Tonelli: `∫_{-∞}^x F(t) dt = E[(x - X₀)₊]`, both finite when `X₀` is integrable. -/
theorem integral_Iic_cdf {X₀ : Ω → ℝ} (hX₀ : Integrable X₀ P) (hm : Measurable X₀) (x : ℝ) :
    IntegrableOn (fun t => P.real {ω | X₀ ω ≤ t}) (Iic x) ∧
      ∫ t in Iic x, P.real {ω | X₀ ω ≤ t} = ∫ ω, max (x - X₀ ω) 0 ∂P := by
  have hset : ∀ t, MeasurableSet {ω | X₀ ω ≤ t} := fun t => measurableSet_le hm measurable_const
  have hpos : Integrable (fun ω => max (x - X₀ ω) 0) P :=
    ((integrable_const x).sub hX₀).pos_part
  set g : ℝ → Ω → ℝ≥0∞ := fun t ω => {ω | X₀ ω ≤ t}.indicator 1 ω with hg
  have hf : Measurable (Function.uncurry g) := by
    have : Function.uncurry g = {p : ℝ × Ω | X₀ p.2 ≤ p.1}.indicator 1 := by
      funext p
      simp [hg, Function.uncurry, Set.indicator_apply]
    rw [this]
    exact measurable_one.indicator (measurableSet_le (hm.comp measurable_snd) measurable_fst)
  have h2 : ∀ ω, ∫⁻ t in Iic x, g t ω = ENNReal.ofReal (max (x - X₀ ω) 0) := by
    intro ω
    have : (fun t => g t ω) = (Ici (X₀ ω)).indicator 1 := by
      funext t
      simp [hg, Set.indicator_apply, mem_Ici]
    rw [this, lintegral_indicator_one measurableSet_Ici, Measure.restrict_apply measurableSet_Ici,
      Ici_inter_Iic, Real.volume_Icc, ofReal_max_sub]
  have hlin : ∫⁻ t in Iic x, P {ω | X₀ ω ≤ t} =
      ∫⁻ ω, ENNReal.ofReal (max (x - X₀ ω) 0) ∂P := by
    calc ∫⁻ t in Iic x, P {ω | X₀ ω ≤ t} = ∫⁻ t in Iic x, ∫⁻ ω, g t ω ∂P := by
          refine lintegral_congr fun t => ?_
          simp only [hg]
          rw [lintegral_indicator_one (hset t)]
      _ = ∫⁻ ω, (∫⁻ t in Iic x, g t ω) ∂P := lintegral_lintegral_swap hf.aemeasurable
      _ = ∫⁻ ω, ENNReal.ofReal (max (x - X₀ ω) 0) ∂P := lintegral_congr h2
  have hofReal : ∀ t, ENNReal.ofReal (P.real {ω | X₀ ω ≤ t}) = P {ω | X₀ ω ≤ t} := fun t => by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hmeasF : Measurable fun t => P.real {ω | X₀ ω ≤ t} :=
    Monotone.measurable fun s t hst => measureReal_mono fun ω (h : X₀ ω ≤ s) => h.trans hst
  have hfin : ∫⁻ t in Iic x, ENNReal.ofReal (P.real {ω | X₀ ω ≤ t}) < ⊤ := by
    simp_rw [hofReal]
    rw [hlin]
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => le_max_right _ _)).mp hpos.2
  have hint : IntegrableOn (fun t => P.real {ω | X₀ ω ≤ t}) (Iic x) :=
    ⟨hmeasF.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun t => measureReal_nonneg)).mpr hfin⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun t => measureReal_nonneg)
      hmeasF.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (f := fun ω => max (x - X₀ ω) 0)
      (ae_of_all _ fun ω => le_max_right _ _) hpos.aestronglyMeasurable]
  simp_rw [hofReal]
  rw [hlin]

end Tonelli

/-! ### The primitive `JG̃` -/

variable {G : ℝ → ℝ}

/-- The primitive `JG̃ ∈ C(EReal, ℝ)` of the modified cdf `G̃ = G - 1{· ≥ 0}`, meaningful for
`IsIntegrableCDF G` (junk `0` when the quantile is not integrable). -/
noncomputable def prim (G : ℝ → ℝ) : C(EReal, ℝ) := -meanC (unifP.map (quantileMk G))

theorem prim_apply (hG : IsIntegrableCDF G) (x : EReal) :
    prim G x = -∫ u, hIdx x (quantileMk G u) ∂unifP := by
  rw [prim, ContinuousMap.neg_apply, meanC_map hG.integrable_quantileMk (measurable_quantileMk G)]

/-- `JG̃` vanishes at `-∞`, so `G̃ ∈ A`. -/
@[simp] theorem prim_bot (G : ℝ → ℝ) : prim G ⊥ = 0 := by
  by_cases h : Integrable id (unifP.map (quantileMk G))
  · simp [prim, meanC_apply h]
  · simp [prim, meanC, dite_eq_right h]

/-- `(JG̃)(+∞)` is minus the mean `∫_0^1 Q_G`. -/
theorem prim_top (hG : IsIntegrableCDF G) : prim G ⊤ = -intQuantileFn G 1 := by
  simp [prim_apply hG, hG.intQuantileFn_one]

theorem hIdx_coe_eq (x u : ℝ) : hIdx x u = max x 0 - max (x - u) 0 := by
  rw [hIdx_coe]
  simp only [max_def, min_def]
  split_ifs <;> linarith

/-- For real `x`, `G` is integrable on `(-∞, x]` and `(JG̃)(x) = ∫_{-∞}^x G̃`. -/
theorem prim_coe (hG : IsIntegrableCDF G) (x : ℝ) :
    IntegrableOn G (Iic x) ∧ prim G x = ∫ t in Iic x, modCdf G t := by
  obtain ⟨hint, heq⟩ := integral_Iic_cdf hG.integrable_quantileMk (measurable_quantileMk G) x
  have hcdf : (fun t => unifP.real {u | quantileMk G u ≤ t}) = G :=
    funext hG.1.unifP_real_quantileMk_le
  rw [hcdf] at hint heq
  refine ⟨hint, ?_⟩
  have hmax : Integrable (fun u => max (x - quantileMk G u) 0) unifP :=
    ((integrable_const x).sub hG.integrable_quantileMk).pos_part
  simp only [modCdf]
  rw [integral_sub hint (integrableOn_Iic_indicator x 0), heq, integral_Iic_indicator,
    prim_apply hG]
  simp only [hIdx_coe_eq]
  rw [integral_sub (integrable_const _) hmax, integral_const]
  simp

/-- `(JG)(x) = (JG̃)(x) + x₊`. -/
theorem intCdf_eq_prim (hG : IsIntegrableCDF G) (x : ℝ) : intCdf G x = prim G x + max x 0 := by
  obtain ⟨hint, heq⟩ := prim_coe hG x
  rw [heq]
  simp only [modCdf]
  rw [integral_sub hint (integrableOn_Iic_indicator x 0), integral_Iic_indicator, intCdf,
    sub_zero]
  ring

/-- The primitive determines the cdf: `JG̃₁ = JG̃₂` implies `G₁ = G₂`. -/
theorem eq_of_prim_eq {G₁ G₂ : ℝ → ℝ} (h₁ : IsIntegrableCDF G₁) (h₂ : IsIntegrableCDF G₂) (h : prim G₁ = prim G₂) :
    G₁ = G₂ := by
  have hI : ∀ x, intCdf G₁ x = intCdf G₂ x := fun x => by
    rw [intCdf_eq_prim h₁, intCdf_eq_prim h₂, h]
  have hΦ : ∀ (H : ℝ → ℝ) (hH : IsIntegrableCDF H) (u : ℝ),
      ∫ t in (0 : ℝ)..u, H t = intCdf H u - intCdf H 0 := fun H hH u =>
    (intervalIntegral.integral_Iic_sub_Iic (prim_coe hH 0).1 (prim_coe hH u).1).symm
  have heq : (fun u => ∫ t in (0 : ℝ)..u, G₁ t) = fun u => ∫ t in (0 : ℝ)..u, G₂ t := by
    funext u
    rw [hΦ G₁ h₁, hΦ G₂ h₂, hI, hI]
  funext b
  have hderiv : ∀ (H : ℝ → ℝ), IsCDF H →
      HasDerivWithinAt (fun u => ∫ t in (0 : ℝ)..u, H t) (H b) (Ici b) b := fun H hH =>
    intervalIntegral.integral_hasDerivWithinAt_right hH.mono.intervalIntegrable
      hH.mono.measurable.stronglyMeasurable.stronglyMeasurableAtFilter
      ((hH.rightCts b).mono Ioi_subset_Ici_self)
  have hU : UniqueDiffWithinAt ℝ (Ici b) b := uniqueDiffOn_Ici b b (mem_Ici.mpr le_rfl)
  rw [← (hderiv G₁ h₁.1).derivWithin hU, ← (hderiv G₂ h₂.1).derivWithin hU, heq]

end QuantileProcess.Core
