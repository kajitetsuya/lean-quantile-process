/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.QuantileL1.Grid
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Comparing characteristic functionals of `L¹(ℝ)`-valued random elements

`norm_integral_exp_sub_le`: for random elements `W`, `V` of `L¹(ℝ)` represented by jointly
measurable kernels `w`, `v`, and `L ∈ L¹(ℝ)*`,

  `‖E e^{i L W} - E e^{i L V}‖ ≤ ‖L‖ ∫ ‖w(·, x) - v(·, x)‖_{L²(P)} dx`.

`eLpNorm_two_eq`: `‖Y‖_{L²(P)} = (E Y²)^{1/2}`.
-/

namespace QuantileProcess.QuantileL1

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core Complex
open scoped ENNReal

theorem enorm_exp_mul_I_sub_le (a b : ℝ) :
    ‖exp (a * I) - exp (b * I)‖ₑ ≤ ‖a - b‖ₑ := by
  have h : exp (a * I) - exp (b * I) = exp (b * I) * (exp (I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [h, enorm_mul, Complex.enorm_exp_ofReal_mul_I, one_mul]
  exact Real.enorm_exp_I_mul_ofReal_sub_one_le

/-- `‖Y‖_{L²(P)} = (E Y²)^{1/2}`. -/
theorem eLpNorm_two_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}
    (hY : MemLp Y 2 P) : eLpNorm Y 2 P = ENNReal.ofReal √(∫ ω, Y ω ^ 2 ∂P) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hY.aestronglyMeasurable]
  have h2 : (∫⁻ ω, ‖Y ω‖ₑ ^ (2 : ℝ≥0∞).toReal ∂P) = ENNReal.ofReal (∫ ω, Y ω ^ 2 ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hY.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]
    refine lintegral_congr fun ω => ?_
    rw [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofNat]
    norm_cast
    rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [h2, ENNReal.toReal_ofNat, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (by norm_num), Real.sqrt_eq_rpow]

/-- **Comparison of characteristic functionals.** -/
theorem enorm_integral_exp_sub_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (L : StrongDual ℝ L1Real) {W V : Ω → L1Real}
    (hW : AEMeasurable W P) (hV : AEMeasurable V P) {w v : Ω → ℝ → ℝ}
    (hwv : Measurable (Function.uncurry fun ω x => w ω x - v ω x))
    (hWw : ∀ᵐ ω ∂P, (W ω : ℝ → ℝ) =ᵐ[volume] w ω) (hVv : ∀ᵐ ω ∂P, (V ω : ℝ → ℝ) =ᵐ[volume] v ω) :
    ‖(∫ ω, exp (L (W ω) * I) ∂P) - ∫ ω, exp (L (V ω) * I) ∂P‖ₑ ≤
      ‖L‖ₑ * ∫⁻ x, eLpNorm (fun ω => w ω x - v ω x) 2 P := by
  have hc : Continuous fun z : L1Real => exp (L z * I) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp L.continuous).mul
      continuous_const)
  have hbound : ∀ z : L1Real, ‖exp (L z * I)‖ ≤ 1 := fun z => by
    rw [Complex.norm_exp_ofReal_mul_I]
  have hi : ∀ {U : Ω → L1Real}, AEMeasurable U P → Integrable (fun ω => exp (L (U ω) * I)) P :=
    fun hU => Integrable.of_bound (hc.measurable.comp_aemeasurable hU).aestronglyMeasurable 1
      (ae_of_all _ fun ω => hbound _)
  rw [← integral_sub (hi hW) (hi hV)]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  -- pointwise in `ω`
  have hpt : ∀ᵐ ω ∂P, ‖exp (L (W ω) * I) - exp (L (V ω) * I)‖ₑ ≤
      ‖L‖ₑ * ∫⁻ x, ‖w ω x - v ω x‖ₑ := by
    filter_upwards [hWw, hVv] with ω h1 h2
    refine (enorm_exp_mul_I_sub_le _ _).trans ?_
    rw [← map_sub]
    refine (L.le_opENorm _).trans (mul_le_mul_right (le_of_eq ?_) _)
    rw [Lp.enorm_def, eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable _)]
    refine lintegral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (W ω) (V ω), h1, h2] with x e1 e2 e3
    rw [e1, Pi.sub_apply, e2, e3]
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_const_mul' _ _ enorm_ne_top]
  refine mul_le_mul_right ?_ _
  have hswap : ∫⁻ ω, ∫⁻ x, ‖w ω x - v ω x‖ₑ ∂volume ∂P =
      ∫⁻ x, ∫⁻ ω, ‖w ω x - v ω x‖ₑ ∂P ∂volume :=
    lintegral_lintegral_swap hwv.enorm.aemeasurable
  rw [hswap]
  refine lintegral_mono fun x => ?_
  calc ∫⁻ ω, ‖w ω x - v ω x‖ₑ ∂P ≤ eLpNorm (fun ω => w ω x - v ω x) 1 P :=
        lintegral_enorm_le_eLpNorm_one
    _ ≤ eLpNorm (fun ω => w ω x - v ω x) 2 P :=
        eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)

end QuantileProcess.QuantileL1
