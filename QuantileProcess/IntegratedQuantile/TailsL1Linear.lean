/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.TailsDecomp
import QuantileProcess.IntegratedQuantile.TailsConditions
import QuantileProcess.Core.Empirical.Sample
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.IdentDistrib

/-!
# The linear part of the integrated quantile process as an i.i.d. sum in `L¹(0, 1)`

For a probability law `μ` on `ℝ` with cdf `F` and quantile `Q`, put
`ψ_x(u) = x ∧ Q(u) - ∫ (y ∧ Q(u)) dμ(y)` for `u ∈ (0, 1)` (and `0` otherwise), `psiL μ x u`.
Then:

* `measurable_uncurry_psiL`: `(x, u) ↦ ψ_x(u)` is jointly measurable;
* `memLp_psiL`: under (W), `ψ_x ∈ L¹(0, 1)` for every `x`;
* `integrable_psiL_and_integral_eq_zero`: if `E[X₋] < ∞`, `∫ ψ_y(u) dμ(y) = 0` for
  `u ∈ (0, 1)`;
* `lintegral_sqrt_psiL_lt_top`: under `E[X₋²] < ∞` and (R2), the pregaussian condition
  `∫_0^1 (∫ ψ_y(u)² dμ(y))^{1/2} du < ∞`;
* `linear_part_eq`: the linear terms `L_{n,-} + L_{n,+}` of the exact decomposition of the
  integrated quantile process equal `n^{-1/2} ∑_{i<n} ψ_{x_i}`;
* `iIndepFun_psiL`, `identDistrib_psiL`, `measurable_uncurry_psiL_comp`: for an i.i.d. sample
  the summands `ψ_{X_i}` are i.i.d. random elements of `ℝ → ℝ` (product σ-algebra) with jointly
  measurable kernels.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

/-! ### Scalar inequalities -/

theorem abs_min_le_neg_add_abs (x q : ℝ) : |min x q| ≤ max (-x) 0 + |q| := by
  rw [abs_le]
  constructor
  · rcases min_choice x q with h | h <;> rw [h] <;>
      linarith [le_max_left (-x) 0, le_max_right (-x) 0, neg_abs_le q, abs_nonneg q]
  · linarith [min_le_right x q, le_abs_self q, le_max_right (-x) 0]

theorem abs_min_le_abs_add_neg (x q : ℝ) : |min x q| ≤ |x| + max (-q) 0 := by
  rw [abs_le]
  constructor
  · rcases min_choice x q with h | h <;> rw [h] <;>
      linarith [neg_abs_le x, le_max_left (-q) 0, le_max_right (-q) 0, abs_nonneg x]
  · linarith [min_le_left x q, le_abs_self x, le_max_right (-q) 0]

theorem abs_max_sub_le (x q : ℝ) : |max (q - x) 0| ≤ max (-x) 0 + |q| := by
  rw [abs_of_nonneg (le_max_right _ _)]
  refine max_le ?_ (by positivity)
  linarith [le_max_left (-x) 0, le_abs_self q]

/-! ### The quantile on `(0, 1)` and the kernel `ψ` -/

/-- The quantile on `(0, 1)`, extended by `0` outside. -/
noncomputable def quantileOn (G : ℝ → ℝ) (u : ℝ) : ℝ :=
  if u ∈ Ioo (0 : ℝ) 1 then quantileFn G u else 0

theorem measurable_quantileOn {G : ℝ → ℝ} (hGC : QGalois G) : Measurable (quantileOn G) := by
  refine measurable_of_Iic fun x => ?_
  have : quantileOn G ⁻¹' Iic x =
      (Ioo 0 1 ∩ {u | u ≤ G x}) ∪ ((Ioo 0 1)ᶜ ∩ {_u | (0 : ℝ) ≤ x}) := by
    ext u
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · have h1 : quantileOn G u = quantileFn G u := by simp only [quantileOn, hu, ↓reduceIte]
      rw [mem_preimage, h1, mem_Iic, hGC u hu x]
      constructor
      · intro h; exact Or.inl ⟨hu, h⟩
      · rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact h
        · exact absurd hu h
    · have h1 : quantileOn G u = 0 := by simp only [quantileOn, hu, ↓reduceIte]
      rw [mem_preimage, h1, mem_Iic]
      constructor
      · intro h; exact Or.inr ⟨hu, h⟩
      · rintro (⟨h, -⟩ | ⟨-, h⟩)
        · exact absurd h hu
        · exact h
  rw [this]
  exact (measurableSet_Ioo.inter (measurableSet_le measurable_id measurable_const)).union
    (measurableSet_Ioo.compl.inter (MeasurableSet.const _))

/-- `ψ_x(u) = x ∧ Q(u) - ∫ (y ∧ Q(u)) dμ(y)` for `u ∈ (0, 1)`, and `0` otherwise. -/
noncomputable def psiL (μ : Measure ℝ) (x u : ℝ) : ℝ :=
  if u ∈ Ioo (0 : ℝ) 1 then
    min x (quantileFn (cdf μ) u) - ∫ y, min y (quantileFn (cdf μ) u) ∂μ
  else 0

section Psi

variable {μ : Measure ℝ}

theorem psiL_of_mem {x u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    psiL μ x u = min x (quantileFn (cdf μ) u) - ∫ y, min y (quantileFn (cdf μ) u) ∂μ := by
  simp only [psiL, hu, ↓reduceIte]

theorem psiL_eq_quantileOn (x u : ℝ) :
    psiL μ x u = if u ∈ Ioo (0 : ℝ) 1 then
      min x (quantileOn (cdf μ) u) - ∫ y, min y (quantileOn (cdf μ) u) ∂μ
      else 0 := by
  by_cases hu : u ∈ Ioo (0 : ℝ) 1 <;> simp only [psiL, quantileOn, hu, ↓reduceIte]

variable [IsProbabilityMeasure μ]

/-- `(x, u) ↦ ψ_x(u)` is jointly measurable. -/
theorem measurable_uncurry_psiL (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Measurable (Function.uncurry (psiL μ)) := by
  have hQ := measurable_quantileOn (qGalois_cdf μ)
  have hj : StronglyMeasurable (fun p : ℝ × ℝ => min p.2 (quantileOn (cdf μ) p.1)) :=
    (measurable_snd.min (hQ.comp measurable_fst)).stronglyMeasurable
  have hE : Measurable fun u => ∫ y, min y (quantileOn (cdf μ) u) ∂μ :=
    (hj.integral_prod_right' (ν := μ)).measurable
  have : Function.uncurry (psiL μ) = fun p : ℝ × ℝ => if p.2 ∈ Ioo (0 : ℝ) 1 then
      min p.1 (quantileOn (cdf μ) p.2) - ∫ y, min y (quantileOn (cdf μ) p.2) ∂μ
      else 0 := by
    funext p
    exact psiL_eq_quantileOn (μ := μ) p.1 p.2
  rw [this]
  exact Measurable.ite (measurable_snd measurableSet_Ioo)
    ((measurable_fst.min (hQ.comp measurable_snd)).sub (hE.comp measurable_snd)) measurable_const

theorem measurable_psiL_apply (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    Measurable (psiL μ x) :=
  (measurable_uncurry_psiL μ).comp (measurable_const.prodMk measurable_id)

/-- `x ↦ ψ_x` is measurable into `ℝ → ℝ` with the product σ-algebra. -/
theorem measurable_psiL (μ : Measure ℝ) [IsProbabilityMeasure μ] : Measurable (psiL μ) :=
  Measurable.of_eval fun _ =>
    (measurable_uncurry_psiL μ).comp (measurable_id.prodMk measurable_const)

/-! ### Moments of `X ∧ q` -/

/-- `∫_{-∞}^a F = ∫ (a - y)₊ dμ(y)` when `E[X₋] < ∞`. -/
theorem integral_Iic_cdf_eq (hneg : Integrable (fun y => max (-y) 0) μ) (a : ℝ) :
    ∫ t in Iic a, cdf μ t = ∫ y, max (a - y) 0 ∂μ := by
  have hY : Integrable (fun y : ℝ => min y a) μ :=
    (hneg.add (integrable_const |a|)).mono' (measurable_id.min measurable_const).aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact abs_min_le_neg_add_abs _ _)
  obtain ⟨-, h⟩ := integral_Iic_cdf hY (measurable_id.min measurable_const) a
  have h1 : ∀ y : ℝ, max (a - min y a) 0 = max (a - y) 0 := fun y => by
    rcases le_total y a with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, sub_self, max_self, max_eq_right (by linarith)]
  simp_rw [h1] at h
  rw [← h, integral_Iic_eq_integral_Iio, integral_Iic_eq_integral_Iio]
  refine setIntegral_congr_fun measurableSet_Iio fun t ht => ?_
  rw [cdf_eq_real]
  congr 1
  ext y
  show y ≤ t ↔ min y a ≤ t
  rw [min_le_iff]
  constructor
  · intro h; exact Or.inl h
  · rintro (h | h)
    · exact h
    · exact absurd h (not_le.mpr ht)

/-- `∫ (y ∧ q) dμ = q - ∫ (q - y)₊ dμ`, both integrable, when `E[X₋] < ∞`. -/
theorem integral_min_eq (hneg : Integrable (fun y => max (-y) 0) μ) (q : ℝ) :
    Integrable (fun y : ℝ => min y q) μ ∧ Integrable (fun y : ℝ => max (q - y) 0) μ ∧
      ∫ y, min y q ∂μ = q - ∫ y, max (q - y) 0 ∂μ := by
  have hY : Integrable (fun y : ℝ => min y q) μ :=
    (hneg.add (integrable_const |q|)).mono' (measurable_id.min measurable_const).aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact abs_min_le_neg_add_abs _ _)
  have hZ : Integrable (fun y : ℝ => max (q - y) 0) μ :=
    (hneg.add (integrable_const |q|)).mono'
      ((measurable_const.sub measurable_id).max measurable_const).aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact abs_max_sub_le _ _)
  refine ⟨hY, hZ, ?_⟩
  have : (fun y : ℝ => min y q) = fun y => q - max (q - y) 0 := by
    funext y
    rw [min_comm, min_eq_sub_max]
  rw [this, integral_sub (integrable_const q) hZ, integral_const]
  simp only [probReal_univ, one_smul]

/-- `∫ (y ∧ q) dμ = -E[X₋] + K(q)` when `E[X₋] < ∞`. -/
theorem integral_min_eq_intSurvivalFn (hneg : Integrable (fun y => max (-y) 0) μ) (q : ℝ) :
    ∫ y, min y q ∂μ = -(∫ y, max (-y) 0 ∂μ) + intSurvivalFn (cdf μ) q := by
  have hG := isCDF_cdf μ
  rw [(integral_min_eq hneg q).2.2, ← integral_Iic_cdf_eq hneg q]
  have h0 : ∫ y, max (-y) 0 ∂μ = ∫ t in Iic 0, cdf μ t := by
    rw [integral_Iic_cdf_eq hneg 0]
    simp_rw [zero_sub]
  have hs := intervalIntegral.integral_Iic_sub_Iic (integrableOn_cdf_Iic hneg 0)
    (integrableOn_cdf_Iic hneg q)
  have hK : intSurvivalFn (cdf μ) q = q - ∫ t in (0 : ℝ)..q, cdf μ t := by
    rw [intSurvivalFn, intervalIntegral.integral_sub intervalIntegrable_const
      hG.mono.intervalIntegrable]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  rw [h0, hK]
  linarith

/-! ### Integrability of `ψ_x` on `(0, 1)` -/

/-- Under (W), `∫ K(y₊) dμ(y) < ∞`. -/
theorem integrable_intSurvivalFn_pos (hW : CondW μ) :
    Integrable (fun y => intSurvivalFn (cdf μ) (max y 0)) μ := by
  refine (integrable_intSurvivalFn hW).norm.mono'
    ((continuous_intSurvivalFn_cdf μ).measurable.comp
      (measurable_id.max measurable_const)).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rcases le_total 0 y with h | h
  · exact le_of_eq (by simp only [max_eq_left h])
  · rw [max_eq_right h, intSurvivalFn, intervalIntegral.integral_same, norm_zero]
    exact norm_nonneg _

/-- Under (W), `∫_0^1 K(Q(u)₊) du < ∞`. -/
theorem integrable_intSurvivalFn_quantile (hW : CondW μ) :
    Integrable (fun u => intSurvivalFn (cdf μ) (max (quantileFn (cdf μ) u) 0)) unifP := by
  have hG := isCDF_cdf μ
  set φ : ℝ → ℝ := fun y => intSurvivalFn (cdf μ) (max y 0) with hφdef
  have hφm : Measurable φ :=
    (continuous_intSurvivalFn_cdf μ).measurable.comp (measurable_id.max measurable_const)
  have h1 : Integrable φ (unifP.map (quantileMk (cdf μ))) := by
    rw [map_quantileMk_cdf]
    exact integrable_intSurvivalFn_pos hW
  have h2 := (integrable_map_measure hφm.aestronglyMeasurable
    (measurable_quantileMk _).aemeasurable).mp h1
  refine h2.congr (hG.quantileFn_ae_eq_quantileMk.mono fun u hu => ?_)
  simp only [Function.comp_apply, hφdef, hu]

/-- `|K(q)| ≤ q₋ + K(q₊)`. -/
theorem abs_intSurvivalFn_le {F : ℝ → ℝ} (hF : IsCDF F) (q : ℝ) :
    |intSurvivalFn F q| ≤ max (-q) 0 + intSurvivalFn F (max q 0) := by
  rcases le_total 0 q with h | h
  · rw [max_eq_left h, max_eq_right (by linarith : -q ≤ 0), zero_add,
      abs_of_nonneg (hF.intSurvivalFn_nonneg h)]
  · have hK0 : intSurvivalFn F 0 = 0 := by rw [intSurvivalFn, intervalIntegral.integral_same]
    rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -q), hK0, add_zero]
    have : ‖∫ t in (0 : ℝ)..q, (1 - F t)‖ ≤ 1 * |q - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [hF.nonneg t, hF.le_one t]
    rw [Real.norm_eq_abs, one_mul, sub_zero, abs_of_nonpos h] at this
    exact this

/-- Under (W), `ψ_x ∈ L¹(0, 1)` for every `x`. -/
theorem memLp_psiL (hW : CondW μ) (x : ℝ) : MemLp (psiL μ x) 1 unifP := by
  have hG := isCDF_cdf μ
  rw [memLp_one_iff_integrable]
  have hQneg : Integrable (fun u => max (-quantileFn (cdf μ) u) 0) unifP :=
    integrableOn_quantile_neg_cdf_iff.mpr hW.1
  have hK := integrable_intSurvivalFn_quantile hW
  have hbound : Integrable (fun u => |x| + 2 * max (-quantileFn (cdf μ) u) 0 +
      ∫ y, max (-y) 0 ∂μ + intSurvivalFn (cdf μ) (max (quantileFn (cdf μ) u) 0)) unifP :=
    (((integrable_const _).add (hQneg.const_mul 2)).add (integrable_const _)).add hK
  refine hbound.mono' (measurable_psiL_apply μ x).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [psiL_of_mem hu, integral_min_eq_intSurvivalFn hW.1, Real.norm_eq_abs]
  have hmin := abs_min_le_abs_add_neg x (quantileFn (cdf μ) u)
  have hKb := abs_intSurvivalFn_le hG (quantileFn (cdf μ) u)
  have hE0 : 0 ≤ ∫ y, max (-y) 0 ∂μ := integral_nonneg fun y => le_max_right _ _
  rw [abs_le] at hmin hKb ⊢
  constructor <;> linarith [hmin.1, hmin.2, hKb.1, hKb.2]

/-! ### Pointwise mean zero -/

/-- If `E[X₋] < ∞`, then for `u ∈ (0, 1)`, `y ↦ ψ_y(u)` is `μ`-integrable with mean `0`. -/
theorem integrable_psiL_and_integral_eq_zero (hneg : Integrable (fun y => max (-y) 0) μ)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    Integrable (fun y => psiL μ y u) μ ∧ ∫ y, psiL μ y u ∂μ = 0 := by
  have hpsi : (fun y => psiL μ y u) = fun y => min y (quantileFn (cdf μ) u) -
      ∫ y', min y' (quantileFn (cdf μ) u) ∂μ := funext fun y => psiL_of_mem hu
  have hY := (integral_min_eq hneg (quantileFn (cdf μ) u)).1
  rw [hpsi]
  refine ⟨hY.sub (integrable_const _), ?_⟩
  rw [integral_sub hY (integrable_const _), integral_const]
  simp only [probReal_univ, one_smul, sub_self]

end Psi

/-! ### The pregaussian bound -/

section Pregaussian

/-- `(∫ f²)^{1/2}` is the `L²` seminorm. -/
theorem lintegral_sq_rpow_half_eq {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f ν) :
    (∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂ν) ^ ((1 : ℝ) / 2) = eLpNorm f 2 ν := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (two_ne_zero : (2 : ℝ≥0∞) ≠ 0)
    ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat]
  congr 1
  refine lintegral_congr fun ω => ?_
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
    Real.rpow_two, sq_abs]

/-- Centering at most doubles the `L²` norm on a probability space. -/
theorem eLpNorm_sub_integral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) :
    eLpNorm (fun ω => f ω - ∫ ω', f ω' ∂P) 2 P ≤ 2 * eLpNorm f 2 P := by
  have h1 : eLpNorm (fun ω => f ω - ∫ ω', f ω' ∂P) 2 P ≤
      eLpNorm f 2 P + eLpNorm (fun _ : Ω => ∫ ω', f ω' ∂P) 2 P :=
    eLpNorm_sub_le (f := f) (g := fun _ => ∫ ω', f ω' ∂P) one_le_two
  have h2 : eLpNorm (fun _ : Ω => ∫ ω', f ω' ∂P) 2 P ≤ eLpNorm f 2 P := by
    rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero P), measure_univ,
      ENNReal.one_rpow, mul_one]
    calc ‖∫ ω', f ω' ∂P‖ₑ ≤ ∫⁻ ω', ‖f ω'‖ₑ ∂P := enorm_integral_le_lintegral_enorm f
      _ = eLpNorm f 1 P := (eLpNorm_one_eq_lintegral_enorm hf).symm
      _ ≤ eLpNorm f 2 P := eLpNorm_le_eLpNorm_of_exponent_le one_le_two
  calc _ ≤ _ := h1
    _ ≤ eLpNorm f 2 P + eLpNorm f 2 P := add_le_add le_rfl h2
    _ = 2 * eLpNorm f 2 P := (two_mul _).symm

/-- `t ↦ (F(t) F̄(t))^{1/2}`, the standard deviation of `1{X ≤ t}`. -/
noncomputable def sdCdf (F : ℝ → ℝ) (t : ℝ) : ℝ := √(F t * (1 - F t))

theorem sdCdf_nonneg (F : ℝ → ℝ) (t : ℝ) : 0 ≤ sdCdf F t := Real.sqrt_nonneg _

theorem sdCdf_le_one {F : ℝ → ℝ} (hF : IsCDF F) (t : ℝ) : sdCdf F t ≤ 1 := by
  have h0 := hF.nonneg t
  have h1 := hF.le_one t
  exact Real.sqrt_le_one.mpr (by nlinarith)

theorem measurable_sdCdf {F : ℝ → ℝ} (hF : Measurable F) : Measurable (sdCdf F) :=
  Real.continuous_sqrt.measurable.comp (hF.mul (measurable_const.sub hF))

/-- The centered indicator `1{y ≤ t} - F(t)`. -/
noncomputable def cdfDev (μ : Measure ℝ) (t y : ℝ) : ℝ :=
  (if y ≤ t then (1 : ℝ) else 0) - cdf μ t

/-- `∫_0^q 1{x ≤ t} dt = (q - x)₊ - x₋` for `q ≥ 0`. -/
theorem integral_Ioc_indicator (x : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    ∫ t in Ioc 0 q, (if x ≤ t then (1 : ℝ) else 0) = max (q - x) 0 - max (-x) 0 := by
  rw [← intervalIntegral.integral_of_le hq, ← intervalIntegral.integral_Iic_sub_Iic
    (integrableOn_Iic_indicator 0 x) (integrableOn_Iic_indicator q x), integral_Iic_indicator,
    integral_Iic_indicator, zero_sub]

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem integral_Ioc_cdfDev {q : ℝ} (hq : 0 ≤ q) (y : ℝ) :
    ∫ t in Ioc 0 q, cdfDev μ t y =
      (max (q - y) 0 - max (-y) 0) - ∫ t in Ioc 0 q, cdf μ t := by
  have hG := isCDF_cdf μ
  have hF : IntegrableOn (cdf μ) (Ioc 0 q) :=
    (hG.mono.locallyIntegrable.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  simp only [cdfDev]
  rw [integral_sub ((integrableOn_Iic_indicator q y).mono_set Ioc_subset_Iic_self) hF,
    integral_Ioc_indicator _ hq]

theorem abs_cdfDev_le (t y : ℝ) : |cdfDev μ t y| ≤ 1 := by
  have hG := isCDF_cdf μ
  have h0 := hG.nonneg t
  have h1 := hG.le_one t
  simp only [cdfDev]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-- `Cov(1{X ≤ s}, 1{X ≤ t}) = F(s ∧ t) - F(s) F(t)`. -/
theorem integral_cdfDev_mul (s t : ℝ) :
    ∫ y, cdfDev μ s y * cdfDev μ t y ∂μ = cdf μ (min s t) - cdf μ s * cdf μ t := by
  have hite : ∀ s, Integrable (fun y : ℝ => if y ≤ s then (1 : ℝ) else 0) μ := fun s =>
    Integrable.of_bound (Measurable.ite (measurableSet_le measurable_id measurable_const)
      measurable_const measurable_const).aestronglyMeasurable 1
      (ae_of_all _ fun y => by split_ifs <;> simp)
  have e : ∀ y, cdfDev μ s y * cdfDev μ t y =
      (if y ≤ min s t then (1 : ℝ) else 0) - cdf μ t * (if y ≤ s then (1 : ℝ) else 0) -
        cdf μ s * (if y ≤ t then (1 : ℝ) else 0) + cdf μ s * cdf μ t := by
    intro y
    simp only [cdfDev, le_min_iff]
    split_ifs <;> first | (exfalso; tauto) | ring
  simp_rw [e]
  have hA := hite (min s t)
  have hB : Integrable (fun y : ℝ => cdf μ t * (if y ≤ s then (1 : ℝ) else 0)) μ :=
    (hite s).const_mul _
  have hC : Integrable (fun y : ℝ => cdf μ s * (if y ≤ t then (1 : ℝ) else 0)) μ :=
    (hite t).const_mul _
  have hAB : Integrable (fun y : ℝ => (if y ≤ min s t then (1 : ℝ) else 0) -
      cdf μ t * (if y ≤ s then (1 : ℝ) else 0)) μ := hA.sub hB
  have hABC : Integrable (fun y : ℝ => (if y ≤ min s t then (1 : ℝ) else 0) -
      cdf μ t * (if y ≤ s then (1 : ℝ) else 0) -
        cdf μ s * (if y ≤ t then (1 : ℝ) else 0)) μ := hAB.sub hC
  rw [integral_add hABC (integrable_const _), integral_sub hAB hC, integral_sub hA hB,
    integral_const_mul, integral_const_mul,
    Core.integral_ite_le_eq_cdf, Core.integral_ite_le_eq_cdf, Core.integral_ite_le_eq_cdf, integral_const]
  simp only [probReal_univ, one_smul]
  ring

/-- `F(s ∧ t) - F(s) F(t) ≤ (F F̄)^{1/2}(s) (F F̄)^{1/2}(t)`. -/
theorem cov_le_sdCdf_mul {F : ℝ → ℝ} (hF : IsCDF F) (s t : ℝ) :
    F (min s t) - F s * F t ≤ sdCdf F s * sdCdf F t := by
  have key : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      a - a * b ≤ √(a * (1 - a)) * √(b * (1 - b)) := by
    intro a b ha hab hb1
    rw [← Real.sqrt_mul (mul_nonneg ha (sub_nonneg.mpr (hab.trans hb1))) (b * (1 - b))]
    have hb' : 0 ≤ 1 - b := sub_nonneg.mpr hb1
    calc a - a * b = √((a * (1 - b)) ^ 2) := by rw [Real.sqrt_sq (mul_nonneg ha hb')]; ring
      _ ≤ √(a * (1 - a) * (b * (1 - b))) := Real.sqrt_le_sqrt (by
          nlinarith [mul_nonneg (mul_nonneg ha hb') (sub_nonneg.mpr hab)])
  rcases le_total s t with hst | hst
  · rw [min_eq_left hst]
    exact key _ _ (hF.nonneg s) (hF.mono hst) (hF.le_one t)
  · rw [min_eq_right hst, mul_comm (F s), mul_comm (sdCdf F s)]
    exact key _ _ (hF.nonneg t) (hF.mono hst) (hF.le_one s)

/-- `∫ (∫_0^q (1{y ≤ t} - F(t)) dt)² dμ(y) ≤ (∫_0^q (F F̄)^{1/2})²`. -/
theorem integral_sq_integral_cdfDev_le (q : ℝ) :
    ∫ y, (∫ t in Ioc 0 q, cdfDev μ t y) ^ 2 ∂μ ≤
      (∫ t in Ioc 0 q, sdCdf (cdf μ) t) ^ 2 := by
  have hG := isCDF_cdf μ
  have hFm : Measurable (cdf μ) := hG.mono.measurable
  have hdm : ∀ g : ℝ × (ℝ × ℝ) → ℝ, Measurable g →
      Measurable (fun p : ℝ × (ℝ × ℝ) => cdfDev μ (g p) p.1) := fun g hg =>
    (Measurable.ite (measurableSet_le measurable_fst hg) measurable_const
      measurable_const).sub (hFm.comp hg)
  have hHm : Measurable (fun p : ℝ × (ℝ × ℝ) => cdfDev μ p.2.1 p.1 * cdfDev μ p.2.2 p.1) :=
    (hdm _ (measurable_fst.comp measurable_snd)).mul (hdm _ (measurable_snd.comp measurable_snd))
  have hHint : Integrable (Function.uncurry fun y (p : ℝ × ℝ) =>
      cdfDev μ p.1 y * cdfDev μ p.2 y)
      (μ.prod ((volume.restrict (Ioc 0 q)).prod (volume.restrict (Ioc 0 q)))) := by
    refine Integrable.of_bound hHm.aestronglyMeasurable 1 (ae_of_all _ fun p => ?_)
    show ‖cdfDev μ p.2.1 p.1 * cdfDev μ p.2.2 p.1‖ ≤ 1
    rw [Real.norm_eq_abs, abs_mul]
    calc |cdfDev μ p.2.1 p.1| * |cdfDev μ p.2.2 p.1| ≤ 1 * 1 :=
          mul_le_mul (abs_cdfDev_le _ _) (abs_cdfDev_le _ _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hcovI : Integrable (fun p : ℝ × ℝ =>
      cdf μ (min p.1 p.2) - cdf μ p.1 * cdf μ p.2)
      ((volume.restrict (Ioc 0 q)).prod (volume.restrict (Ioc 0 q))) := by
    refine Integrable.of_bound ((hFm.comp (measurable_fst.min measurable_snd)).sub
      ((hFm.comp measurable_fst).mul (hFm.comp measurable_snd))).aestronglyMeasurable 1
      (ae_of_all _ fun p => ?_)
    have h1 := hG.nonneg (min p.1 p.2)
    have h2 := hG.le_one (min p.1 p.2)
    have h3 := mul_nonneg (hG.nonneg p.1) (hG.nonneg p.2)
    have h4 : cdf μ p.1 * cdf μ p.2 ≤ 1 :=
      (mul_le_mul (hG.le_one _) (hG.le_one _) (hG.nonneg _) zero_le_one).trans_eq (one_mul 1)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hsdm := measurable_sdCdf hFm
  have hsd1 : ∀ t, |sdCdf (cdf μ) t| ≤ 1 := fun t => by
    rw [abs_of_nonneg (sdCdf_nonneg _ t)]
    exact sdCdf_le_one hG t
  have hcI : Integrable (fun p : ℝ × ℝ => sdCdf (cdf μ) p.1 * sdCdf (cdf μ) p.2)
      ((volume.restrict (Ioc 0 q)).prod (volume.restrict (Ioc 0 q))) := by
    refine Integrable.of_bound ((hsdm.comp measurable_fst).mul
      (hsdm.comp measurable_snd)).aestronglyMeasurable 1 (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |sdCdf (cdf μ) p.1| * |sdCdf (cdf μ) p.2| ≤ 1 * 1 :=
          mul_le_mul (hsd1 _) (hsd1 _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hsq : ∀ y, (∫ t in Ioc 0 q, cdfDev μ t y) ^ 2 =
      ∫ p, cdfDev μ p.1 y * cdfDev μ p.2 y
        ∂((volume.restrict (Ioc 0 q)).prod (volume.restrict (Ioc 0 q))) := fun y => by
    rw [sq]
    exact (integral_prod_mul (fun t => cdfDev μ t y) (fun t => cdfDev μ t y)).symm
  calc ∫ y, (∫ t in Ioc 0 q, cdfDev μ t y) ^ 2 ∂μ
      = ∫ y, ∫ p, cdfDev μ p.1 y * cdfDev μ p.2 y
          ∂((volume.restrict (Ioc 0 q)).prod (volume.restrict (Ioc 0 q))) ∂μ :=
        integral_congr_ae (ae_of_all _ hsq)
    _ = ∫ p, ∫ y, cdfDev μ p.1 y * cdfDev μ p.2 y ∂μ
          ∂((volume.restrict (Ioc 0 q)).prod (volume.restrict (Ioc 0 q))) :=
        integral_integral_swap hHint
    _ = ∫ p, (cdf μ (min p.1 p.2) - cdf μ p.1 * cdf μ p.2)
          ∂((volume.restrict (Ioc 0 q)).prod (volume.restrict (Ioc 0 q))) :=
        integral_congr_ae (ae_of_all _ fun p => integral_cdfDev_mul p.1 p.2)
    _ ≤ ∫ p, sdCdf (cdf μ) p.1 * sdCdf (cdf μ) p.2
          ∂((volume.restrict (Ioc 0 q)).prod (volume.restrict (Ioc 0 q))) :=
        integral_mono hcovI hcI fun p => cov_le_sdCdf_mul hG p.1 p.2
    _ = (∫ t in Ioc 0 q, sdCdf (cdf μ) t) ^ 2 := by
        rw [sq]
        exact integral_prod_mul _ _

/-- `‖∫_0^q (1{y ≤ t} - F(t)) dt‖_{L²(μ)} ≤ ∫_0^q (F F̄)^{1/2}`. -/
theorem eLpNorm_integral_cdfDev_le {q : ℝ} (hq : 0 ≤ q) :
    eLpNorm (fun y => ∫ t in Ioc 0 q, cdfDev μ t y) 2 μ ≤
      ENNReal.ofReal (∫ t in Ioc 0 q, sdCdf (cdf μ) t) := by
  have hZ : (fun y => ∫ t in Ioc 0 q, cdfDev μ t y) = fun y =>
      (max (q - y) 0 - max (-y) 0) - ∫ t in Ioc 0 q, cdf μ t :=
    funext fun y => integral_Ioc_cdfDev hq y
  have hZm : Measurable fun y => ∫ t in Ioc 0 q, cdfDev μ t y := by
    rw [hZ]
    exact (((measurable_const.sub measurable_id).max measurable_const).sub
      (measurable_id.neg.max measurable_const)).sub measurable_const
  have hZb : ∀ y, |∫ t in Ioc 0 q, cdfDev μ t y| ≤ 1 * volume.real (Ioc (0 : ℝ) q) := by
    intro y
    have := norm_integral_le_of_norm_le_const (μ := volume.restrict (Ioc (0 : ℝ) q))
      (f := fun t => cdfDev μ t y) (C := 1)
      (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact abs_cdfDev_le t y)
    rw [Real.norm_eq_abs, measureReal_restrict_apply_univ] at this
    exact this
  have hZ2 : Integrable (fun y => (∫ t in Ioc 0 q, cdfDev μ t y) ^ 2) μ :=
    Integrable.of_bound (hZm.pow_const 2).aestronglyMeasurable
      ((1 * volume.real (Ioc (0 : ℝ) q)) ^ 2) (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hZb y) 2)
  have hB0 : 0 ≤ ∫ t in Ioc 0 q, sdCdf (cdf μ) t :=
    setIntegral_nonneg measurableSet_Ioc fun t _ => Real.sqrt_nonneg _
  rw [← lintegral_sq_rpow_half_eq hZm.aestronglyMeasurable,
    ← ofReal_integral_eq_lintegral_ofReal hZ2 (ae_of_all _ fun y => sq_nonneg _)]
  calc ENNReal.ofReal (∫ y, (∫ t in Ioc 0 q, cdfDev μ t y) ^ 2 ∂μ) ^ ((1 : ℝ) / 2)
      ≤ ENNReal.ofReal ((∫ t in Ioc 0 q, sdCdf (cdf μ) t) ^ 2) ^ ((1 : ℝ) / 2) :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (integral_sq_integral_cdfDev_le q))
          (by norm_num)
    _ = ENNReal.ofReal (∫ t in Ioc 0 q, sdCdf (cdf μ) t) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
          Real.sqrt_sq hB0]

/-- `sd(X ∧ q) ≤ 2 (‖X₋‖₂ + ∫_0^q (F F̄)^{1/2})`, in the form of an `L²(μ)` seminorm. -/
theorem eLpNorm_min_sub_le (h2 : LeftSecondMoment μ) (q : ℝ) :
    eLpNorm (fun y => min y q - ∫ y', min y' q ∂μ) 2 μ ≤
      2 * (eLpNorm (fun y => max (-y) 0) 2 μ +
        ENNReal.ofReal (∫ t in Ioc 0 q, sdCdf (cdf μ) t)) := by
  have hneg : Integrable (fun y : ℝ => max (-y) 0) μ := h2.integrable one_le_two
  have hY := (integral_min_eq hneg q).1
  have hshift : ∀ c : ℝ, (fun y => min y q - ∫ y', min y' q ∂μ) =
      fun y => (min y q - c) - ∫ y', (min y' q - c) ∂μ := by
    intro c
    funext y
    rw [integral_sub hY (integrable_const c), integral_const]
    simp only [probReal_univ, one_smul]
    ring
  rcases lt_or_ge q 0 with hq | hq
  · rw [hshift q]
    refine (eLpNorm_sub_integral_le (f := fun y => min y q - q)
      ((measurable_id.min measurable_const).sub measurable_const).aestronglyMeasurable).trans ?_
    gcongr
    refine (eLpNorm_mono_real ((measurable_id.min measurable_const).sub
      measurable_const).aestronglyMeasurable fun y => ?_).trans le_self_add
    show |min y q - q| ≤ max (-y) 0
    rcases le_total y q with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]
      linarith [le_max_left (-y) 0]
    · rw [min_eq_right h, sub_self, abs_zero]
      exact le_max_right _ _
  · rw [hshift (q - ∫ t in Ioc 0 q, cdf μ t)]
    refine (eLpNorm_sub_integral_le
      (f := fun y => min y q - (q - ∫ t in Ioc 0 q, cdf μ t))
      ((measurable_id.min measurable_const).sub measurable_const).aestronglyMeasurable).trans ?_
    gcongr
    have hrep : (fun y => min y q - (q - ∫ t in Ioc 0 q, cdf μ t)) =
        (fun y => -max (-y) 0) - (fun y => ∫ t in Ioc 0 q, cdfDev μ t y) := by
      funext y
      show _ = -max (-y) 0 - ∫ t in Ioc 0 q, cdfDev μ t y
      rw [integral_Ioc_cdfDev hq, min_comm, min_eq_sub_max]
      ring
    rw [hrep]
    refine (eLpNorm_sub_le one_le_two).trans (add_le_add ?_ (eLpNorm_integral_cdfDev_le hq))
    exact (eLpNorm_neg (fun y : ℝ => max (-y) 0) 2 μ).le

/-- For `u ∈ (0, 1)`, `∫_0^{Q(u)} (F F̄)^{1/2} ≤ ∫_0^∞ (F F̄)^{1/2}(t) 1{F(t) < u} dt`. -/
theorem ofReal_integral_sdCdf_le {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (∫ t in Ioc 0 (quantileFn (cdf μ) u), sdCdf (cdf μ) t) ≤
      ∫⁻ t in Ioi 0, if cdf μ t < u then ENNReal.ofReal (sdCdf (cdf μ) t) else 0 := by
  have hG := isCDF_cdf μ
  have hGC := qGalois_cdf μ
  have hsdm := measurable_sdCdf hG.mono.measurable
  have hint : IntegrableOn (sdCdf (cdf μ)) (Ioc 0 (quantileFn (cdf μ) u)) := by
    refine Integrable.of_bound hsdm.aestronglyMeasurable 1 (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sdCdf_nonneg _ t)]
    exact sdCdf_le_one hG t
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun t => Real.sqrt_nonneg _),
    ← setLIntegral_congr Ioo_ae_eq_Ioc, ← lintegral_indicator measurableSet_Ioo,
    ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_mono fun t => ?_
  by_cases ht : t ∈ Ioo 0 (quantileFn (cdf μ) u)
  · have hFt : cdf μ t < u :=
      (by rw [← not_le, ← not_le, hGC u hu t] :
        cdf μ t < u ↔ t < quantileFn (cdf μ) u).mpr ht.2
    rw [Set.indicator_of_mem ht, Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht.1)]
    simp only [hFt, ↓reduceIte, le_refl]
  · rw [Set.indicator_of_notMem ht]
    exact bot_le

/-- `E[X₋²] < ∞` and (R2) imply (W), since `F̄² ≤ F̄^{3/2}`. -/
theorem condW_of_condC2 (h2 : LeftSecondMoment μ) (hC2 : CondC2 μ) : CondW μ := by
  have hG := isCDF_cdf μ
  refine ⟨h2.integrable one_le_two, hC2.mono'
    ((measurable_const.sub hG.mono.measurable).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)⟩
  have h0 := hG.fbar_nonneg x
  have h1 := hG.fbar_le_one x
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_ge' h0 h1 (by norm_num) (by norm_num)

/-- **The pregaussian condition.** Under `E[X₋²] < ∞` and (R2),
`∫_0^1 (∫ ψ_y(u)² dμ(y))^{1/2} du < ∞`. -/
theorem lintegral_sqrt_psiL_lt_top (h2 : LeftSecondMoment μ) (hC2 : CondC2 μ) :
    ∫⁻ u, (∫⁻ y, ENNReal.ofReal (psiL μ y u ^ 2) ∂μ) ^ ((1 : ℝ) / 2) ∂unifP < ∞ := by
  have hG := isCDF_cdf μ
  have hFm : Measurable (cdf μ) := hG.mono.measurable
  have hAfin : eLpNorm (fun y : ℝ => max (-y) 0) 2 μ < ∞ := h2.eLpNorm_lt_top
  have hgm : Measurable (Function.uncurry fun (u t : ℝ) =>
      if cdf μ t < u then ENNReal.ofReal (sdCdf (cdf μ) t) else 0) :=
    Measurable.ite (measurableSet_lt (hFm.comp measurable_snd) measurable_fst)
      (ENNReal.measurable_ofReal.comp ((measurable_sdCdf hFm).comp measurable_snd))
      measurable_const
  have hpt : ∀ᵐ u ∂unifP, (∫⁻ y, ENNReal.ofReal (psiL μ y u ^ 2) ∂μ) ^ ((1 : ℝ) / 2) ≤
      2 * (eLpNorm (fun y : ℝ => max (-y) 0) 2 μ + ∫⁻ t in Ioi 0,
        if cdf μ t < u then ENNReal.ofReal (sdCdf (cdf μ) t) else 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hpsi : (fun y => psiL μ y u) = fun y => min y (quantileFn (cdf μ) u) -
        ∫ y', min y' (quantileFn (cdf μ) u) ∂μ := funext fun y => psiL_of_mem hu
    have hmeas : AEStronglyMeasurable (fun y => psiL μ y u) μ := by
      rw [hpsi]
      exact ((measurable_id.min measurable_const).sub measurable_const).aestronglyMeasurable
    rw [lintegral_sq_rpow_half_eq hmeas, hpsi]
    refine (eLpNorm_min_sub_le h2 _).trans ?_
    gcongr
    exact ofReal_integral_sdCdf_le hu
  have hinner : ∀ t, ∫⁻ u, (if cdf μ t < u then ENNReal.ofReal (sdCdf (cdf μ) t)
      else 0) ∂unifP =
        ENNReal.ofReal (sdCdf (cdf μ) t) * ENNReal.ofReal (1 - cdf μ t) := by
    intro t
    have : (fun u => if cdf μ t < u then ENNReal.ofReal (sdCdf (cdf μ) t) else 0) =
        (Ioi (cdf μ t)).indicator fun _ => ENNReal.ofReal (sdCdf (cdf μ) t) := by
      funext u
      simp only [Set.indicator_apply, mem_Ioi]
    rw [this, lintegral_indicator_const measurableSet_Ioi,
      Measure.restrict_apply measurableSet_Ioi, volume_Ioi_inter_Ioo (hG.nonneg t)]
  have hpt2 : ∀ t, ENNReal.ofReal (sdCdf (cdf μ) t) * ENNReal.ofReal (1 - cdf μ t) ≤
      ENNReal.ofReal ((1 - cdf μ t) ^ ((3 : ℝ) / 2)) := by
    intro t
    have h0 := hG.nonneg t
    have h1 := hG.le_one t
    rw [← ENNReal.ofReal_mul (sdCdf_nonneg _ t)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold sdCdf
    calc √(cdf μ t * (1 - cdf μ t)) * (1 - cdf μ t)
        ≤ √(1 - cdf μ t) * (1 - cdf μ t) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by nlinarith)) (by linarith)
      _ = (1 - cdf μ t) ^ ((3 : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one' (by linarith) (by norm_num)]
          norm_num
  calc ∫⁻ u, (∫⁻ y, ENNReal.ofReal (psiL μ y u ^ 2) ∂μ) ^ ((1 : ℝ) / 2) ∂unifP
      ≤ ∫⁻ u, 2 * (eLpNorm (fun y : ℝ => max (-y) 0) 2 μ + ∫⁻ t in Ioi 0,
          if cdf μ t < u then ENNReal.ofReal (sdCdf (cdf μ) t) else 0) ∂unifP :=
        lintegral_mono_ae hpt
    _ = 2 * (eLpNorm (fun y : ℝ => max (-y) 0) 2 μ + ∫⁻ t in Ioi 0, ∫⁻ u,
          (if cdf μ t < u then ENNReal.ofReal (sdCdf (cdf μ) t) else 0) ∂unifP) := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left measurable_const,
          lintegral_const, measure_univ, mul_one, lintegral_lintegral_swap hgm.aemeasurable]
    _ = 2 * (eLpNorm (fun y : ℝ => max (-y) 0) 2 μ + ∫⁻ t in Ioi 0,
          ENNReal.ofReal (sdCdf (cdf μ) t) * ENNReal.ofReal (1 - cdf μ t)) := by
        simp_rw [hinner]
    _ ≤ 2 * (eLpNorm (fun y : ℝ => max (-y) 0) 2 μ + ∫⁻ t in Ioi 0,
          ENNReal.ofReal ((1 - cdf μ t) ^ ((3 : ℝ) / 2))) :=
        by gcongr with t; exact hpt2 t
    _ < ∞ := ENNReal.mul_lt_top (by norm_num)
        (ENNReal.add_lt_top.mpr ⟨hAfin, hC2.lintegral_lt_top⟩)

end Pregaussian

/-! ### The linear part of the decomposition -/

section Linear

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- For `n ≥ 1`, `u ∈ (0, 1)` and all data `x`, the linear terms of the exact decomposition are
`L_{n,-}(u) + L_{n,+}(u) = n^{-1/2} ∑_{i<n} ψ_{x_i}(u)`. -/
theorem linear_part_eq (hneg : Integrable (fun y => max (-y) 0) μ) (x : ℕ → ℝ) {n : ℕ}
    (hn : 0 < n) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    -(∫ t in Iic 0, empProc μ x n t * (if cdf μ t < u then 1 else 0)) +
        -(∫ t in Ioi 0, empProc μ x n t * (if cdf μ t < u then 1 else 0)) =
      (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, psiL μ (x i) u := by
  have hGC := qGalois_cdf μ
  obtain ⟨h1, h2, -, -⟩ := iqProc_decomposition hneg x hn hu.1.le hu.2
  have hsplit := intervalIntegral.integral_Iic_add_Ioi h1 h2
  have hfun : (fun t => empProc μ x n t * (if cdf μ t < u then (1 : ℝ) else 0)) =
      (Iio (quantileFn (cdf μ) u)).indicator
        (fun t => √(n : ℝ) * (empCdf x n t - cdf μ t)) := by
    funext t
    have ht : cdf μ t < u ↔ t < quantileFn (cdf μ) u := by
      rw [← not_le, ← not_le, hGC u hu t]
    by_cases h : t < quantileFn (cdf μ) u
    · rw [Set.indicator_of_mem (show t ∈ Iio (quantileFn (cdf μ) u) from h)]
      simp only [ht.mpr h, ↓reduceIte, mul_one, empProc]
    · rw [Set.indicator_of_notMem (show t ∉ Iio (quantileFn (cdf μ) u) from h)]
      simp only [mt ht.mp h, ↓reduceIte, mul_zero]
  have hEn : ∫ t in Iic (quantileFn (cdf μ) u), empCdf x n t =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, max (quantileFn (cdf μ) u - x i) 0 := by
    simp only [empCdf]
    rw [integral_const_mul, integral_finsetSum _ fun i _ =>
      integrableOn_Iic_indicator (quantileFn (cdf μ) u) (x i)]
    simp_rw [integral_Iic_indicator]
  have hE := integral_Iic_cdf_eq hneg (quantileFn (cdf μ) u)
  have hint : ∫ t, empProc μ x n t * (if cdf μ t < u then (1 : ℝ) else 0) =
      √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        max (quantileFn (cdf μ) u - x i) 0 -
          ∫ y, max (quantileFn (cdf μ) u - y) 0 ∂μ) := by
    rw [hfun, integral_indicator measurableSet_Iio, ← integral_Iic_eq_integral_Iio,
      integral_const_mul, integral_sub (integrableOn_empCdf_Iic _ n _)
        (integrableOn_cdf_Iic hneg _), hEn, hE]
  have hpsi : ∀ i, psiL μ (x i) u = ∫ y, max (quantileFn (cdf μ) u - y) 0 ∂μ -
      max (quantileFn (cdf μ) u - x i) 0 := by
    intro i
    rw [psiL_of_mem hu, (integral_min_eq hneg _).2.2, min_comm, min_eq_sub_max]
    ring
  rw [← neg_add, hsplit, hint, Finset.sum_congr rfl fun i _ => hpsi i, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  have hinv : (√(n : ℝ))⁻¹ = √(n : ℝ) * (n : ℝ)⁻¹ := by
    symm
    calc √(n : ℝ) * (n : ℝ)⁻¹ = √(n : ℝ) * (√(n : ℝ) * √(n : ℝ))⁻¹ := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
      _ = (√(n : ℝ))⁻¹ := by rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  rw [hinv]
  field_simp
  ring

end Linear

/-! ### The i.i.d. structure -/

section Sample

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} {X : ℕ → Ω → ℝ}

/-- For an i.i.d. sample, the summands `ψ_{X_i}` are independent random elements of
`ℝ → ℝ`. -/
theorem iIndepFun_psiL (hX : IIDSample μ P X) :
    iIndepFun (fun i ω => psiL μ (X i ω)) P :=
  have := hX.isProbabilityMeasure
  hX.indep.comp (fun _ => psiL μ) fun _ => measurable_psiL μ

/-- For an i.i.d. sample, the summands `ψ_{X_i}` are identically distributed in `ℝ → ℝ`. -/
theorem identDistrib_psiL (hX : IIDSample μ P X) (i : ℕ) :
    IdentDistrib (fun ω => psiL μ (X i ω)) (fun ω => psiL μ (X 0 ω)) P P :=
  have := hX.isProbabilityMeasure
  (hX.identDistrib i).comp (measurable_psiL μ)

omit [IsProbabilityMeasure P] in
/-- The kernels `(ω, u) ↦ ψ_{X_i(ω)}(u)` are jointly measurable. -/
theorem measurable_uncurry_psiL_comp [IsProbabilityMeasure μ] (hX : ∀ i, Measurable (X i))
    (i : ℕ) : Measurable (Function.uncurry fun ω => psiL μ (X i ω)) :=
  (measurable_uncurry_psiL μ).comp (((hX i).comp measurable_fst).prodMk measurable_snd)

/-- For an i.i.d. sample with `E[X₋] < ∞`: pointwise mean zero for `unifP`-a.e. `u`. -/
theorem ae_integrable_psiL_and_integral_eq_zero (hX : IIDSample μ P X)
    (hneg : Integrable (fun y => max (-y) 0) μ) :
    ∀ᵐ u ∂unifP, Integrable (fun ω => psiL μ (X 0 ω) u) P ∧
      ∫ ω, psiL μ (X 0 ω) u ∂P = 0 := by
  have := hX.isProbabilityMeasure
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  obtain ⟨hi, hz⟩ := integrable_psiL_and_integral_eq_zero hneg hu
  have hφm : Measurable fun y => psiL μ y u :=
    (measurable_uncurry_psiL μ).comp (measurable_id.prodMk measurable_const)
  have hi' : Integrable (fun y => psiL μ y u) (P.map (X 0)) := by
    rw [hX.map_eq]; exact hi
  have hz' : ∫ y, psiL μ y u ∂(P.map (X 0)) = 0 := by
    rw [hX.map_eq]; exact hz
  refine ⟨(integrable_map_measure hφm.aestronglyMeasurable
    (hX.measurable 0).aemeasurable).mp hi', ?_⟩
  rw [← integral_map (hX.measurable 0).aemeasurable hφm.aestronglyMeasurable]
  exact hz'

end Sample

end QuantileProcess.IntegratedQuantile
