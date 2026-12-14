/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.TailsAlexiewicz

/-!
# The pathwise decomposition and the linear part of the bootstrap

**Pathwise decomposition** (deterministic). For cdfs `F`, `G` with
`∫_{-∞}^0 F, ∫_{-∞}^0 G < ∞` and `u ∈ (0, 1)`, the quantiles are integrable on `(0, u]`,
`∫ |G - F| 1{F < u} < ∞`, and
`(J_u G⁻¹)(u) - (J_u F⁻¹)(u) = -∫ (G - F) 1{F < u} + ρ(u; G, F)`,
`ρ(u; G, F) = ∫ r(u; G(x), F(x)) dx` (`pathwise_decomposition`); `r` is `remainderKernel`, with
`0 ≤ r(u; a, b) ≤ |a - b| 1{|u - b| ≤ |a - b|}` (`remainderKernel_nonneg`,
`remainderKernel_le`). If `ρ(u; G, F)` is finite for every `u ∈ (0, 1)`, then
`∫_0^1 ρ(u; G, F) du = ½ ∫ (G - F)²` in `[0, ∞]` (`lintegral_pathwise_remainder`).

**The linear part.** With `φ_x(u) = x ∧ Q(u) - 0 ∧ Q(u)` (`phiL`) and
`m(u) = ∫ (1{x ≥ 0} - F(x)) 1{F(x) < u} dx` (`meanL`), for a law `μ` with cdf `F`:
* (a) `φ_x` has the sign of `x`; `‖φ_x‖_{L¹} = |K(x)|`, `‖φ_x - φ_y‖_{L¹} = |K(x) - K(y)| ≤ |x - y|`
  (the `A(0,1)` norms are the same, since the functions have constant sign);
* (b) `m(u) = ∫ φ_y(u) dμ(y)`, so `ψ_x = φ_x - m` is `psiL μ x` on `(0, 1)`; under (W),
  `x ↦ ψ_x` is continuous into `L¹(0, 1)` (`psiL1`), `ψ_X` is Bochner integrable with mean `0`
  for `X ~ μ`, and `‖ψ_x‖_{L¹} ≤ |K(x)| + ∫ |K| dμ` (`psiL1_props`);
* (c) for a finitely supported cdf `G = ∑_j w_j 1{x_j ≤ ·}`,
  `-∫ (G - F) 1{F < u} = ∑_j w_j ψ_{x_j}(u)` (`neg_integral_finiteCdf_sub`).
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

/-! ### The pathwise decomposition -/

section Pathwise

variable {F G : ℝ → ℝ}

/-- The Galois connection of a cdf with its quantileFn. -/
theorem _root_.QuantileProcess.Core.IsCDF.qGalois (hG : IsCDF G) : QGalois G := fun _ hv _ => hG.quantile_le_iff hv

/-- If `∫_{-∞}^0 G < ∞`, the quantileFn of `G` is integrable on `(0, u]` for `u < 1`. -/
theorem _root_.QuantileProcess.Core.IsCDF.integrableOn_quantileFn_Ioc (hG : IsCDF G) (hGl : IntegrableOn G (Iic 0)) {u : ℝ}
    (hu1 : u < 1) : IntegrableOn (quantileFn G) (Ioc 0 u) := by
  refine integrableOn_quantile_of_neg hG.qGalois
    ⟨(hG.qGalois.aemeasurable.neg.max aemeasurable_const).aestronglyMeasurable, ?_⟩ hu1
  rw [hasFiniteIntegral_iff_ofReal (f := fun v => max (-quantileFn G v) 0)
      (ae_of_all _ fun v => le_max_right (-quantileFn G v) 0),
    ← lintegral_Iic_eq_lintegral_quantile_neg hG.mono.measurable hG.le_one hG.qGalois]
  exact hGl.lintegral_lt_top

/-- **The pathwise decomposition.** The hypothesis `∫ |G - F| 1{F < u} < ∞` follows
from the other hypotheses and is part of the conclusion here. -/
theorem pathwise_decomposition (hF : IsCDF F) (hG : IsCDF G) (hFl : IntegrableOn F (Iic 0))
    (hGl : IntegrableOn G (Iic 0)) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    Integrable (fun x => (G x - F x) * (if F x < u then 1 else 0)) ∧
    IntegrableOn (quantileFn G) (Ioc 0 u) ∧ IntegrableOn (quantileFn F) (Ioc 0 u) ∧
      Integrable (fun x => remainderKernel u (G x) (F x)) ∧
      intQuantileFn G u - intQuantileFn F u =
        -(∫ x, (G x - F x) * (if F x < u then 1 else 0)) +
          ∫ x, remainderKernel u (G x) (F x) := by
  have hGQ := hG.integrableOn_quantileFn_Ioc hGl hu.2
  have hFQ := hF.integrableOn_quantileFn_Ioc hFl hu.2
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hF.tendsto_atTop.eventually (lt_mem_nhds hu.2))
  obtain ⟨hi, hr, heq⟩ := intQuantileFn_sub_eq hG.mono.measurable hF.mono.measurable hG.nonneg
    hF.nonneg hG.le_one hF.le_one hG.qGalois hF.qGalois hGl hFl hu.1.le hu.2.le hGQ hFQ
    (fun x hx => (hM x hx).le)
  have hfun : (fun x => (G x - F x) * (if F x < u then (1 : ℝ) else 0)) =
      fun x => if F x < u then G x - F x else 0 := by
    funext x
    split_ifs <;> ring
  rw [hfun]
  exact ⟨hi, hGQ, hFQ, hr, heq⟩

/-- **The pathwise decomposition**, the integral of the remainder. -/
theorem lintegral_pathwise_remainder (hF : IsCDF F) (hG : IsCDF G)
    (hall : ∀ u ∈ Ioo (0 : ℝ) 1, Integrable fun x => remainderKernel u (G x) (F x)) :
    ∫⁻ u in Ioo 0 1, ENNReal.ofReal (∫ x, remainderKernel u (G x) (F x)) =
      ENNReal.ofReal (1 / 2) * ∫⁻ x, ENNReal.ofReal ((G x - F x) ^ 2) := by
  have hrm := measurable_remainderKernel_comp hG.mono.measurable hF.mono.measurable
  have h1 : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ENNReal.ofReal (∫ x, remainderKernel u (G x) (F x)) =
        ∫⁻ x, ENNReal.ofReal (remainderKernel u (G x) (F x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact ofReal_integral_eq_lintegral_ofReal (hall u hu)
      (ae_of_all _ fun x => remainderKernel_nonneg _ _ _)
  have h2 : ∀ x, ∫⁻ u in Ioo 0 1, ENNReal.ofReal (remainderKernel u (G x) (F x)) =
      ENNReal.ofReal ((G x - F x) ^ 2 / 2) := fun x =>
    lintegral_remainderKernel (hG.nonneg x) (hG.le_one x) (hF.nonneg x) (hF.le_one x)
  rw [lintegral_congr_ae h1,
    lintegral_lintegral_swap (f := fun u x => ENNReal.ofReal (remainderKernel u (G x) (F x)))
      (ENNReal.measurable_ofReal.comp hrm).aemeasurable,
    lintegral_congr h2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

end Pathwise

/-! ### The linear part -/

section LinearPart

/-- `φ_x(u) = x ∧ Q(u) - 0 ∧ Q(u)` on `(0, 1)`, and `0` elsewhere. -/
noncomputable def phiL (F : ℝ → ℝ) (x u : ℝ) : ℝ :=
  if u ∈ Ioo (0 : ℝ) 1 then min x (quantileFn F u) - min 0 (quantileFn F u) else 0

/-- `m(u) = ∫ (1{x ≥ 0} - F(x)) 1{F(x) < u} dx`. -/
noncomputable def meanL (F : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ x, ((if 0 ≤ x then 1 else 0) - F x) * (if F x < u then 1 else 0)

variable {F : ℝ → ℝ}

theorem phiL_of_mem {x u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    phiL F x u = min x (quantileFn F u) - min 0 (quantileFn F u) := by
  simp only [phiL, hu, ↓reduceIte]

/-- **The linear part (a)**: `φ_x` has the sign of `x`. -/
theorem phiL_nonneg_iff (x : ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (0 ≤ x → 0 ≤ phiL F x u) ∧ (x ≤ 0 → phiL F x u ≤ 0) := by
  rw [phiL_of_mem hu]
  exact ⟨fun hx => sub_nonneg.mpr (min_le_min hx le_rfl),
    fun hx => sub_nonpos.mpr (min_le_min hx le_rfl)⟩

/-- `(x, u) ↦ φ_x(u)` is jointly measurable. -/
theorem measurable_uncurry_phiL (hF : IsCDF F) : Measurable (Function.uncurry (phiL F)) := by
  have hQ := measurable_quantileOn hF.qGalois
  have : Function.uncurry (phiL F) = fun p : ℝ × ℝ => if p.2 ∈ Ioo (0 : ℝ) 1 then
      min p.1 (quantileOn F p.2) - min 0 (quantileOn F p.2) else 0 := by
    funext p
    show phiL F p.1 p.2 = _
    by_cases hp : p.2 ∈ Ioo (0 : ℝ) 1 <;> simp only [phiL, quantileOn, hp, ↓reduceIte]
  rw [this]
  exact Measurable.ite (measurable_snd measurableSet_Ioo)
    ((measurable_fst.min (hQ.comp measurable_snd)).sub
      (measurable_const.min (hQ.comp measurable_snd))) measurable_const

theorem measurable_phiL_apply (hF : IsCDF F) (x : ℝ) : Measurable (phiL F x) :=
  (measurable_uncurry_phiL hF).comp (measurable_const.prodMk measurable_id)

theorem abs_phiL_le (F : ℝ → ℝ) (x u : ℝ) : |phiL F x u| ≤ |x| := by
  unfold phiL
  split_ifs
  · rw [abs_le]
    simp only [min_def]
    split_ifs <;> constructor <;> linarith [le_abs_self x, neg_abs_le x]
  · simp

theorem memLp_phiL (hF : IsCDF F) (x : ℝ) : MemLp (phiL F x) 1 unifP := by
  rw [memLp_one_iff_integrable]
  exact Integrable.of_bound (measurable_phiL_apply hF x).aestronglyMeasurable |x|
    (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact abs_phiL_le F x u)

/-- `∫_0^1 φ_x = K(x)`. -/
theorem integral_phiL (hF : IsCDF F) (x : ℝ) : ∫ u in Ioo 0 1, phiL F x u = intSurvivalFn F x := by
  have h : ∫ u in Ioo 0 1, phiL F x u =
      ∫ u in Ioo 0 1, (min x (quantileFn F u) - min 0 (quantileFn F u)) :=
    setIntegral_congr_fun measurableSet_Ioo fun u hu => phiL_of_mem hu
  rw [h, integral_min_quantile_eq hF x le_rfl, intSurvivalFn]
  exact intervalIntegral.integral_congr fun t _ => max_eq_left (sub_nonneg.mpr (hF.le_one t))

/-- `|K(x) - K(y)| ≤ |x - y|`. -/
theorem abs_intSurvivalFn_sub_le (hF : IsCDF F) (x y : ℝ) : |intSurvivalFn F x - intSurvivalFn F y| ≤ |x - y| := by
  have h := intervalIntegral.integral_interval_sub_left (hF.intervalIntegrable_fbar 0 x)
    (hF.intervalIntegrable_fbar 0 y)
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x) (C := 1)
    (f := fun t => 1 - F t) fun t _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hF.fbar_nonneg t)]
      exact hF.fbar_le_one t
  rw [Real.norm_eq_abs, one_mul] at hb
  simp only [intSurvivalFn]
  rw [h]
  exact hb

/-- **The linear part (a)**: `‖φ_x - φ_y‖_{L¹} = |K(x) - K(y)| ≤ |x - y|`; with `y = 0`,
`‖φ_x‖_{L¹} = |K(x)|`. -/
theorem integral_abs_phiL_sub (hF : IsCDF F) (x y : ℝ) :
    ∫ u in Ioo 0 1, |phiL F x u - phiL F y u| = |intSurvivalFn F x - intSurvivalFn F y| ∧
      |intSurvivalFn F x - intSurvivalFn F y| ≤ |x - y| := by
  refine ⟨?_, abs_intSurvivalFn_sub_le hF x y⟩
  have hI : ∀ z, IntegrableOn (phiL F z) (Ioo 0 1) := fun z =>
    memLp_one_iff_integrable.mp (memLp_phiL hF z)
  rcases le_total y x with hxy | hxy
  · have hnn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ phiL F x u - phiL F y u := fun u hu => by
      rw [phiL_of_mem hu, phiL_of_mem hu]
      linarith [min_le_min hxy (le_refl (quantileFn F u))]
    have h0 := setIntegral_nonneg (μ := volume) measurableSet_Ioo hnn
    rw [setIntegral_congr_fun measurableSet_Ioo fun u hu => abs_of_nonneg (hnn u hu)]
    rw [integral_sub (hI x) (hI y), integral_phiL hF, integral_phiL hF] at h0 ⊢
    exact (abs_of_nonneg h0).symm
  · have hnp : ∀ u ∈ Ioo (0 : ℝ) 1, phiL F x u - phiL F y u ≤ 0 := fun u hu => by
      rw [phiL_of_mem hu, phiL_of_mem hu]
      linarith [min_le_min hxy (le_refl (quantileFn F u))]
    have h0 := setIntegral_nonpos (μ := volume) measurableSet_Ioo hnp
    rw [setIntegral_congr_fun measurableSet_Ioo fun u hu => abs_of_nonpos (hnp u hu),
      integral_neg]
    rw [integral_sub (hI x) (hI y), integral_phiL hF, integral_phiL hF] at h0 ⊢
    exact (abs_of_nonpos h0).symm

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- **The linear part (b)**: `m(u)` is finite and equals `∫ φ_y(u) dμ(y)`; hence
`ψ_x(u) = φ_x(u) - m(u)` is `psiL`. -/
theorem meanL_eq_integral (hneg : Integrable (fun y => max (-y) 0) μ)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    Integrable (fun x => ((if 0 ≤ x then 1 else 0) - cdf μ x) *
        (if cdf μ x < u then 1 else 0)) ∧
      Integrable (fun y => phiL (cdf μ) y u) μ ∧
      meanL (cdf μ) u = ∫ y, phiL (cdf μ) y u ∂μ ∧
      ∀ x, psiL μ x u = phiL (cdf μ) x u - meanL (cdf μ) u := by
  have hGC := qGalois_cdf μ
  set q := quantileFn (cdf μ) u with hq
  have hx : ∀ x, cdf μ x < u ↔ x < q := fun x => by rw [← not_le, ← not_le, hGC u hu x]
  have hfun : (fun x => ((if 0 ≤ x then (1 : ℝ) else 0) - cdf μ x) *
      (if cdf μ x < u then 1 else 0)) =
      (Iio q).indicator fun x => (if 0 ≤ x then (1 : ℝ) else 0) - cdf μ x := by
    funext x
    by_cases h : x < q
    · rw [Set.indicator_of_mem (show x ∈ Iio q from h)]
      simp only [(hx x).mpr h, ↓reduceIte, mul_one]
    · rw [Set.indicator_of_notMem (show x ∉ Iio q from h)]
      simp only [mt (hx x).mp h, ↓reduceIte, mul_zero]
  have hIic : IntegrableOn (fun x => (if 0 ≤ x then (1 : ℝ) else 0) - cdf μ x) (Iic q) :=
    (integrableOn_Iic_indicator q 0).sub (integrableOn_cdf_Iic hneg q)
  have hint : Integrable (fun x => ((if 0 ≤ x then (1 : ℝ) else 0) - cdf μ x) *
      (if cdf μ x < u then 1 else 0)) := by
    rw [hfun]
    exact (integrable_indicator_iff measurableSet_Iio).mpr (hIic.mono_set Iio_subset_Iic_self)
  have hmeanL : meanL (cdf μ) u = max q 0 - ∫ y, max (q - y) 0 ∂μ := by
    rw [meanL, hfun, integral_indicator measurableSet_Iio, ← integral_Iic_eq_integral_Iio,
      integral_sub (integrableOn_Iic_indicator q 0) (integrableOn_cdf_Iic hneg q),
      integral_Iic_indicator, integral_Iic_cdf_eq hneg, sub_zero]
  obtain ⟨hY, -, hYeq⟩ := integral_min_eq hneg q
  have hphi : (fun y => phiL (cdf μ) y u) = fun y => min y q - min 0 q :=
    funext fun y => phiL_of_mem hu
  have hmin0 : min 0 q = q - max q 0 := by
    rcases le_total q 0 with h | h
    · rw [min_eq_right h, max_eq_right h]; ring
    · rw [min_eq_left h, max_eq_left h]; ring
  refine ⟨hint, ?_, ?_, fun x => ?_⟩
  · rw [hphi]
    exact hY.sub (integrable_const _)
  · rw [hphi, integral_sub hY (integrable_const _), integral_const, hYeq, hmeanL, hmin0]
    simp only [probReal_univ, one_smul]
    ring
  · rw [psiL_of_mem hu, phiL_of_mem hu, ← hq, hYeq, hmeanL, hmin0]
    ring

/-- `f ↦ ∫_s f` as a continuous linear functional on `L¹(0, 1)`. -/
private noncomputable def setIntegralL1 (s : Set ℝ) : Lp ℝ 1 unifP →L[ℝ] ℝ where
  toFun f := ∫ u in s, f u ∂unifP
  map_add' f g := by
    rw [← integral_add (L1.integrable_coeFn f).integrableOn (L1.integrable_coeFn g).integrableOn]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_add f g)] with u hu
    rw [hu, Pi.add_apply]
  map_smul' c f := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c f)] with u hu
    rw [hu, Pi.smul_apply, smul_eq_mul]
  cont := continuous_setIntegral s

private theorem setIntegralL1_apply (s : Set ℝ) (f : Lp ℝ 1 unifP) :
    setIntegralL1 s f = ∫ u in s, f u ∂unifP :=
  rfl

/-- **The linear part (b)**: under (W), `x ↦ ψ_x` is continuous into `L¹(0, 1)`, `y ↦ ψ_y` has
Bochner mean `0` under `μ`, and `‖ψ_x‖_{L¹} ≤ |K(x)| + ∫ |K| dμ`. -/
theorem psiL1_props (hW : CondW μ) :
    Continuous (psiL1 μ) ∧ Integrable (fun y => psiL1 μ y) μ ∧
      ∫ y, psiL1 μ y ∂μ = 0 ∧
      ∀ x, ‖psiL1 μ x‖ ≤ |intSurvivalFn (cdf μ) x| + ∫ y, |intSurvivalFn (cdf μ) y| ∂μ := by
  have hF := isCDF_cdf μ
  have hcoe : ∀ x, (psiL1 μ x : ℝ → ℝ) =ᵐ[unifP] psiL μ x := fun x =>
    psiL1_eq hW x ▸ (memLp_psiL hW x).coeFn_toLp
  have hpsi : ∀ x, ∀ u ∈ Ioo (0 : ℝ) 1,
      psiL μ x u = phiL (cdf μ) x u - meanL (cdf μ) u := fun x u hu =>
    (meanL_eq_integral hW.1 hu).2.2.2 x
  -- `‖ψ_x - ψ_y‖ = |K(x) - K(y)|`
  have hdist : ∀ x y, dist (psiL1 μ x) (psiL1 μ y) =
      |intSurvivalFn (cdf μ) x - intSurvivalFn (cdf μ) y| := by
    intro x y
    rw [L1.dist_eq_integral_dist, ← (integral_abs_phiL_sub hF x y).1]
    refine integral_congr_ae ?_
    filter_upwards [hcoe x, hcoe y, ae_restrict_mem measurableSet_Ioo] with u h1 h2 hu
    rw [h1, h2, Real.dist_eq, hpsi x u hu, hpsi y u hu]
    congr 1
    ring
  have hcont : Continuous (psiL1 μ) := by
    refine (LipschitzWith.of_dist_le_mul fun x y => ?_ : LipschitzWith 1 (psiL1 μ)).continuous
    rw [hdist, NNReal.coe_one, one_mul, Real.dist_eq]
    exact abs_intSurvivalFn_sub_le hF x y
  -- integrability
  have hKint : Integrable (fun y => intSurvivalFn (cdf μ) y) μ :=
    (integrable_intSurvivalFn_and_endpointPhi_eq hW).1
  have hK0 : intSurvivalFn (cdf μ) 0 = 0 := intervalIntegral.integral_same
  have hnorm0 : ∀ x, ‖psiL1 μ x‖ ≤ |intSurvivalFn (cdf μ) x| + ‖psiL1 μ 0‖ := by
    intro x
    have h1 := norm_sub_norm_le (psiL1 μ x) (psiL1 μ 0)
    rw [← dist_eq_norm, hdist, hK0, sub_zero] at h1
    linarith
  have hint : Integrable (fun y => psiL1 μ y) μ :=
    (hKint.abs.add (integrable_const ‖psiL1 μ 0‖)).mono'
      (hcont.comp_aestronglyMeasurable measurable_id.aestronglyMeasurable)
      (ae_of_all _ fun y => hnorm0 y)
  -- the Bochner mean is `0`
  have hjm : Measurable fun p : ℝ × ℝ => psiL μ p.1 p.2 :=
    (measurable_uncurry_psiL μ).comp (measurable_fst.prodMk measurable_snd)
  have hmean : ∫ y, psiL1 μ y ∂μ = 0 := by
    set f := ∫ y, psiL1 μ y ∂μ with hf
    have hs : ∀ s, MeasurableSet s → ∫ u in s, f u ∂unifP = 0 := by
      intro s hs
      have hprod : Integrable (Function.uncurry fun y u => psiL μ y u)
          (μ.prod (unifP.restrict s)) := by
        refine (integrable_prod_iff hjm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun y =>
          (memLp_one_iff_integrable.mp (memLp_psiL hW y)).integrableOn, ?_⟩
        refine hint.norm.mono'
          (hjm.norm.stronglyMeasurable.integral_prod_right' (ν := unifP.restrict s)).aestronglyMeasurable
          (ae_of_all _ fun y => ?_)
        have hI : Integrable (fun u => ‖psiL μ y u‖) unifP :=
          (memLp_one_iff_integrable.mp (memLp_psiL hW y)).norm
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
          L1.norm_eq_integral_norm]
        calc ∫ u in s, ‖psiL μ y u‖ ∂unifP ≤ ∫ u, ‖psiL μ y u‖ ∂unifP :=
              setIntegral_le_integral hI (ae_of_all _ fun _ => norm_nonneg _)
          _ = ∫ u, ‖psiL1 μ y u‖ ∂unifP :=
              integral_congr_ae ((hcoe y).mono fun u hu => by simp only [hu])
      have h1 := (setIntegralL1 s).integral_comp_comm hint
      simp only [setIntegralL1_apply] at h1
      rw [← h1]
      calc ∫ y, ∫ u in s, psiL1 μ y u ∂unifP ∂μ
          = ∫ y, ∫ u in s, psiL μ y u ∂unifP ∂μ :=
            integral_congr_ae (ae_of_all _ fun y =>
              integral_congr_ae (ae_restrict_of_ae (hcoe y)))
        _ = ∫ u in s, ∫ y, psiL μ y u ∂μ ∂unifP := integral_integral_swap hprod
        _ = 0 := by
          refine (integral_congr_ae ?_).trans (integral_zero _ _)
          filter_upwards [ae_restrict_of_ae
            (ae_restrict_mem measurableSet_Ioo : ∀ᵐ u ∂unifP, u ∈ Ioo (0 : ℝ) 1)] with u hu
          exact (integrable_psiL_and_integral_eq_zero hW.1 hu).2
    have hae : (f : ℝ → ℝ) =ᵐ[unifP] 0 :=
      ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite
        (fun s _ _ => (L1.integrable_coeFn f).integrableOn) (fun s hs' _ => hs s hs')
    exact (Lp.eq_zero_iff_ae_eq_zero).mpr hae
  refine ⟨hcont, hint, hmean, fun x => ?_⟩
  -- the norm bound, from the mean-zero property
  have hsub : psiL1 μ x = ∫ y, (psiL1 μ x - psiL1 μ y) ∂μ := by
    rw [integral_sub (integrable_const _) hint, hmean, sub_zero, integral_const]
    simp
  have hKd : Integrable (fun y => |intSurvivalFn (cdf μ) x - intSurvivalFn (cdf μ) y|) μ :=
    ((integrable_const _).sub hKint).abs
  rw [hsub]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ y, ‖psiL1 μ x - psiL1 μ y‖ ∂μ
      = ∫ y, |intSurvivalFn (cdf μ) x - intSurvivalFn (cdf μ) y| ∂μ := by
        simp_rw [← dist_eq_norm, hdist]
    _ ≤ ∫ y, (|intSurvivalFn (cdf μ) x| + |intSurvivalFn (cdf μ) y|) ∂μ :=
        integral_mono hKd ((integrable_const _).add hKint.abs) fun y => abs_sub _ _
    _ = |intSurvivalFn (cdf μ) x| + ∫ y, |intSurvivalFn (cdf μ) y| ∂μ := by
        rw [integral_add (integrable_const _) hKint.abs, integral_const]
        simp

/-- **The linear part (c)**: for a finitely supported cdf
`G = ∑_{j<k} w_j 1{x_j ≤ ·}` (`w_j ≥ 0`, `∑ w_j = 1`),
`-∫ (G - F) 1{F < u} = ∑_j w_j ψ_{x_j}(u)` for `u ∈ (0, 1)`. -/
theorem neg_integral_finiteCdf_sub (hneg : Integrable (fun y => max (-y) 0) μ) {k : ℕ} (w x : Fin k → ℝ)
    (hw1 : ∑ j, w j = 1) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    Integrable (fun t => ((∑ j, w j * (if x j ≤ t then 1 else 0)) - cdf μ t) *
        (if cdf μ t < u then 1 else 0)) ∧
      -(∫ t, ((∑ j, w j * (if x j ≤ t then 1 else 0)) - cdf μ t) *
        (if cdf μ t < u then 1 else 0)) = ∑ j, w j * psiL μ (x j) u := by
  have hGC := qGalois_cdf μ
  set q := quantileFn (cdf μ) u with hq
  have ht : ∀ t, cdf μ t < u ↔ t < q := fun t => by rw [← not_le, ← not_le, hGC u hu t]
  have hfun : (fun t => ((∑ j, w j * (if x j ≤ t then (1 : ℝ) else 0)) - cdf μ t) *
      (if cdf μ t < u then 1 else 0)) =
      (Iio q).indicator fun t => (∑ j, w j * (if x j ≤ t then (1 : ℝ) else 0)) - cdf μ t := by
    funext t
    by_cases h : t < q
    · rw [Set.indicator_of_mem (show t ∈ Iio q from h)]
      simp only [(ht t).mpr h, ↓reduceIte, mul_one]
    · rw [Set.indicator_of_notMem (show t ∉ Iio q from h)]
      simp only [mt (ht t).mp h, ↓reduceIte, mul_zero]
  have hGI : IntegrableOn (fun t => ∑ j, w j * (if x j ≤ t then (1 : ℝ) else 0)) (Iic q) :=
    integrable_finsetSum _ fun j _ => (integrableOn_Iic_indicator q (x j)).const_mul (w j)
  have hIic : IntegrableOn (fun t => (∑ j, w j * (if x j ≤ t then (1 : ℝ) else 0)) -
      cdf μ t) (Iic q) := hGI.sub (integrableOn_cdf_Iic hneg q)
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact (integrable_indicator_iff measurableSet_Iio).mpr (hIic.mono_set Iio_subset_Iic_self)
  have hpsi : ∀ j, psiL μ (x j) u = ∫ y, max (q - y) 0 ∂μ - max (q - x j) 0 := by
    intro j
    rw [psiL_of_mem hu, ← hq, (integral_min_eq hneg q).2.2, min_comm, min_eq_sub_max]
    ring
  rw [hfun, integral_indicator measurableSet_Iio, ← integral_Iic_eq_integral_Iio,
    integral_sub hGI (integrableOn_cdf_Iic hneg q),
    integral_finsetSum _ fun j _ => (integrableOn_Iic_indicator q (x j)).const_mul (w j),
    integral_Iic_cdf_eq hneg]
  simp_rw [integral_const_mul, integral_Iic_indicator, hpsi, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hw1]
  ring

end LinearPart

end QuantileProcess.IntegratedQuantile
