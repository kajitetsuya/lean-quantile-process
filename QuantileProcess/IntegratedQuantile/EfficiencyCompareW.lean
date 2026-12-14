/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.EfficiencyRemarks
import QuantileProcess.IntegratedQuantile.TailsLinearBound
import QuantileProcess.IntegratedQuantile.Duality
import QuantileProcess.IntegratedQuantile.EfficiencyIntegral
import QuantileProcess.IntegratedQuantile.LimitsKernel

/-!
# The influence function under (W), the area functional, and the duality maximizer

Let `P` be a law on `ℝ` with cdf `F`, `K(x) = ∫_0^x (1 - F)` and `ψ_x = psiL1 P x ∈ L¹(0, 1)`
the influence function of the generalized Lorenz curve; `ι = primL1`.

* Under (W) (no finite mean), `ψ_x` has `|K(x)| - E|K(X₁)| ≤ ‖ψ_x‖ ≤ |K(x)| + E|K(X₁)|` in
  `L¹(0, 1)` and in `A(0, 1)` (`psiL1_norm_bounds_W`), so `ψ ∈ L²(P)` iff `E K(X)² < ∞`, in both spaces.
* The area functional: `S(P) = ∫_0^1 GL_P = ∫_0^1 (1 - u) Q(u) du` under (W)
  (`areaS_eq_W`), with `(1 - u) Q(u)` integrable on `(0, 1)`
  (`integrableOn_one_sub_mul_quantileFn`).
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core QuantileProcess.External

variable {P : Measure ℝ} [IsProbabilityMeasure P]

/-! ### Norm bounds for the influence function under (W) -/

/-- **Norm bounds for `ψ_x`** under (W) (no finite mean):
`|K(x)| - E|K(X₁)| ≤ ‖ψ_x‖ ≤ |K(x)| + E|K(X₁)|` in `L¹(0, 1)` and in `A(0, 1)`. -/
theorem psiL1_norm_bounds_W (hW : CondW P) (x : ℝ) :
    |intSurvivalFn (cdf P) x| - ∫ y, |intSurvivalFn (cdf P) y| ∂P ≤ ‖psiL1 P x‖ ∧
      ‖psiL1 P x‖ ≤ |intSurvivalFn (cdf P) x| + ∫ y, |intSurvivalFn (cdf P) y| ∂P ∧
      |intSurvivalFn (cdf P) x| - ∫ y, |intSurvivalFn (cdf P) y| ∂P ≤
        ‖primL1 (psiL1 P x)‖ ∧
      ‖primL1 (psiL1 P x)‖ ≤
        |intSurvivalFn (cdf P) x| + ∫ y, |intSurvivalFn (cdf P) y| ∂P := by
  set ψ := psiL1 P x with hψ
  set K := intSurvivalFn (cdf P) with hK
  have hup : ‖ψ‖ ≤ |K x| + ∫ y, |K y| ∂P := (psiL1_props hW).2.2.2 x
  have hi : primL1 ψ 1 = K x - ∫ y, K y ∂P := primL1_psiL1_one hW x
  have hlow : |K x| - ∫ y, |K y| ∂P ≤ ‖primL1 ψ‖ := by
    have h1 := ContinuousMap.norm_coe_le_norm (primL1 ψ) 1
    rw [hi, Real.norm_eq_abs] at h1
    have h2 : |∫ y, K y ∂P| ≤ ∫ y, |K y| ∂P := abs_integral_le_integral_abs
    have h3 := abs_sub_abs_le_abs_sub (K x) (∫ y, K y ∂P)
    linarith
  have hP := norm_primL1_apply_le ψ
  exact ⟨hlow.trans hP, hup, hlow, hP.trans hup⟩

/-! ### Bochner integrability of `h ψ` -/

/-! ### The area functional under (W) -/

/-- `∫_{(0,1)} 1_{[v, ∞)}(u) c du = (1 - v) c` for `v ∈ (0, 1)`. -/
theorem setIntegral_Ioo_indicator_Ici {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) (c : ℝ) :
    ∫ u in Ioo 0 1, (Ici v).indicator (fun _ => c) u = (1 - v) * c := by
  rw [setIntegral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul]
  have hs : Ioo (0 : ℝ) 1 ∩ Ici v = Ico v 1 := by
    ext u
    simp only [mem_inter_iff, mem_Ioo, mem_Ici, mem_Ico]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h2, h1⟩
      exact ⟨⟨hv.1.trans_le h2, h1⟩, h2⟩
  rw [hs, Real.volume_real_Ico_of_le hv.2.le]

/-- `∫_0^1 ∫_0^u f = ∫_0^1 (1 - u) f(u) du` when `(1 - u) f(u)` is integrable on `(0, 1)`
(`f` itself need not be). -/
theorem integral_intervalIntegral_eq_one_sub_mul {f : ℝ → ℝ}
    (hfm : AEStronglyMeasurable f (volume.restrict (Ioo (0 : ℝ) 1)))
    (hf : IntegrableOn (fun u => (1 - u) * f u) (Ioo 0 1)) :
    ∫ u in Ioo 0 1, (∫ v in (0 : ℝ)..u, f v) = ∫ u in Ioo 0 1, (1 - u) * f u := by
  set g : ℝ × ℝ → ℝ := {p : ℝ × ℝ | p.2 ≤ p.1}.indicator fun p => f p.2 with hg
  have eg : ∀ u v, g (u, v) = (Ici v).indicator (fun _ => f v) u := fun u v => by
    simp only [hg, indicator_apply, mem_ofPred_eq, mem_Ici]
  have hgm : AEStronglyMeasurable g
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
    (hfm.comp_snd).indicator (measurableSet_le measurable_snd measurable_fst)
  have hint : Integrable (Function.uncurry fun u v => g (u, v))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    have e : (Function.uncurry fun u v => g (u, v)) = g := by
      funext p
      rfl
    rw [e, integrable_prod_iff' hgm]
    refine ⟨ae_of_all _ fun v => ?_, ?_⟩
    · simp_rw [eg]
      exact (integrable_const (f v)).indicator measurableSet_Ici
    · refine hf.norm.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      simp_rw [eg, norm_indicator_eq_indicator_norm]
      rw [setIntegral_Ioo_indicator_Ici hv, norm_mul, Real.norm_eq_abs,
        abs_of_pos (by linarith [hv.2] : (0 : ℝ) < 1 - v)]
  have h1 : ∀ u ∈ Ioo (0 : ℝ) 1, ∫ v in (0 : ℝ)..u, f v = ∫ v in Ioo 0 1, g (u, v) := by
    intro u hu
    have e : ∀ v, g (u, v) = (Iic u).indicator f v := fun v => by
      simp only [hg, indicator_apply, mem_ofPred_eq, mem_Iic]
    simp_rw [e]
    rw [setIntegral_indicator measurableSet_Iic, intervalIntegral.integral_of_le hu.1.le]
    have hs : Ioo (0 : ℝ) 1 ∩ Iic u = Ioc 0 u := by
      ext v
      simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc]
      constructor
      · rintro ⟨⟨h0, -⟩, h2⟩
        exact ⟨h0, h2⟩
      · rintro ⟨h0, h2⟩
        exact ⟨⟨h0, h2.trans_lt hu.2⟩, h2⟩
    rw [hs]
  rw [setIntegral_congr_fun measurableSet_Ioo h1, integral_integral_swap hint]
  refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
  simp_rw [eg]
  exact setIntegral_Ioo_indicator_Ici hv (f v)

/-- **The area functional** under (W) (no finite mean):
`S(P) = ∫_0^1 GL_P = ∫_0^1 (1 - u) Q(u) du`. -/
theorem areaS_eq_W (hW : CondW P) :
    areaS P = ∫ u in Ioo 0 1, (1 - u) * quantileFn (cdf P) u :=
  integral_intervalIntegral_eq_one_sub_mul
    (isCDF_cdf P).aemeasurable_quantileFn.aestronglyMeasurable
    (integrableOn_one_sub_mul_quantileFn hW)

/-! ### `G⁻¹(u)` is a maximizer in the integrated duality -/

end QuantileProcess.IntegratedQuantile
