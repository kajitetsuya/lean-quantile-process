/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.QuantileL1.Density
import QuantileProcess.Core.Cdf.Law

/-!
# The candidate derivative `h ↦ -(h ∘ Q) q` (Lemma 2.1)

Let `F` be a cdf whose quantile function `Q` is locally absolutely continuous, with density `q`.

* `lintegral_comp_quantileFn_mul_density`, display (7):
  `∫_0^1 |h(Q(u))| q(u) du = ∫_{α_F}^{β_F} |h(x)| dx` for Borel `h`.
* `integrableOn_comp_quantileFn_mul_density` (**Lemma 2.1**): `(h ∘ Q) q ∈ L¹(0, 1)` for every
  integrable Borel `h`, with `‖(h ∘ Q) q‖₁ ≤ ‖h‖₁`; the map `h ↦ -(h ∘ Q) q` is linear
  (pointwise), so it is continuous and linear from `L¹(ℝ)` into `L¹(0, 1)`.

The paper assumes in addition that `Q` is integrable; the statements here do not need it, and
they allow any integrable Borel `h` rather than càdlàg ones.
-/

namespace QuantileProcess.QuantileL1

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

variable {F q h : ℝ → ℝ}

theorem _root_.QuantileProcess.Core.IsCDF.measurableSet_supportSet (hF : IsCDF F) :
    MeasurableSet (supportSet F) :=
  (measurableSet_lt measurable_const hF.measurable).inter
    (measurableSet_lt hF.measurable measurable_const)

/-- Display (7) in `ℝ≥0∞`: `∫_0^1 |h(Q(u))| q(u) du = ∫_{0 < F < 1} |h(x)| dx`. -/
theorem lintegral_comp_quantileFn_mul_density (hF : IsCDF F) (hQ : LocallyAbsCont (quantileFn F))
    (hq : IsQuantileDensity (quantileFn F) q) (hh : Measurable h) :
    ∫⁻ u in Ioo 0 1, ENNReal.ofReal (q u) * ‖h (quantileFn F u)‖ₑ =
      ∫⁻ x in supportSet F, ‖h x‖ₑ := by
  have hg : Measurable fun u => ‖h (quantileFn F u)‖ₑ := (hh.comp hF.measurable_quantileFn).enorm
  rw [← hq.lintegral_lsMeasure_of_aemeasurable hF hg, hF.lintegral_lsMeasure hg]
  refine setLIntegral_congr_fun hF.measurableSet_supportSet fun x hx => ?_
  rw [hF.quantileFn_apply_of_continuousOn hQ.continuousOn ⟨hx.1, hx.2⟩]

theorem enorm_comp_quantileFn_mul_density_ae (hF : IsCDF F)
    (hq : IsQuantileDensity (quantileFn F) q) :
    ∀ᵐ u ∂(volume.restrict (Ioo 0 1)),
      ‖h (quantileFn F u) * q u‖ₑ = ENNReal.ofReal (q u) * ‖h (quantileFn F u)‖ₑ := by
  refine (ae_restrict_iff' measurableSet_Ioo).mpr ((hq.ae_nonneg hF).mono fun u hu hmem => ?_)
  rw [enorm_mul, Real.enorm_of_nonneg (hu hmem), mul_comm]

/-- **Lemma 2.1.** `(h ∘ Q) q ∈ L¹(0, 1)` for every integrable Borel `h`, display (7) holds, and
`‖(h ∘ Q) q‖₁ ≤ ‖h‖₁`. -/
theorem integrableOn_comp_quantileFn_mul_density (hF : IsCDF F)
    (hQ : LocallyAbsCont (quantileFn F)) (hq : IsQuantileDensity (quantileFn F) q)
    (hh : Measurable h) (hi : Integrable h) :
    IntegrableOn (fun u => h (quantileFn F u) * q u) (Ioo 0 1) ∧
      ∫ u in Ioo 0 1, |h (quantileFn F u) * q u| = ∫ x in supportIoo F, |h x| ∧
      ∫ u in Ioo 0 1, |h (quantileFn F u) * q u| ≤ ∫ x, |h x| := by
  have hm : AEStronglyMeasurable (fun u => h (quantileFn F u) * q u) (volume.restrict (Ioo 0 1)) :=
    (hh.comp hF.measurable_quantileFn).aestronglyMeasurable.mul hq.aestronglyMeasurable
  have hl : ∫⁻ u in Ioo 0 1, ‖h (quantileFn F u) * q u‖ₑ = ∫⁻ x in supportSet F, ‖h x‖ₑ := by
    rw [lintegral_congr_ae (enorm_comp_quantileFn_mul_density_ae hF hq),
      lintegral_comp_quantileFn_mul_density hF hQ hq hh]
  have hint : IntegrableOn (fun u => h (quantileFn F u) * q u) (Ioo 0 1) := by
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, hl]
    exact lt_of_le_of_lt (setLIntegral_le_lintegral _ _) hi.2
  have heq : ∫ u in Ioo 0 1, |h (quantileFn F u) * q u| = ∫ x in supportIoo F, |h x| := by
    simp only [← Real.norm_eq_abs]
    rw [integral_norm_eq_lintegral_enorm hm,
      integral_norm_eq_lintegral_enorm hi.aestronglyMeasurable.restrict, hl,
      setLIntegral_congr hF.supportSet_ae_eq]
  refine ⟨hint, heq, ?_⟩
  rw [heq]
  exact setIntegral_le_integral hi.abs (ae_of_all _ fun x => abs_nonneg _)

end QuantileProcess.QuantileL1
