/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.LorenzGini
import QuantileProcess.IntegratedQuantile.EfficiencyGiniLorenz
import QuantileProcess.IntegratedQuantile.EfficiencyCompareW
import QuantileProcess.IntegratedQuantile.TailsLStatistics

/-!
# The Gini influence function for `X ≥ 0`

`giniInfl μ x = ((1 - g)(x - m) - 2 (K(x) - E K(X)))/m` (`LorenzGini`). For `X ≥ 0` with a finite
nonzero mean `m`, `E K(X) = m (1 - g)`, so `γ(x) = ((1 - g)(x + m) - 2 K(x))/m`, the form in
`cor:gini`.

* `integral_comp_quantileFn`: under Lebesgue measure on `(0, 1)`, `Q` has the law `μ`.
* `integral_min_quantileFn`: `∫_0^1 min(Q(w), Q(v)) dw = GL(v) + (1 - v) Q(v)` for `v ∈ (0, 1)`.
* `integral_intSurvivalFn_eq_two_areaS`: `E K(X) = 2 ∫_0^1 GL` for `X ≥ 0`.
* `integral_intSurvivalFn_eq_mean_mul`: `E K(X) = m (1 - g)`.
* `giniInfl_eq_of_nonneg`: `γ(x) = ((1 - g)(x + m) - 2 K(x))/m`.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Under Lebesgue measure on `(0, 1)`, `Q` has the law `μ`: integrals. -/
theorem integral_comp_quantileFn {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ v in Ioo 0 1, g (quantileFn (cdf μ) v) = ∫ y, g y ∂μ := by
  have hG := isCDF_cdf μ
  calc ∫ v in Ioo 0 1, g (quantileFn (cdf μ) v)
      = ∫ v, g (quantileMk (cdf μ) v) ∂unifP :=
        integral_congr_ae (hG.quantileFn_ae_eq_quantileMk.mono fun v hv => by simp only [hv])
    _ = ∫ y, g y ∂(unifP.map (quantileMk (cdf μ))) :=
        (integral_map (measurable_quantileMk _).aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ y, g y ∂μ := by rw [map_quantileMk_cdf]

/-- `Q` is integrable on `(0, 1)` when `μ` has a finite mean. -/
theorem integrableOn_quantileFn_of_integrable (hP1 : Integrable id μ) :
    IntegrableOn (quantileFn (cdf μ)) (Ioo 0 1) := by
  have hG := isCDF_cdf μ
  have h1 : Integrable id (unifP.map (quantileMk (cdf μ))) := by
    rw [map_quantileMk_cdf]
    exact hP1
  have h2 := (integrable_map_measure aestronglyMeasurable_id
    (measurable_quantileMk _).aemeasurable).mp h1
  exact h2.congr (hG.quantileFn_ae_eq_quantileMk.mono fun v hv => hv.symm)

/-- `∫_0^1 min(Q(w), Q(v)) dw = GL(v) + (1 - v) Q(v)` for `v ∈ (0, 1)`. -/
theorem integral_min_quantileFn (hP1 : Integrable id μ) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    ∫ w in Ioo 0 1, min (quantileFn (cdf μ) w) (quantileFn (cdf μ) v) =
      intQuantileFn (cdf μ) v + (1 - v) * quantileFn (cdf μ) v := by
  set Q := quantileFn (cdf μ)
  have hG := isCDF_cdf μ
  have hQi := integrableOn_quantileFn_of_integrable hP1
  have hsplit : Ioo (0 : ℝ) 1 = Ioc 0 v ∪ Ioo v 1 := (Ioc_union_Ioo_eq_Ioo hv.1.le hv.2).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) v) (Ioo v 1) :=
    Set.disjoint_left.mpr fun w hw1 hw2 => absurd hw1.2 (not_le.mpr hw2.1)
  have hleft : EqOn (fun w => min (Q w) (Q v)) Q (Ioc 0 v) := fun w hw =>
    min_eq_left (hG.monotoneOn_quantile ⟨hw.1, hw.2.trans_lt hv.2⟩ hv hw.2)
  have hright : EqOn (fun w => min (Q w) (Q v)) (fun _ => Q v) (Ioo v 1) := fun w hw =>
    min_eq_right (hG.monotoneOn_quantile hv ⟨hv.1.trans hw.1, hw.2⟩ hw.1.le)
  have hQl : IntegrableOn Q (Ioc 0 v) := hQi.mono_set fun w hw => ⟨hw.1, hw.2.trans_lt hv.2⟩
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioo
    ((integrableOn_congr_fun hleft measurableSet_Ioc).mpr hQl)
    ((integrableOn_congr_fun hright measurableSet_Ioo).mpr (integrableOn_const
      (by simp) (by simp))),
    setIntegral_congr_fun measurableSet_Ioc hleft, setIntegral_congr_fun measurableSet_Ioo hright,
    setIntegral_const, Real.volume_real_Ioo_of_le hv.2.le, smul_eq_mul, intQuantileFn,
    intervalIntegral.integral_of_le hv.1.le]

/-- For `X ≥ 0` with a finite mean, `E min(X, q) = K(q)`. -/
theorem integral_min_eq_intSurvivalFn_of_nonneg (hpos : ∀ᵐ x ∂μ, 0 ≤ x)
    (hP1 : Integrable id μ) (q : ℝ) : ∫ y, min y q ∂μ = intSurvivalFn (cdf μ) q := by
  have hneg : Integrable (fun y : ℝ => max (-y) 0) μ := (condW_of_integrable hP1).1
  have h0 : ∫ y, max (-y) 0 ∂μ = 0 :=
    integral_eq_zero_of_ae (hpos.mono fun y hy => max_eq_right (neg_nonpos.mpr hy))
  rw [integral_min_eq_intSurvivalFn hneg q, h0, neg_zero, zero_add]

/-- **`E K(X) = 2 ∫_0^1 GL`** for `X ≥ 0` with a finite mean. -/
theorem integral_intSurvivalFn_eq_two_areaS (hpos : ∀ᵐ x ∂μ, 0 ≤ x) (hP1 : Integrable id μ) :
    ∫ y, intSurvivalFn (cdf μ) y ∂μ = 2 * areaS μ := by
  have hG := isCDF_cdf μ
  have hW : CondW μ := condW_of_integrable hP1
  set Q := quantileFn (cdf μ)
  have hK : Measurable (intSurvivalFn (cdf μ)) :=
    (continuous_intSurvivalFn hG.mono).measurable
  rw [← integral_comp_quantileFn hK]
  have hpt : EqOn (fun v => intSurvivalFn (cdf μ) (Q v))
      (fun v => intQuantileFn (cdf μ) v + (1 - v) * Q v) (Ioo 0 1) := fun v hv => by
    simp only
    rw [← integral_min_eq_intSurvivalFn_of_nonneg hpos hP1,
      ← integral_comp_quantileFn (g := fun y => min y (Q v)) (measurable_id.min measurable_const),
      integral_min_quantileFn hP1 hv]
  rw [setIntegral_congr_fun measurableSet_Ioo hpt, integral_add
    ((integrableOn_intQuantileFn_cdf_iff hW.1).mpr hW.2) (integrableOn_one_sub_mul_quantileFn hW),
    ← areaS_eq_W hW, areaS]
  ring

/-- **`E K(X) = m (1 - g)`** for `X ≥ 0` with a finite nonzero mean `m`. -/
theorem integral_intSurvivalFn_eq_mean_mul (hpos : ∀ᵐ x ∂μ, 0 ≤ x) (hP1 : Integrable id μ)
    (hμ : ∫ x, x ∂μ ≠ 0) :
    ∫ y, intSurvivalFn (cdf μ) y ∂μ = (∫ x, x ∂μ) * (1 - gini μ) := by
  rw [← giniCoef_eq_gini hP1, giniCoef, integral_intSurvivalFn_eq_two_areaS hpos hP1]
  field_simp
  ring

/-- **The Gini influence function in the form of `cor:gini`**: for `X ≥ 0` with a finite nonzero
mean `m`, `γ(x) = ((1 - g)(x + m) - 2 K(x))/m`. -/
theorem giniInfl_eq_of_nonneg (hpos : ∀ᵐ x ∂μ, 0 ≤ x) (hP1 : Integrable id μ)
    (hμ : ∫ x, x ∂μ ≠ 0) (x : ℝ) :
    giniInfl μ x = ((1 - gini μ) * (x + ∫ y, y ∂μ) - 2 * intSurvivalFn (cdf μ) x) /
      ∫ y, y ∂μ := by
  rw [giniInfl, integral_intSurvivalFn_eq_mean_mul hpos hP1 hμ]
  ring

end QuantileProcess.IntegratedQuantile
