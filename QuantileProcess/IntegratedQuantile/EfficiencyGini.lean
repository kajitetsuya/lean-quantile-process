/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.EfficiencyFunctionals
import QuantileProcess.IntegratedQuantile.EfficiencyLevel
import QuantileProcess.IntegratedQuantile.EfficiencyIrregular
import QuantileProcess.IntegratedQuantile.TailsLinearBound

/-!
# Efficiency for the Gini coefficient and the upper expected shortfall

(a) For `X₁ ≥ 0` with `0 < μ = E X₁ < ∞`, `Gini(R) = 1 - 2 S(R)/μ(R)` has the derivative along
bounded tilts with gradient `φ_G(x) = -(2/μ)(K(x) - E K(X₁)) + (2S(P)/μ²)(x - μ)`
(`gini_deriv`). If `E X₁² < ∞`, the estimator `1 - 2 S_n / X̄_n` (`0` when `X̄_n = 0`) is
efficient, with no continuity assumption on `Q` (`gini_regular_efficient`); if `E X₁² = ∞`, no estimator
of the Gini coefficient is regular (`gini_not_regular`).

(b) For `α ∈ (0, 1)`, `E|X₁| < ∞`, `E[X₋²] < ∞` and `Q` continuous at `α`,
`ES⁺_α(R) = (μ(R) - GL_R(α))/(1 - α)` has gradient `φ⁺(x) = ((x - q)₊ - E(X₁ - q)₊)/(1 - α)`,
`q = Q(α)` (`esUpper_deriv`). If `E[X₊²] < ∞`, `(X̄_n - GL_n(α))/(1 - α)` is efficient
(`esUpper_regular_efficient`); if `E[X₊²] = ∞`, no estimator is regular (`esUpper_not_regular`).

Proofs: the derivatives from the efficiency of the generalized Lorenz curve in `L¹(0, 1)` (the
area, with the remainder `O(t²)`), the efficiency at a level and the exact derivative of the mean;
efficiency from asymptotic linearity (the endpoint expansion with `E‖R_n‖_{L¹} → 0`, and the level
expansion) and the asymptotically linear efficiency criterion `asympLin_regular_efficient` with
`B = ℝ`;
non-regularity from `not_isRegular_of_not_memLp` (through the convolution theorem
`ConvolutionTilt1`), since the gradients are not in `L²(P)`.

`gini_deriv` and `gini_regular_efficient` hold without `X₁ ≥ 0` (only `E|X₁| < ∞`, `μ > 0`, and
`E X₁² < ∞` for efficiency, are used); `gini_not_regular` uses it for `S(P) > 0`. The expansion of
`S_n` under
`E|X₁| < ∞` alone is proved directly (`gini_area_expansion`).
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core QuantileProcess.External

/-- The Gini coefficient `1 - 2 S(R)/μ(R)`. -/
noncomputable def giniCoef (R : Measure ℝ) : ℝ := 1 - 2 * areaS R / ∫ x, x ∂R

/-- The estimator `1 - 2 S_n / X̄_n` when `X̄_n > 0`, and `0` otherwise. -/
noncomputable def giniEst (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  if 0 < (n : ℝ)⁻¹ * ∑ i, x i then 1 - 2 * areaEst n x / ((n : ℝ)⁻¹ * ∑ i, x i) else 0

/-- The gradient `φ_G`. -/
noncomputable def giniGrad (P : Measure ℝ) (x : ℝ) : ℝ :=
  -(2 / ∫ y, y ∂P) * (intSurvivalFn (cdf P) x - ∫ y, intSurvivalFn (cdf P) y ∂P) +
    2 * areaS P / (∫ y, y ∂P) ^ 2 * (x - ∫ y, y ∂P)

/-- The upper expected shortfall `ES⁺_α(R) = (μ(R) - GL_R(α))/(1 - α)`. -/
noncomputable def esUpper (α : ℝ) (R : Measure ℝ) : ℝ :=
  ((∫ x, x ∂R) - intQuantileFn (cdf R) α) / (1 - α)

/-- The estimator `(X̄_n - GL_n(α))/(1 - α)`. -/
noncomputable def esUpperEst (α : ℝ) (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  ((n : ℝ)⁻¹ * ∑ i, x i - intQuantileFn (empCdf (finSeq x) n) α) / (1 - α)

variable {P : Measure ℝ} [IsProbabilityMeasure P]

/-! ### The area along bounded tilts -/

section Area

theorem gini_measurable_intSurvivalFn : Measurable (intSurvivalFn (cdf P)) :=
  (isCDF_cdf (P)).continuous_intSurvivalFn.measurable

theorem gini_integrable_intSurvivalFn (hP1 : Integrable id P) :
    Integrable (fun x => intSurvivalFn (cdf P) x) P :=
  hP1.norm.mono' gini_measurable_intSurvivalFn.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact (isCDF_cdf (P)).abs_intSurvivalFn_le_abs x)

theorem gini_areaS_eq {R : Measure ℝ} (hR : MemLp (intQuantileFn (cdf R)) 1 unifP) :
    areaS R = effInt_setIntL1 univ (genLorenzL1 (cdf R)) := by
  rw [effInt_setIntL1_apply, Measure.restrict_univ, areaS]
  exact integral_congr_ae (effInt_coeFn_genLorenzL1 hR).symm

theorem gini_setInt_psiL1 (hP1 : Integrable id P) (hW : CondW P) (x : ℝ) :
    effInt_setIntL1 univ (psiL1 P x) =
      intSurvivalFn (cdf P) x - ∫ y, intSurvivalFn (cdf P) y ∂P := by
  rw [effInt_setIntL1_apply, Measure.restrict_univ, ← integral_psiL_eq_of_integrable hP1 x]
  exact integral_congr_ae (coeFn_psiL1 hW x)

theorem gini_abs_setIntL1_le (f : Lp ℝ 1 unifP) : |effInt_setIntL1 univ f| ≤ ‖f‖ := by
  rw [effInt_setIntL1_apply, Measure.restrict_univ, L1.norm_eq_integral_norm, ← Real.norm_eq_abs]
  exact norm_integral_le_integral_norm _

/-- `|S(P_{t,g}) - S(P) - t P[g (K - E K)]| ≤ (t²/2) ∫ H_g²` for `t ≥ 0`. -/
theorem gini_area_tilt_bound (hP1 : Integrable id P) {g : ℝ → ℝ} (hg : BddScore P g) {S : ℝ}
    (hS : ∀ x, |g x| ≤ S) {t : ℝ} (ht0 : 0 ≤ t) (htS : t * S ≤ 1)
    [IsProbabilityMeasure (tilt P g t)] (hR1 : Integrable id (tilt P g t)) :
    |areaS (tilt P g t) - areaS P - t * ∫ x, g x * (intSurvivalFn (cdf P) x -
        ∫ y, intSurvivalFn (cdf P) y ∂P) ∂P| ≤
      t ^ 2 / 2 * (∫⁻ x, ENNReal.ofReal (effInt_tiltH P g x ^ 2)).toReal := by
  have hW : CondW P := condW_of_integrable hP1
  have hK := wIntegral_norm_genLorenzL1_tilt_sub hW hg hS ht0 htS
  have hWR : CondW (tilt P g t) := condW_of_integrable hR1
  have hFm : MemLp (intQuantileFn (cdf P)) 1 unifP := memLp_one_iff_integrable.mpr
    ((integrableOn_intQuantileFn_cdf_iff hW.1).mpr hW.2)
  have hGm : MemLp (intQuantileFn (cdf (tilt P g t))) 1 unifP :=
    memLp_one_iff_integrable.mpr
      ((integrableOn_intQuantileFn_cdf_iff hWR.1).mpr hWR.2)
  obtain ⟨C, hC⟩ := hg.2.1
  have hint := (effInt_integral_smul_psiL1_ae_eq hW hg.1 hC).1
  have hLI : effInt_setIntL1 univ (∫ x, g x • psiL1 P x ∂P) =
      ∫ x, g x * (intSurvivalFn (cdf P) x - ∫ y, intSurvivalFn (cdf P) y ∂P) ∂P := by
    rw [← (effInt_setIntL1 univ).integral_comp_comm hint]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [map_smul, smul_eq_mul, gini_setInt_psiL1 hP1 hW x]
  rw [← hLI, gini_areaS_eq hGm, gini_areaS_eq hFm, ← smul_eq_mul, ← map_smul, ← map_sub,
    ← map_sub, ← hK]
  exact gini_abs_setIntL1_le _

omit [IsProbabilityMeasure P] in
theorem gini_tilt_neg (h : ℝ → ℝ) (t : ℝ) : tilt P h t = tilt P (-h) (-t) := by
  simp only [tilt, Pi.neg_apply, neg_mul_neg]

/-- The derivative of the area along a bounded tilt. -/
theorem gini_area_deriv (hP1 : Integrable id P) {h : ℝ → ℝ} (hh : BddScore P h) :
    Tendsto (fun t => (areaS (tilt P h t) - areaS P) / t) (𝓝[≠] 0)
      (𝓝 (∫ x, h x * (intSurvivalFn (cdf P) x - ∫ y, intSurvivalFn (cdf P) y ∂P) ∂P)) := by
  have hhs : ∀ x, |h x| ≤ supNorm h := abs_le_supNorm hh
  have hnh : BddScore P (-h) := by simpa using hh.smul (-1)
  have hns : ∀ x, |(-h) x| ≤ supNorm h := fun x => by simpa using hhs x
  have hcn : ∫ x, (-h) x * (intSurvivalFn (cdf P) x - ∫ y, intSurvivalFn (cdf P) y ∂P) ∂P =
      -∫ x, h x * (intSurvivalFn (cdf P) x - ∫ y, intSurvivalFn (cdf P) y ∂P) ∂P := by
    simp only [Pi.neg_apply, neg_mul, integral_neg]
  set c := ∫ x, h x * (intSurvivalFn (cdf P) x - ∫ y, intSurvivalFn (cdf P) y ∂P) ∂P with hc
  set M₁ := (∫⁻ x, ENNReal.ofReal (effInt_tiltH P h x ^ 2)).toReal with hM₁
  set M₂ := (∫⁻ x, ENNReal.ofReal (effInt_tiltH P (-h) x ^ 2)).toReal with hM₂
  have hM₁0 : 0 ≤ M₁ := ENNReal.toReal_nonneg
  have hM₂0 : 0 ≤ M₂ := ENNReal.toReal_nonneg
  have hbound : ∀ t : ℝ, t ≠ 0 → |t| * supNorm h < 1 →
      |(areaS (tilt P h t) - areaS P) / t - c| ≤ |t| * (M₁ + M₂) := by
    intro t ht0 hts
    have hpm := isProbabilityMeasure_tilt hh hts
    have hR1 : Integrable id (tilt P h t) := Core.integrable_tilt hh hts hP1
    have key : |areaS (tilt P h t) - areaS P - t * c| ≤ t ^ 2 * (M₁ + M₂) := by
      rcases lt_or_gt_of_ne ht0 with hneg | hpos
      · rw [abs_of_neg hneg] at hts
        rw [gini_tilt_neg h t] at hpm hR1 ⊢
        have hb := gini_area_tilt_bound hP1 hnh hns (neg_nonneg.mpr hneg.le)
          (by linarith) hR1
        rw [hcn, neg_mul_neg] at hb
        refine hb.trans ?_
        rw [neg_sq]
        nlinarith [sq_nonneg t]
      · rw [abs_of_pos hpos] at hts
        have hb := gini_area_tilt_bound hP1 hh hhs hpos.le hts.le hR1
        refine hb.trans ?_
        nlinarith [sq_nonneg t]
    have e : (areaS (tilt P h t) - areaS P) / t - c =
        (areaS (tilt P h t) - areaS P - t * c) / t := by
      field_simp
    rw [e, abs_div, div_le_iff₀ (abs_pos.mpr ht0)]
    calc |areaS (tilt P h t) - areaS P - t * c| ≤ t ^ 2 * (M₁ + M₂) := key
      _ = |t| * (M₁ + M₂) * |t| := by rw [← sq_abs]; ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun t : ℝ => |t| * (M₁ + M₂)) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => |t| * (M₁ + M₂)) (𝓝 0) (𝓝 (|0| * (M₁ + M₂))) :=
      (continuous_abs.tendsto 0).mul_const _
    rw [abs_zero, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |t| * supNorm h < 1 := by
    have : Tendsto (fun t : ℝ => |t| * supNorm h) (𝓝 0) (𝓝 (|0| * supNorm h)) :=
      (continuous_abs.tendsto 0).mul_const _
    rw [abs_zero, zero_mul] at this
    exact (this.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds one_pos)
  filter_upwards [hev, self_mem_nhdsWithin] with t hts ht0
  rw [Real.norm_eq_abs]
  exact hbound t ht0 hts

omit [IsProbabilityMeasure P] in
/-- The mean along a bounded tilt is exact: `μ(P_{t,h}) = μ + t P[h x]`. -/
theorem gini_integral_tilt_id (hP1 : Integrable id P) {h : ℝ → ℝ} (hh : BddScore P h) {t : ℝ}
    (ht : |t| * supNorm h < 1) :
    ∫ x, x ∂tilt P h t = ∫ x, x ∂P + t * ∫ x, h x * x ∂P := by
  rw [level_integral_tilt hh ht]
  have hhx : Integrable (fun x => h x * x) P :=
    hP1.bdd_mul hh.1.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact abs_le_supNorm hh x)
  have e : (fun y => (1 + t * h y) * y) = fun y => y + t * (h y * y) := by
    funext y
    ring
  rw [e, integral_add (f := fun y : ℝ => y) hP1 (hhx.const_mul t), integral_const_mul]

end Area


/-! ### Positivity of the area -/

section AreaPos

/-- For `X₁ ≥ 0` with `0 < E X₁ < ∞`, `S(P) > 0`. -/
theorem gini_areaS_pos (hpos : ∀ᵐ x ∂P, 0 ≤ x) (hP1 : Integrable id P) (hμ : 0 < ∫ x, x ∂P) :
    0 < areaS P := by
  have hF := isCDF_cdf (P)
  have hW : CondW P := condW_of_integrable hP1
  have hGC := qGalois_cdf (μ := P)
  have hF0 : ∀ x < 0, cdf P x = 0 := by
    intro x hx
    have h0 : P (Iic x) = 0 :=
      measure_mono_null (fun ω (hω : ω ≤ x) => (show ¬ 0 ≤ ω by
        intro h; linarith)) (ae_iff.mp hpos)
    rw [cdf_eq_real, measureReal_def, h0, ENNReal.toReal_zero]
  have hQ0 : ∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ quantileFn (cdf P) v := by
    intro v hv
    by_contra hlt
    push Not at hlt
    have := (hGC v hv (quantileFn (cdf P) v)).mp le_rfl
    rw [hF0 _ hlt] at this
    linarith [hv.1]
  have hF01 : cdf P 0 < 1 := by
    by_contra hge
    have h1 : cdf P 0 = 1 := le_antisymm (hF.le_one 0) (not_lt.mp hge)
    have hP0 : P {ω | ω ≤ 0} = 1 := by
      rw [cdf_eq_real, measureReal_def] at h1
      exact (ENNReal.toReal_eq_one_iff _).mp h1
    have hle : ∀ᵐ ω ∂P, ω ≤ 0 := by
      rw [ae_iff]
      have hc := (prob_compl_eq_zero_iff (μ := P)
        (measurableSet_le measurable_id measurable_const)).mpr hP0
      exact hc
    have hz : (fun x : ℝ => x) =ᵐ[P] 0 := by
      filter_upwards [hpos, hle] with x h1 h2
      exact le_antisymm h2 h1
    rw [integral_eq_zero_of_ae hz] at hμ
    exact lt_irrefl _ hμ
  set u₀ := (cdf P 0 + 1) / 2 with hu₀def
  have hFn := hF.nonneg 0
  have hu₀ : u₀ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hFu₀ : cdf P 0 < u₀ := by linarith
  have hQu₀ : 0 < quantileFn (cdf P) u₀ := by
    by_contra hle
    push Not at hle
    have := (hGC u₀ hu₀ 0).mp hle
    linarith
  have hII : ∀ u, 0 ≤ u → u < 1 → IntervalIntegrable (quantileFn (cdf P)) volume 0 u :=
    fun u hu0 hu1 => (intervalIntegrable_iff_integrableOn_Ioc_of_le hu0).mpr
      (integrableOn_quantile_cdf hW.1 hu1)
  have hGL0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ intQuantileFn (cdf P) u := by
    intro u hu
    rw [intQuantileFn, intervalIntegral.integral_of_le hu.1.le]
    exact setIntegral_nonneg measurableSet_Ioc fun v hv => hQ0 v ⟨hv.1, hv.2.trans_lt hu.2⟩
  have hGL : ∀ u ∈ Ioo u₀ 1, (u - u₀) * quantileFn (cdf P) u₀ ≤
      intQuantileFn (cdf P) u := by
    intro u hu
    have hu0 : 0 ≤ u := hu₀.1.le.trans hu.1.le
    have hI := hII u hu0 hu.2
    have hI1 : IntervalIntegrable (quantileFn (cdf P)) volume 0 u₀ :=
      hII u₀ hu₀.1.le hu₀.2
    have hI2 : IntervalIntegrable (quantileFn (cdf P)) volume u₀ u :=
      hI.mono_set (by
        rw [uIcc_of_le hu.1.le, uIcc_of_le hu0]
        exact Icc_subset_Icc hu₀.1.le le_rfl)
    rw [intQuantileFn, ← intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
    have hA : 0 ≤ ∫ v in (0 : ℝ)..u₀, quantileFn (cdf P) v := by
      rw [intervalIntegral.integral_of_le hu₀.1.le]
      exact setIntegral_nonneg measurableSet_Ioc fun v hv => hQ0 v ⟨hv.1, hv.2.trans_lt hu₀.2⟩
    have hB : (u - u₀) * quantileFn (cdf P) u₀ ≤
        ∫ v in u₀..u, quantileFn (cdf P) v := by
      have hm := intervalIntegral.integral_mono_on hu.1.le intervalIntegrable_const hI2
        (fun v hv => hF.monotoneOn_quantile hu₀ ⟨hu₀.1.trans_le hv.1, hv.2.trans_lt hu.2⟩ hv.1)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      exact hm
    linarith
  have hFint : IntegrableOn (intQuantileFn (cdf P)) (Ioo 0 1) :=
    (integrableOn_intQuantileFn_cdf_iff hW.1).mpr hW.2
  have hpoly : IntegrableOn (fun u : ℝ => (u - u₀) * quantileFn (cdf P) u₀) (Ioo u₀ 1) :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  have hcomp : ∫ u in Ioo u₀ 1, (u - u₀) * quantileFn (cdf P) u₀ =
      (1 - u₀) ^ 2 / 2 * quantileFn (cdf P) u₀ := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu₀.2.le,
      intervalIntegral.integral_mul_const]
    have := intervalIntegral.integral_comp_sub_right (fun x : ℝ => x) (a := u₀) (b := 1) u₀
    rw [this, integral_id]
    ring
  calc (0 : ℝ) < (1 - u₀) ^ 2 / 2 * quantileFn (cdf P) u₀ := by
        have : 0 < 1 - u₀ := by linarith [hu₀.2]
        positivity
    _ = ∫ u in Ioo u₀ 1, (u - u₀) * quantileFn (cdf P) u₀ := hcomp.symm
    _ ≤ ∫ u in Ioo u₀ 1, intQuantileFn (cdf P) u :=
        setIntegral_mono_on hpoly (hFint.mono_set (Ioo_subset_Ioo_left hu₀.1.le))
          measurableSet_Ioo hGL
    _ ≤ ∫ u in Ioo 0 1, intQuantileFn (cdf P) u :=
        setIntegral_mono_set hFint
          ((ae_restrict_mem measurableSet_Ioo).mono fun u hu => hGL0 u hu)
          (Ioo_subset_Ioo_left hu₀.1.le).eventuallyLE
    _ = areaS P := rfl

end AreaPos

/-! ### The upper expected shortfall -/

section Shortfall

omit [IsProbabilityMeasure P] in
theorem max_sub_zero_eq_sub_min (x q : ℝ) : max (x - q) 0 = x - min x q := by
  rcases le_total x q with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [min_eq_right h, max_eq_left (by linarith)]

omit [IsProbabilityMeasure P] in
theorem max_sub_zero_eq_add_max_sub_zero (x q : ℝ) : max (x - q) 0 = x + max (q - x) 0 - q := by
  rcases le_total x q with h | h
  · rw [max_eq_right (by linarith : x - q ≤ 0), max_eq_left (by linarith : 0 ≤ q - x)]
    ring
  · rw [max_eq_left (by linarith : 0 ≤ x - q), max_eq_right (by linarith : q - x ≤ 0)]
    ring

theorem esUpper_integrable_max (hP1 : Integrable id P) (q : ℝ) :
    Integrable (fun y : ℝ => max (y - q) 0) P :=
  (hP1.sub (integrable_const q)).pos_part

omit [IsProbabilityMeasure P] in
theorem esUpper_sqrt_mean_sub {n : ℕ} (x : Fin n → ℝ) (μ : ℝ) :
    √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i, x i - μ) = (√(n : ℝ))⁻¹ * ∑ i, (x i - μ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hsq : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hs : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hn)
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp
  linear_combination (∑ i, x i - n * μ) * hsq

/-- The derivative of `μ(R) - GL_R(α)` along bounded tilts. -/
theorem esUpper_kappa_deriv (hP1 : Integrable id P) (h2 : LeftSecondMoment P) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hQα : ContinuousAt (quantileFn (cdf P)) α) {h : ℝ → ℝ}
    (hh : BddScore P h) :
    Tendsto (fun t => ((∫ x, x ∂tilt P h t - intQuantileFn (cdf (tilt P h t)) α) -
        (∫ x, x ∂P - intQuantileFn (cdf P) α)) / t) (𝓝[≠] 0)
      (𝓝 (∫ x, (max (x - quantileFn (cdf P) α) 0 -
        ∫ y, max (y - quantileFn (cdf P) α) 0 ∂P) * h x ∂P)) := by
  have hneg : Integrable (fun y : ℝ => max (-y) 0) P := h2.integrable one_le_two
  have hF := isCDF_cdf (P)
  have hs0 : 0 ≤ supNorm h := supNorm_nonneg hh
  have hhx : Integrable (fun x => h x * x) P :=
    hP1.bdd_mul hh.1.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact abs_le_supNorm hh x)
  have hZ : Integrable (fun y : ℝ => max (quantileFn (cdf P) α - y) 0) P :=
    (integral_min_eq (μ := P) hneg _).2.1
  have hHZ : Integrable (fun y => h y * max (quantileFn (cdf P) α - y) 0) P :=
    hZ.bdd_mul hh.1.aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact abs_le_supNorm hh y)
  obtain ⟨q, hq⟩ : ∃ q, q = quantileFn (cdf P) α := ⟨_, rfl⟩
  rw [← hq] at hZ hHZ ⊢
  set b := ∫ x, h x * x ∂P with hb
  set L := ∫ y, h y * max (q - y) 0 ∂P with hL
  have hval : ∫ x, (max (x - q) 0 - ∫ y, max (y - q) 0 ∂P) * h x ∂P = b + L := by
    have e : (fun x => (max (x - q) 0 - ∫ y, max (y - q) 0 ∂P) * h x) = fun x =>
        h x * x + h x * max (q - x) 0 - (q + ∫ y, max (y - q) 0 ∂P) * h x := by
      funext x
      rw [max_sub_zero_eq_add_max_sub_zero x q]
      ring
    have i12 : Integrable (fun x => h x * x + h x * max (q - x) 0) P := hhx.add hHZ
    rw [e, integral_sub i12 ((integrable_score hh).const_mul _), integral_add hhx hHZ,
      integral_const_mul, hh.2.2, mul_zero, sub_zero]
  rw [hval]
  have hbound : ∀ t : ℝ, t ≠ 0 → |t| * supNorm h < 1 →
      0 < α - |t| * supNorm h → α + 2 * (|t| * supNorm h) < 1 →
      |((∫ x, x ∂tilt P h t - intQuantileFn (cdf (tilt P h t)) α) -
        (∫ x, x ∂P - intQuantileFn (cdf P) α)) / t - (b + L)| ≤
        supNorm h * levelGap (cdf P) α (|t| * supNorm h) := by
    intro t ht0 hts h1 h2'
    have hpm := isProbabilityMeasure_tilt hh hts
    have hG := isCDF_cdf (tilt P h t)
    obtain ⟨ρ, hρ0, hρ, heq⟩ := decomp_level hF hG
      (integrableOn_cdf_Iic hneg 0)
      (integrableOn_cdf_Iic (Core.integrable_tilt hh hts hneg) 0) hα
    have hρb := hρ (|t| * supNorm h) (mul_nonneg (abs_nonneg t) hs0)
      (fun x => level_abs_cdf_tilt_sub_le hh hts x) h1 h2'
    rw [level_tilt_linear hh hts hneg hα, ← hq, ← hL] at heq
    have e : ((∫ x, x ∂tilt P h t - intQuantileFn (cdf (tilt P h t)) α) -
        (∫ x, x ∂P - intQuantileFn (cdf P) α)) / t - (b + L) = -(ρ / t) := by
      rw [gini_integral_tilt_id hP1 hh hts, ← hb]
      have e2 : ∫ x, x ∂P + t * b - intQuantileFn (cdf (tilt P h t)) α -
          (∫ x, x ∂P - intQuantileFn (cdf P) α) =
          t * b - (intQuantileFn (cdf (tilt P h t)) α - intQuantileFn (cdf P) α) := by
        ring
      rw [e2, heq]
      field_simp
      ring
    rw [e, abs_neg, abs_div, abs_of_nonneg hρ0, div_le_iff₀ (abs_pos.mpr ht0)]
    calc ρ ≤ |t| * supNorm h * levelGap (cdf P) α (|t| * supNorm h) := hρb
      _ = supNorm h * levelGap (cdf P) α (|t| * supNorm h) * |t| := by ring
  have hts0 : Tendsto (fun t : ℝ => |t| * supNorm h) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => |t| * supNorm h) (𝓝 0) (𝓝 (|0| * supNorm h)) :=
      (continuous_abs.tendsto 0).mul_const _
    rw [abs_zero, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun t : ℝ => supNorm h * levelGap (cdf P) α (|t| * supNorm h))
      (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((tendsto_levelGap hQα).comp hts0).const_mul (supNorm h)
  obtain ⟨η, hη0, hη⟩ := exists_levelGap_small hF hα hQα one_pos
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [hts0.eventually (gt_mem_nhds one_pos), hts0.eventually (ge_mem_nhds hη0),
    self_mem_nhdsWithin] with t hts htη ht0
  obtain ⟨h1, h2', -, -⟩ := hη (|t| * supNorm h) (mul_nonneg (abs_nonneg t) hs0) htη
  rw [Real.norm_eq_abs]
  exact hbound t ht0 hts h1 h2'

end Shortfall

/-! ### The area estimator and the sample mean -/

section Sample

theorem gini_setInt_genLorenzL1 {G : ℝ → ℝ} (hG : MemLp (intQuantileFn G) 1 unifP) :
    ∫ u in Ioo 0 1, intQuantileFn G u = effInt_setIntL1 univ (genLorenzL1 G) := by
  rw [effInt_setIntL1_apply, Measure.restrict_univ]
  exact integral_congr_ae (effInt_coeFn_genLorenzL1 hG).symm

theorem gini_measurable_areaEst (hP1 : Integrable id P) (n : ℕ) : Measurable (areaEst n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.measurable
  have hW : CondW P := condW_of_integrable hP1
  have hFint : IntegrableOn (intQuantileFn (cdf P)) (Ioo 0 1) :=
    (integrableOn_intQuantileFn_cdf_iff hW.1).mpr hW.2
  have e : areaEst n = fun x => effInt_setIntL1 univ (genLorenzL1 (empCdf (finSeq x) n)) := by
    funext x
    exact gini_setInt_genLorenzL1 (memLp_one_iff_integrable.mpr
      (integrableOn_intQuantileFn_empCdf (finSeq x) hn))
  rw [e]
  exact (effInt_setIntL1 univ).continuous.measurable.comp (effInt_measurable_genLorenzL1_empCdf hFint n)

/-- The expansion of the area estimator under `E|X₁| < ∞`:
`√n (S_n - S) - n^{-1/2} ∑ (K(x_i) - E K) → 0` in probability under `Pⁿ`. -/
theorem gini_area_expansion (hP1 : Integrable id P) : ∀ ε > 0,
    Tendsto (fun n : ℕ => sampleLaw P n {x | ε ≤
      |√(n : ℝ) * (areaEst n x - areaS P) - (√(n : ℝ))⁻¹ * ∑ i,
        (intSurvivalFn (cdf P) (x i) - ∫ y, intSurvivalFn (cdf P) y ∂P)|}) atTop (𝓝 0) := by
  intro ε hε
  have hW : CondW P := condW_of_integrable hP1
  have hFint : IntegrableOn (intQuantileFn (cdf P)) (Ioo 0 1) :=
    (integrableOn_intQuantileFn_cdf_iff hW.1).mpr hW.2
  have hR := remainder_tendstoInMeasure_of_C2 (iidSample_canonP P) hW (condC2_of_integrable hP1)
  have hR' := tendstoInMeasure_iff_norm.mp hR ε hε
  simp only [sub_zero, Real.norm_eq_abs] at hR'
  refine hR'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hKm := gini_measurable_intSurvivalFn (P := P)
  have hAm := gini_measurable_areaEst hP1 n
  have hS : MeasurableSet {x : Fin n → ℝ | ε ≤
      |√(n : ℝ) * (areaEst n x - areaS P) - (√(n : ℝ))⁻¹ * ∑ i,
        (intSurvivalFn (cdf P) (x i) - ∫ y, intSurvivalFn (cdf P) y ∂P)|} :=
    measurableSet_le measurable_const (by fun_prop)
  rw [← measure_restrictN_preimage P n hS]
  congr 1
  ext ω
  simp only [mem_ofPred_eq, mem_preimage]
  obtain ⟨-, -, heq⟩ := integral_iqProc hW (fun i => ω i) hn
  have hiqe : ∫ u in Ioo 0 1, iqProc P (fun i => ω i) n u =
      √(n : ℝ) * (areaEst n (restrictN n ω) - areaS P) := by
    simp only [iqProc, empIntQuantile, genLorenz]
    rw [Core.empCdf_congr (a := fun i => ω i) (b := finSeq (restrictN n ω))
      (fun i hi => (finSeq_restrictN n ω hi).symm), integral_const_mul,
      integral_sub (integrableOn_intQuantileFn_empCdf _ hn) hFint]
    rfl
  have hsum : ∑ i ∈ Finset.range n, (intSurvivalFn (cdf P) (ω i) - ∫ y, intSurvivalFn (cdf P) y ∂P) =
      ∑ i, (intSurvivalFn (cdf P) (restrictN n ω i) - ∫ y, intSurvivalFn (cdf P) y ∂P) :=
    (Fin.sum_univ_eq_sum_range (fun i => intSurvivalFn (cdf P) (ω i) -
      ∫ y, intSurvivalFn (cdf P) y ∂P) n).symm
  rw [hsum, hiqe] at heq
  rw [heq, add_sub_cancel_left]

/-- `n^{-1/2} ∑ g(x_i)` is bounded in probability under `Pⁿ`, uniformly in `n` (Chebyshev). -/
theorem gini_tight {g : ℝ → ℝ} (hg2 : MemLp g 2 P) (hg0 : ∫ x, g x ∂P = 0) {δ : ℝ}
    (hδ : 0 < δ) : ∃ M > 0, ∀ n : ℕ,
      sampleLaw P n {x | M ≤ |(√(n : ℝ))⁻¹ * ∑ i, g (x i)|} ≤ ENNReal.ofReal δ := by
  set V := Var[g; P] with hV
  have hV0 : 0 ≤ V := variance_nonneg _ _
  refine ⟨√(V / δ) + 1, by positivity, fun n => ?_⟩
  set M := √(V / δ) + 1 with hM
  have hM0 : 0 < M := by positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : {x : Fin 0 → ℝ | M ≤ |(√((0 : ℕ) : ℝ))⁻¹ * ∑ i, g (x i)|} = ∅ := by
      ext x
      simp only [Nat.cast_zero, Real.sqrt_zero, inv_zero, zero_mul, abs_zero, mem_ofPred_eq,
        mem_empty_iff_false, iff_false, not_le]
      exact hM0
    rw [this, measure_empty]
    exact bot_le
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hgi : ∀ i : Fin n, MemLp (fun x : Fin n → ℝ => g (x i)) 2
      (Measure.pi fun _ : Fin n => P) :=
    fun i => hg2.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => P) i)
  have hY2 : MemLp (fun x : Fin n → ℝ => ∑ i, g (x i)) 2 (Measure.pi fun _ : Fin n => P) :=
    memLp_finsetSum _ fun i _ => hgi i
  have hmean : ∫ x, ∑ i, g (x i) ∂(Measure.pi fun _ : Fin n => P) = 0 := by
    rw [integral_finsetSum _ fun i _ => (hgi i).integrable one_le_two]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_comp_eval (μ := fun _ : Fin n => P) hg2.aestronglyMeasurable, hg0]
  have hvar : Var[fun x : Fin n → ℝ => ∑ i, g (x i); Measure.pi fun _ : Fin n => P] =
      n * V := by
    have h := variance_sum_pi (μ := fun _ : Fin n => P) (X := fun _ => g) (fun _ => hg2)
    have e : (∑ i : Fin n, fun ω : Fin n → ℝ => g (ω i)) = fun x => ∑ i, g (x i) := by
      funext x
      simp only [Finset.sum_apply]
    rw [e] at h
    rw [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcheb := meas_ge_le_variance_div_sq hY2 (c := M * √(n : ℝ)) (by positivity)
  rw [hmean, hvar] at hcheb
  have hset : {x : Fin n → ℝ | M ≤ |(√(n : ℝ))⁻¹ * ∑ i, g (x i)|} =
      {x | M * √(n : ℝ) ≤ |∑ i, g (x i) - 0|} := by
    ext x
    simp only [mem_ofPred_eq, sub_zero, abs_mul, abs_inv, abs_of_pos hsn]
    rw [← div_eq_inv_mul, le_div_iff₀ hsn]
  have hs : √(V / δ) ^ 2 = V / δ := Real.sq_sqrt (div_nonneg hV0 hδ.le)
  have hM2 : V ≤ δ * M ^ 2 := by
    have h1 : V / δ ≤ M ^ 2 := by
      rw [hM]
      nlinarith [Real.sqrt_nonneg (V / δ)]
    rw [div_le_iff₀ hδ] at h1
    linarith
  calc sampleLaw P n {x | M ≤ |(√(n : ℝ))⁻¹ * ∑ i, g (x i)|}
      = (Measure.pi fun _ : Fin n => P) {x | M * √(n : ℝ) ≤ |∑ i, g (x i) - 0|} := by
        rw [hset]
        rfl
    _ ≤ ENNReal.ofReal (n * V / (M * √(n : ℝ)) ^ 2) := hcheb
    _ ≤ ENNReal.ofReal δ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        rw [mul_pow, Real.sq_sqrt hn0.le, div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hM2 hn0.le]

/-- The deterministic part of the delta method for `(s, m) ↦ 1 - 2 s / m`. -/
theorem gini_det {μ S r m sn z a b M η : ℝ} (hμ : 0 < μ) (hm : μ / 2 ≤ m)
    (hz : |z| ≤ M) (hb : |b| ≤ M) (ha : |a| ≤ η)
    (hsn : r * (sn - S) = z + a) (hmr : r * (m - μ) = b) :
    |r * ((1 - 2 * sn / m) - (1 - 2 * S / μ)) - (-(2 / μ) * z + 2 * S / μ ^ 2 * b)| ≤
      4 * η / μ + (4 * M / μ ^ 2 + 4 * |S| * M / μ ^ 3) * |m - μ| := by
  have hm0 : 0 < m := by linarith
  have key : r * ((1 - 2 * sn / m) - (1 - 2 * S / μ)) - (-(2 / μ) * z + 2 * S / μ ^ 2 * b) =
      -2 * a / m + 2 * z * (m - μ) / (m * μ) + -(2 * S * b * (m - μ) / (m * μ ^ 2)) := by
    have hz' : z = r * (sn - S) - a := by linarith
    subst hz'
    rw [← hmr]
    field_simp
    ring
  rw [key]
  have hM0 : 0 ≤ M := (abs_nonneg z).trans hz
  have h1 : |-2 * a / m| ≤ 4 * η / μ := by
    rw [abs_div, abs_mul, abs_of_pos hm0, div_le_div_iff₀ hm0 hμ]
    have := abs_nonneg a
    norm_num
    nlinarith
  have h2 : |2 * z * (m - μ) / (m * μ)| ≤ 4 * M / μ ^ 2 * |m - μ| := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (mul_pos hm0 hμ), abs_two]
    calc 2 * |z| * |m - μ| / (m * μ) ≤ 2 * M * |m - μ| / (μ / 2 * μ) := by
          gcongr
      _ = 4 * M / μ ^ 2 * |m - μ| := by
          field_simp
          ring
  have h3 : |-(2 * S * b * (m - μ) / (m * μ ^ 2))| ≤ 4 * |S| * M / μ ^ 3 * |m - μ| := by
    rw [abs_neg, abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < m * μ ^ 2),
      abs_two]
    calc 2 * |S| * |b| * |m - μ| / (m * μ ^ 2) ≤ 2 * |S| * M * |m - μ| / (μ / 2 * μ ^ 2) := by
          gcongr
      _ = 4 * |S| * M / μ ^ 3 * |m - μ| := by
          field_simp
          ring
  calc |-2 * a / m + 2 * z * (m - μ) / (m * μ) + -(2 * S * b * (m - μ) / (m * μ ^ 2))|
      ≤ |-2 * a / m| + |2 * z * (m - μ) / (m * μ)| +
          |-(2 * S * b * (m - μ) / (m * μ ^ 2))| := abs_add_three _ _ _
    _ ≤ 4 * η / μ + 4 * M / μ ^ 2 * |m - μ| + 4 * |S| * M / μ ^ 3 * |m - μ| := by
        linarith
    _ = 4 * η / μ + (4 * M / μ ^ 2 + 4 * |S| * M / μ ^ 3) * |m - μ| := by ring

end Sample

/-- Asymptotic linearity of the Gini estimator under `E X₁² < ∞`. -/
theorem gini_hi (hP2 : MemLp id 2 P) {μ EK : ℝ} (hμe : μ = ∫ x, x ∂P)
    (hEK : EK = ∫ y, intSurvivalFn (cdf P) y ∂P) (hμ : 0 < μ) :
    ∀ ε > 0, Tendsto (fun n : ℕ => sampleLaw P n {x | ε ≤
      |√(n : ℝ) * (giniEst n x - giniCoef P) - (√(n : ℝ))⁻¹ * ∑ i, giniGrad P (x i)|})
      atTop (𝓝 0) := by
  intro ε hε
  have hP1 : Integrable id P := hP2.integrable one_le_two
  have hKm := gini_measurable_intSurvivalFn (P := P)
  have hK2 : MemLp (fun x => intSurvivalFn (cdf P) x) 2 P :=
    hP2.of_le hKm.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (isCDF_cdf (P)).abs_intSurvivalFn_le_abs x)
  have hgg : ∀ y, giniGrad P y = -(2 / μ) * (intSurvivalFn (cdf P) y - EK) +
      2 * areaS P / μ ^ 2 * (y - μ) := fun y => by
    simp only [giniGrad, ← hμe, ← hEK]
  have hgc : giniCoef P = 1 - 2 * areaS P / μ := by simp only [giniCoef, ← hμe]
  rw [ENNReal.tendsto_atTop_zero]
  intro e he
  obtain ⟨e', he'0, he'⟩ : ∃ e' : ℝ, 0 < e' ∧ ENNReal.ofReal e' ≤ e := by
    by_cases ht : e = ⊤
    · exact ⟨1, one_pos, ht ▸ le_top⟩
    · exact ⟨e.toReal, ENNReal.toReal_pos he.ne' ht, (ENNReal.ofReal_toReal ht).le⟩
  have hδ : 0 < e' / 3 := by positivity
  have hZ0 : ∫ x, (intSurvivalFn (cdf P) x - EK) ∂P = 0 := by
    rw [integral_sub (gini_integrable_intSurvivalFn hP1) (integrable_const _), integral_const,
      probReal_univ, one_smul, hEK, sub_self]
  have hB0 : ∫ x, (x - μ) ∂P = 0 := by
    rw [integral_sub (f := fun x : ℝ => x) hP1 (integrable_const _), integral_const,
      probReal_univ, one_smul, hμe, sub_self]
  obtain ⟨M₁, hM₁0, hM₁⟩ := gini_tight (g := fun x => intSurvivalFn (cdf P) x - EK)
    (hK2.sub (memLp_const EK)) hZ0 hδ
  obtain ⟨M₂, hM₂0, hM₂⟩ := gini_tight (g := fun x => x - μ) (hP2.sub (memLp_const μ)) hB0 hδ
  obtain ⟨M, hMdef⟩ : ∃ M, M = max M₁ M₂ := ⟨_, rfl⟩
  have hM0 : 0 < M := hMdef ▸ hM₁0.trans_le (le_max_left _ _)
  obtain ⟨C, hCdef⟩ : ∃ C, C = 4 * M / μ ^ 2 + 4 * |areaS P| * M / μ ^ 3 := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hCdef]; positivity
  obtain ⟨η, hηdef⟩ : ∃ η, η = ε * μ / 12 := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hηdef]; positivity
  obtain ⟨N₁, hN₁⟩ := (ENNReal.tendsto_atTop_zero.mp (gini_area_expansion hP1 η hη0))
    (ENNReal.ofReal (e' / 3)) (ENNReal.ofReal_pos.mpr hδ)
  have hinv := (tendsto_inv_sqrt_nat).const_mul M
  rw [mul_zero] at hinv
  have hev1 : ∀ᶠ n : ℕ in atTop, M * (√(n : ℝ))⁻¹ ≤ μ / 2 :=
    hinv.eventually (ge_mem_nhds (by positivity))
  have hinv2 := hinv.const_mul C
  rw [mul_zero] at hinv2
  have hev2 : ∀ᶠ n : ℕ in atTop, C * (M * (√(n : ℝ))⁻¹) < ε / 3 :=
    hinv2.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((hev1.and hev2).and (eventually_gt_atTop 0))
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  obtain ⟨⟨hn1, hn2⟩, hn0⟩ := hN₂ n (le_of_max_le_right hn)
  have hA := hN₁ n (le_of_max_le_left hn)
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn0)
  have hincl : {x : Fin n → ℝ | ε ≤
      |√(n : ℝ) * (giniEst n x - giniCoef P) - (√(n : ℝ))⁻¹ * ∑ i, giniGrad P (x i)|} ⊆
      {x | M₁ ≤ |(√(n : ℝ))⁻¹ * ∑ i, (fun x => intSurvivalFn (cdf P) x - EK) (x i)|} ∪
        {x | M₂ ≤ |(√(n : ℝ))⁻¹ * ∑ i, (fun x => x - μ) (x i)|} ∪
        {x | η ≤ |√(n : ℝ) * (areaEst n x - areaS P) - (√(n : ℝ))⁻¹ * ∑ i,
          (intSurvivalFn (cdf P) (x i) - ∫ y, intSurvivalFn (cdf P) y ∂P)|} := by
    intro x hx
    simp only [mem_union, mem_ofPred_eq] at hx ⊢
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨hz, hb⟩, ha⟩ := hcon
    rw [← hEK] at ha
    obtain ⟨m, hmdef⟩ : ∃ m, m = (n : ℝ)⁻¹ * ∑ i, x i := ⟨_, rfl⟩
    have hmr : √(n : ℝ) * (m - μ) = (√(n : ℝ))⁻¹ * ∑ i, (x i - μ) := by
      rw [hmdef]
      exact esUpper_sqrt_mean_sub x μ
    have hmμ : |m - μ| ≤ M * (√(n : ℝ))⁻¹ := by
      have e1 : m - μ = (√(n : ℝ))⁻¹ * ((√(n : ℝ))⁻¹ * ∑ i, (x i - μ)) := by
        rw [← hmr, ← mul_assoc, inv_mul_cancel₀ hsn.ne', one_mul]
      rw [e1, abs_mul, abs_of_pos (inv_pos.mpr hsn), mul_comm]
      exact mul_le_mul_of_nonneg_right ((hb.le).trans (hMdef ▸ le_max_right _ _))
        (inv_pos.mpr hsn).le
    have hm2 : μ / 2 ≤ m := by
      have := (abs_le.mp (hmμ.trans hn1)).1
      linarith
    have hm0 : 0 < m := by linarith
    have hsn' : √(n : ℝ) * (areaEst n x - areaS P) =
        (√(n : ℝ))⁻¹ * ∑ i, (intSurvivalFn (cdf P) (x i) - EK) +
          (√(n : ℝ) * (areaEst n x - areaS P) -
            (√(n : ℝ))⁻¹ * ∑ i, (intSurvivalFn (cdf P) (x i) - EK)) := by ring
    have hdet := gini_det (S := areaS P) hμ hm2
      ((hz.le).trans (hMdef ▸ le_max_left _ _)) ((hb.le).trans (hMdef ▸ le_max_right _ _))
      ha.le hsn' hmr
    have hlin : (√(n : ℝ))⁻¹ * ∑ i, giniGrad P (x i) =
        -(2 / μ) * ((√(n : ℝ))⁻¹ * ∑ i, (intSurvivalFn (cdf P) (x i) - EK)) +
          2 * areaS P / μ ^ 2 * ((√(n : ℝ))⁻¹ * ∑ i, (x i - μ)) := by
      simp only [hgg]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    have hest : giniEst n x = 1 - 2 * areaEst n x / m := by
      rw [hmdef] at hm0 ⊢
      simp only [giniEst, hm0, ↓reduceIte]
    rw [hest, hgc, hlin] at hx
    have h4 : 4 * η / μ = ε / 3 := by
      rw [hηdef]
      field_simp
      ring
    rw [h4, ← hCdef] at hdet
    have hCm : C * |m - μ| ≤ C * (M * (√(n : ℝ))⁻¹) := mul_le_mul_of_nonneg_left hmμ hC0
    linarith
  calc sampleLaw P n {x : Fin n → ℝ | ε ≤
      |√(n : ℝ) * (giniEst n x - giniCoef P) - (√(n : ℝ))⁻¹ * ∑ i, giniGrad P (x i)|}
      ≤ sampleLaw P n ({x | M₁ ≤ |(√(n : ℝ))⁻¹ * ∑ i, (fun x => intSurvivalFn (cdf P) x - EK) (x i)|} ∪
        {x | M₂ ≤ |(√(n : ℝ))⁻¹ * ∑ i, (fun x => x - μ) (x i)|} ∪
        {x | η ≤ |√(n : ℝ) * (areaEst n x - areaS P) - (√(n : ℝ))⁻¹ * ∑ i,
          (intSurvivalFn (cdf P) (x i) - ∫ y, intSurvivalFn (cdf P) y ∂P)|}) := measure_mono hincl
    _ ≤ sampleLaw P n {x | M₁ ≤ |(√(n : ℝ))⁻¹ * ∑ i, (fun x => intSurvivalFn (cdf P) x - EK) (x i)|} +
        sampleLaw P n {x | M₂ ≤ |(√(n : ℝ))⁻¹ * ∑ i, (fun x => x - μ) (x i)|} +
        sampleLaw P n {x | η ≤ |√(n : ℝ) * (areaEst n x - areaS P) - (√(n : ℝ))⁻¹ * ∑ i,
          (intSurvivalFn (cdf P) (x i) - ∫ y, intSurvivalFn (cdf P) y ∂P)|} :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ ENNReal.ofReal (e' / 3) + ENNReal.ofReal (e' / 3) + ENNReal.ofReal (e' / 3) :=
        add_le_add (add_le_add (hM₁ n) (hM₂ n)) hA
    _ = ENNReal.ofReal e' := by
        rw [← ENNReal.ofReal_add hδ.le hδ.le, ← ENNReal.ofReal_add (by positivity) hδ.le]
        congr 1
        ring
    _ ≤ e := he'

theorem gini_quot (S A μ b t : ℝ) (hμ : μ ≠ 0) (ht : t ≠ 0) (hm : μ + t * b ≠ 0) :
    (2 * S * b - 2 * μ * ((A - S) / t)) / (μ * (μ + t * b)) =
      (1 - 2 * A / (μ + t * b) - (1 - 2 * S / μ)) / t := by
  have hm' : μ + b * t ≠ 0 := by rwa [mul_comm]
  field_simp
  ring

/-- **The Gini coefficient**: the gradient. -/
theorem gini_deriv (hP1 : Integrable id P) (hμ : 0 < ∫ x, x ∂P) :
    MemLp (giniGrad P) 1 P ∧ ∫ x, giniGrad P x ∂P = 0 ∧
    ∀ h, BddScore P h → Tendsto (fun t => (giniCoef (tilt P h t) - giniCoef P) / t) (𝓝[≠] 0)
      (𝓝 (∫ x, giniGrad P x * h x ∂P)) := by
  obtain ⟨μ, hμe⟩ : ∃ μ, μ = ∫ x, x ∂P := ⟨_, rfl⟩
  obtain ⟨EK, hEK⟩ : ∃ EK, EK = ∫ y, intSurvivalFn (cdf P) y ∂P := ⟨_, rfl⟩
  rw [← hμe] at hμ
  have hμ' : μ ≠ 0 := hμ.ne'
  have hKi := gini_integrable_intSurvivalFn hP1
  have hgg : giniGrad P = fun x => -(2 / μ) * (intSurvivalFn (cdf P) x - EK) +
      2 * areaS P / μ ^ 2 * (x - μ) := by
    funext x
    simp only [giniGrad, ← hμe, ← hEK]
  rw [hgg]
  have hA : Integrable (fun x => -(2 / μ) * (intSurvivalFn (cdf P) x - EK)) P :=
    (hKi.sub (integrable_const EK)).const_mul _
  have hB : Integrable (fun x : ℝ => 2 * areaS P / μ ^ 2 * (x - μ)) P :=
    (hP1.sub (integrable_const μ)).const_mul _
  refine ⟨?_, ?_, fun h hh => ?_⟩
  · rw [memLp_one_iff_integrable]
    exact hA.add hB
  · rw [integral_add hA hB, integral_const_mul, integral_const_mul,
      integral_sub hKi (integrable_const _), integral_sub (f := fun x : ℝ => x) hP1
        (integrable_const _)]
    simp only [integral_const, probReal_univ, one_smul, ← hEK, ← hμe]
    ring
  · have hhx : Integrable (fun x => h x * x) P :=
      hP1.bdd_mul hh.1.aestronglyMeasurable
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact abs_le_supNorm hh x)
    have hhK : Integrable (fun x => h x * (intSurvivalFn (cdf P) x - EK)) P :=
      (hKi.sub (integrable_const EK)).bdd_mul hh.1.aestronglyMeasurable
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact abs_le_supNorm hh x)
    have ha := gini_area_deriv hP1 hh
    rw [← hEK] at ha
    set c := ∫ x, h x * (intSurvivalFn (cdf P) x - EK) ∂P with hc
    set b := ∫ x, h x * x ∂P with hb
    have hval : ∫ x, (-(2 / μ) * (intSurvivalFn (cdf P) x - EK) + 2 * areaS P / μ ^ 2 * (x - μ)) *
        h x ∂P = (2 * areaS P * b - 2 * μ * c) / (μ * (μ + 0 * b)) := by
      have e : (fun x => (-(2 / μ) * (intSurvivalFn (cdf P) x - EK) +
          2 * areaS P / μ ^ 2 * (x - μ)) * h x) = fun x =>
          (-(2 / μ)) * (h x * (intSurvivalFn (cdf P) x - EK)) + 2 * areaS P / μ ^ 2 * (h x * x) -
            2 * areaS P / μ ^ 2 * μ * h x := by
        funext x
        ring
      have i1 : Integrable (fun x => -(2 / μ) * (h x * (intSurvivalFn (cdf P) x - EK))) P :=
        hhK.const_mul _
      have i2 : Integrable (fun x => 2 * areaS P / μ ^ 2 * (h x * x)) P := hhx.const_mul _
      have i3 : Integrable (fun x => 2 * areaS P / μ ^ 2 * μ * h x) P :=
        (integrable_score hh).const_mul _
      have i12 : Integrable (fun x => -(2 / μ) * (h x * (intSurvivalFn (cdf P) x - EK)) +
          2 * areaS P / μ ^ 2 * (h x * x)) P := i1.add i2
      rw [e, integral_sub i12 i3, integral_add i1 i2,
        integral_const_mul, integral_const_mul, integral_const_mul, hh.2.2, ← hc, ← hb,
        zero_mul, add_zero, mul_zero, sub_zero]
      field_simp
      ring
    rw [hval]
    have hmt : Tendsto (fun t : ℝ => μ + t * b) (𝓝[≠] 0) (𝓝 (μ + 0 * b)) :=
      ((continuous_const.add (continuous_id.mul continuous_const)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    have hμ0 : μ * (μ + 0 * b) ≠ 0 := by rw [zero_mul, add_zero]; positivity
    have hlim := ((tendsto_const_nhds (x := 2 * areaS P * b)).sub (ha.const_mul (2 * μ))).div
      (hmt.const_mul μ) hμ0
    refine hlim.congr' ?_
    have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |t| * supNorm h < 1 := by
      have : Tendsto (fun t : ℝ => |t| * supNorm h) (𝓝 0) (𝓝 (|0| * supNorm h)) :=
        (continuous_abs.tendsto 0).mul_const _
      rw [abs_zero, zero_mul] at this
      exact (this.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds one_pos)
    have hev2 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < μ + t * b := by
      rw [zero_mul, add_zero] at hmt
      exact hmt.eventually (lt_mem_nhds hμ)
    filter_upwards [hev, hev2, self_mem_nhdsWithin] with t hts hpos ht0
    have ht0' : t ≠ 0 := ht0
    simp only [Pi.div_apply, giniCoef]
    rw [gini_integral_tilt_id hP1 hh hts, ← hμe, ← hb]
    exact gini_quot _ _ _ _ _ hμ' ht0' hpos.ne'

/-- **The Gini coefficient**: no regular estimator under an infinite variance. -/
theorem gini_not_regular (hpos : ∀ᵐ x ∂P, 0 ≤ x)
    (hP1 : Integrable id P) (hμ : 0 < ∫ x, x ∂P) (hP2 : ¬ MemLp id 2 P)
    (T : ∀ n, (Fin n → ℝ) → ℝ) (L : Measure ℝ) [IsProbabilityMeasure L] :
    ¬ IsRegular P giniCoef T L := by
  obtain ⟨h1, h0, hθ⟩ := gini_deriv hP1 hμ
  have hS := gini_areaS_pos hpos hP1 hμ
  refine not_isRegular_of_not_memLp P giniCoef (giniGrad P) ?_
    (memLp_one_iff_integrable.mp h1) h0 ?_ hθ T L
  · unfold giniGrad
    exact (measurable_const.mul (gini_measurable_intSurvivalFn.sub measurable_const)).add
      (measurable_const.mul (measurable_id.sub measurable_const))
  · intro hm2
    apply hP2
    have hK2 : MemLp (fun x => intSurvivalFn (cdf P) x) 2 P := by
      have h2 : LeftSecondMoment P := by
        unfold LeftSecondMoment
        refine (memLp_const (0 : ℝ)).ae_eq ?_
        filter_upwards [hpos] with x hx
        simp [hx]
      exact (memLp_intSurvivalFn_iff_of_integrable_id hP1).mpr h2
    obtain ⟨μ, hμe⟩ : ∃ μ, μ = ∫ x, x ∂P := ⟨_, rfl⟩
    obtain ⟨EK, hEK⟩ : ∃ EK, EK = ∫ y, intSurvivalFn (cdf P) y ∂P := ⟨_, rfl⟩
    rw [← hμe] at hμ
    have hμ' : μ ≠ 0 := hμ.ne'
    have hS' : areaS P ≠ 0 := hS.ne'
    have e : (id : ℝ → ℝ) = fun x => μ + μ ^ 2 / (2 * areaS P) *
        (giniGrad P x + 2 / μ * (intSurvivalFn (cdf P) x - EK)) := by
      funext x
      simp only [giniGrad, id, ← hμe, ← hEK]
      field_simp
      ring
    rw [e]
    exact (memLp_const μ).add ((hm2.add ((hK2.sub (memLp_const EK)).const_mul _)).const_mul _)

/-- **The upper expected shortfall**: the gradient. -/
theorem esUpper_deriv (hP1 : Integrable id P) (h2 : LeftSecondMoment P) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hQα : ContinuousAt (quantileFn (cdf P)) α) :
    ∀ h, BddScore P h → Tendsto (fun t => (esUpper α (tilt P h t) - esUpper α P) / t) (𝓝[≠] 0)
      (𝓝 (∫ x, (max (x - quantileFn (cdf P) α) 0 -
        ∫ y, max (y - quantileFn (cdf P) α) 0 ∂P) / (1 - α) * h x ∂P)) := by
  intro h hh
  have hc : 1 - α ≠ 0 := by linarith [hα.2]
  have hd := (esUpper_kappa_deriv hP1 h2 hα hQα hh).div_const (1 - α)
  have hlim : ∫ x, (max (x - quantileFn (cdf P) α) 0 -
      ∫ y, max (y - quantileFn (cdf P) α) 0 ∂P) / (1 - α) * h x ∂P =
      (∫ x, (max (x - quantileFn (cdf P) α) 0 -
        ∫ y, max (y - quantileFn (cdf P) α) 0 ∂P) * h x ∂P) / (1 - α) := by
    simp_rw [div_mul_eq_mul_div]
    exact integral_div _ _
  rw [hlim]
  refine hd.congr fun t => ?_
  simp only [esUpper]
  rw [div_sub_div_same, div_div, div_div, mul_comm]

/-- **The upper expected shortfall**: no regular estimator under an infinite right variance. -/
theorem esUpper_not_regular (hP1 : Integrable id P)
    (h2 : LeftSecondMoment P) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hQα : ContinuousAt (quantileFn (cdf P)) α) (hP2 : ¬ MemLp (fun x => max x 0) 2 P)
    (T : ∀ n, (Fin n → ℝ) → ℝ) (L : Measure ℝ) [IsProbabilityMeasure L] :
    ¬ IsRegular P (esUpper α) T L := by
  set q := quantileFn (cdf P) α with hq
  have hc : 1 - α ≠ 0 := by linarith [hα.2]
  have hM := esUpper_integrable_max hP1 q
  refine not_isRegular_of_not_memLp P (esUpper α)
    (fun x => (max (x - q) 0 - ∫ y, max (y - q) 0 ∂P) / (1 - α)) ?_ ?_ ?_ ?_
    (esUpper_deriv hP1 h2 hα hQα) T L
  · exact (((measurable_id.sub measurable_const).max measurable_const).sub
      measurable_const).div_const _
  · exact (hM.sub (integrable_const _)).div_const _
  · rw [integral_div, integral_sub hM (integrable_const _), integral_const, probReal_univ,
      one_smul, sub_self, zero_div]
  · intro hm
    apply hP2
    have hmax : MemLp (fun x : ℝ => max (x - q) 0) 2 P := by
      have e : (fun x : ℝ => max (x - q) 0) = fun x =>
          (1 - α) * ((max (x - q) 0 - ∫ y, max (y - q) 0 ∂P) / (1 - α)) +
            ∫ y, max (y - q) 0 ∂P := by
        funext x
        field_simp
        ring
      rw [e]
      exact (hm.const_mul _).add (memLp_const _)
    have hsum : MemLp (fun x : ℝ => max (x - q) 0 + |q|) 2 P := hmax.add (memLp_const |q|)
    refine hsum.of_le (measurable_id.max measurable_const).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    have h0 : 0 ≤ max (x - q) 0 := le_max_right _ _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _),
      abs_of_nonneg (by positivity : 0 ≤ max (x - q) 0 + |q|)]
    rcases le_total x 0 with hx | hx
    · rw [max_eq_right hx]
      positivity
    · rw [max_eq_left hx]
      linarith [le_max_left (x - q) 0, le_abs_self q]

end QuantileProcess.IntegratedQuantile
