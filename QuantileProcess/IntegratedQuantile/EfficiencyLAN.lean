/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.EfficiencyDefs
import Mathlib.Probability.CramerWold

/-!
# Local asymptotic normality of the bounded tilts

For `h ∈ 𝓗`:
* `tilt P h t` is a probability measure for `|t| ‖h‖_∞ < 1`, and `P_{n,h}` is the tilt at
  `n^{-1/2}` once `n > ‖h‖_∞²` (`isProbabilityMeasure_tilt`, `pathLaw_eq_tilt`);
* the path is differentiable in quadratic mean with score `h`, with
  `∫ ((√(1 + th) - 1)/t - h/2)² dP ≤ t² ‖h‖_∞⁴` for `|t| ‖h‖_∞ ≤ ½` (`tilt_dqm_bound`, `tiltDQM`);
* `dP_{n,h}ⁿ/dPⁿ = ∏_i (1 + n^{-1/2} h(x_i))` (`sampleLaw_pathLaw`), and under `Pⁿ`
  `log dP_{n,h}ⁿ/dPⁿ = n^{-1/2} ∑ h(x_i) - ½ Ph² + o_P(1)` (`lan_expansion`), with
  `n^{-1/2} ∑ h(x_i) ⇝ N(0, Ph²)` (`lan_score_clt`);
* `P_{n,h}ⁿ` and `Pⁿ` are mutually contiguous (`contiguous`);
* the experiments `(Pⁿ_{n,h} : h ∈ 𝓗)` are asymptotically normal in the sense of van der Vaart
  and Wellner (2023, p. 559) (`lan_asympNormal : AsympNormalTilts P`, for every probability `P`
  on `ℝ`): for `h_1, …, h_k ∈ 𝓗`, under `Pⁿ`,
  `(log dP_{n,h_j}ⁿ/dPⁿ + ½ Ph_j²)_{j ≤ k} ⇝ N_k(0, (P h_i h_j)_{ij})`.

The standard route derives the expansion from van der Vaart and Wellner (2023), Lemma 3.11.11, and
contiguity from their Example 3.11.6. For bounded tilts both are elementary and are proved here:
`log(1 + y) = y - y²/2 + O(|y|³)` and the law of large numbers for `h²` give the expansion, and the
likelihood ratio `L_n` has `E L_n² = (1 + Ph²/n)ⁿ ≤ e^{Ph²}` under `Pⁿ` and
`E L_n⁻¹ ≤ (1 + 2Ph²/n)ⁿ`, so the pointwise bounds `L 1_A ≤ M 1_A + L²/M` and
`1_A ≤ M L 1_A + L⁻¹/M` give contiguity in both directions.

Asymptotic normality: the Radon–Nikodym derivative `dP_{n,h}ⁿ/dPⁿ` is
`∏_i (1 + n^{-1/2} h(x_i))` almost surely (`log_rnDeriv_sampleLaw`), so each coordinate is
`n^{-1/2} ∑ h_j(x_i) + o_P(1)` by the expansion; the score vector converges to
`N_k(0, (P h_i h_j)_{ij})` by the multivariate central limit theorem (`lan_joint_score_clt`:
mathlib's scalar CLT for `∑ t_j h_j ∈ 𝓗` and the Cramér–Wold theorem); and Slutsky's lemma
(`asympLin_tendstoInDistribution_of_sub`) concludes. This discharges the premise of the convolution
theorem `ConvolutionTilt1` (proved as `convolutionTilt1`).
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core QuantileProcess.External

variable {P : Measure ℝ} [IsProbabilityMeasure P] {h : ℝ → ℝ}

/-! ### Elementary bounds -/

omit [IsProbabilityMeasure P] in
theorem sq_le_supNorm_sq (hh : BddScore P h) (x : ℝ) : h x ^ 2 ≤ supNorm h ^ 2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_supNorm hh x) 2

theorem integrable_score (hh : BddScore P h) : Integrable h P :=
  integrable_of_abs_le hh.1 _ (abs_le_supNorm hh)

theorem integrable_score_sq (hh : BddScore P h) : Integrable (fun y => h y ^ 2) P :=
  integrable_of_abs_le (hh.1.pow_const 2) (supNorm h ^ 2) fun y => by
    rw [abs_of_nonneg (sq_nonneg _)]; exact sq_le_supNorm_sq hh y

omit [IsProbabilityMeasure P] in
theorem abs_mul_score_le (hh : BddScore P h) {t a : ℝ} (ht : |t| * supNorm h ≤ a) (x : ℝ) :
    |t * h x| ≤ a := by
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (abs_le_supNorm hh x) (abs_nonneg t)).trans ht

omit [IsProbabilityMeasure P] in
theorem density_bounds (hh : BddScore P h) {t : ℝ} (ht : |t| * supNorm h ≤ 1 / 2) (x : ℝ) :
    1 / 2 ≤ 1 + t * h x ∧ 1 + t * h x ≤ 3 / 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_mul_score_le hh ht x)
  constructor <;> linarith

omit [IsProbabilityMeasure P] in
theorem measurable_density (hh : BddScore P h) (t : ℝ) : Measurable fun y => 1 + t * h y :=
  measurable_const.add (measurable_const.mul hh.1)

omit [IsProbabilityMeasure P] in
theorem abs_inv_sqrt_mul_lt (hh : BddScore P h) {n : ℕ} (hn : supNorm h ^ 2 < n) :
    |(√(n : ℝ))⁻¹| * supNorm h < 1 := by
  have hn0 : (0 : ℝ) < n := (sq_nonneg _).trans_lt hn
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  rw [abs_of_pos (inv_pos.2 hsq), inv_mul_lt_iff₀ hsq, mul_one]
  exact (Real.lt_sqrt (supNorm_nonneg hh)).2 hn

theorem eventually_inv_sqrt_mul_lt (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, (√(n : ℝ))⁻¹ * a < b := by
  have := tendsto_inv_sqrt_nat.mul_const a
  rw [zero_mul] at this
  exact this.eventually (gt_mem_nhds hb)

theorem eventually_good (S : ℝ) : ∀ᶠ n : ℕ in atTop,
    0 < n ∧ S ^ 2 < n ∧ |(√(n : ℝ))⁻¹| * S ≤ 1 / 2 := by
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (S ^ 2),
    eventually_inv_sqrt_mul_lt S (by norm_num : (0 : ℝ) < 1 / 2)] with n h1 h2 h3
  exact ⟨h1, h2, by rw [abs_of_nonneg (by positivity)]; exact h3.le⟩

theorem one_add_div_pow_le_exp {x : ℝ} {n : ℕ} (hn : 0 < n) (hx : 0 ≤ 1 + x / n) :
    (1 + x / n) ^ n ≤ Real.exp x := by
  calc (1 + x / n) ^ n ≤ Real.exp (x / n) ^ n :=
        pow_le_pow_left₀ hx (by linarith [Real.add_one_le_exp (x / n)]) n
    _ = Real.exp x := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp

theorem abs_sqrt_one_add_sub_le {y : ℝ} (hy : -1 ≤ y) : |√(1 + y) - 1 - y / 2| ≤ y ^ 2 := by
  set s := √(1 + y)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 + y := Real.sq_sqrt (by linarith)
  have h1 : s - 1 - y / 2 = -((s - 1) ^ 2 / 2) := by linear_combination (1 / 2) * hs2
  have h2 : (s - 1) ^ 2 ≤ y ^ 2 := by
    have hy' : y = (s - 1) * (s + 1) := by linear_combination -hs2
    rw [hy']
    nlinarith [mul_nonneg (sq_nonneg (s - 1)) (show 0 ≤ s ^ 2 + 2 * s by positivity)]
  rw [h1, abs_neg, abs_of_nonneg (by positivity)]
  linarith [sq_nonneg (s - 1)]

theorem abs_log_one_add_sub_le {y : ℝ} (hy : |y| ≤ 1 / 2) :
    |Real.log (1 + y) - y + y ^ 2 / 2| ≤ 2 * |y| ^ 3 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -y) (by rw [abs_neg]; linarith) 2
  calc |Real.log (1 + y) - y + y ^ 2 / 2|
        = |(∑ i ∈ Finset.range 2, (-y) ^ (i + 1) / (i + 1)) + Real.log (1 - -y)| := by
          congr 1
          simp [Finset.sum_range_succ]
          ring
    _ ≤ |-y| ^ (2 + 1) / (1 - |-y|) := h
    _ ≤ 2 * |y| ^ 3 := by
          rw [abs_neg, show (2 : ℕ) + 1 = 3 from rfl, div_le_iff₀ (by linarith)]
          nlinarith [mul_nonneg (pow_nonneg (abs_nonneg y) 3) (show 0 ≤ 1 / 2 - |y| by linarith)]

/-! ### The tilts -/

theorem isProbabilityMeasure_tilt (hh : BddScore P h) {t : ℝ} (ht : |t| * supNorm h < 1) :
    IsProbabilityMeasure (tilt P h t) := by
  have hpos : ∀ x, 0 ≤ 1 + t * h x := fun x => by
    have := abs_mul_score_le hh ht.le x
    linarith [neg_abs_le (t * h x)]
  have hint : Integrable (fun x => t * h x) P := (integrable_score hh).const_mul t
  have hint1 : Integrable (fun x => 1 + t * h x) P := (integrable_const 1).add hint
  constructor
  rw [tilt, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint1 (ae_of_all _ hpos),
    integral_add (integrable_const 1) hint, integral_const_mul, hh.2.2]
  simp

theorem pathLaw_eq_tilt (hh : BddScore P h) {n : ℕ} (hn : supNorm h ^ 2 < n) :
    pathLaw P h n = tilt P h (√(n : ℝ))⁻¹ := by
  unfold pathLaw
  split_ifs with hc
  · rfl
  · exact absurd ⟨hn, isProbabilityMeasure_tilt hh (abs_inv_sqrt_mul_lt hh hn)⟩ hc

/-- `n^{-1/2} → 0` from the right. -/
theorem tendsto_inv_sqrt_nat_nhdsGT : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_sqrt_nat, (eventually_gt_atTop 0).mono fun n hn =>
    inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hn))⟩

/-- A limit of `(θ(P_{t,h}) - θ(P))/t` as `t ↓ 0` is also the limit along `P_{n,h}`,
`t = n^{-1/2}`. -/
theorem tendsto_pathLaw_of_tilt {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {θ : Measure ℝ → B} (hh : BddScore P h) {v : B}
    (hv : Tendsto (fun t : ℝ => t⁻¹ • (θ (tilt P h t) - θ P)) (𝓝[>] 0) (𝓝 v)) :
    Tendsto (fun n : ℕ => √(n : ℝ) • (θ (pathLaw P h n) - θ P)) atTop (𝓝 v) := by
  refine (hv.comp tendsto_inv_sqrt_nat_nhdsGT).congr' ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (supNorm h ^ 2)]
    with n hn
  rw [Function.comp_apply, inv_inv, pathLaw_eq_tilt hh hn]

/-- A two-sided path limit gives the limit along `P_{n,h}`: `√n (θ(P_{n,h}) - θ(P)) → v`. -/
theorem tendsto_pathLaw_of_tilt_ne {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {θ : Measure ℝ → B} (hh : BddScore P h) {v : B}
    (hv : Tendsto (fun t : ℝ => t⁻¹ • (θ (tilt P h t) - θ P)) (𝓝[≠] 0) (𝓝 v)) :
    Tendsto (fun n : ℕ => √(n : ℝ) • (θ (pathLaw P h n) - θ P)) atTop (𝓝 v) :=
  tendsto_pathLaw_of_tilt hh (hv.mono_left (nhdsWithin_mono _ fun _ hx => ne_of_gt hx))

/-- The derivative along the tilt paths is the limit of `√n (θ(P_{n,h}) - θ(P))`. -/
theorem _root_.QuantileProcess.Core.DiffAlongTilts.tendsto_pathLaw {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] {θ : Measure ℝ → B} {θdot : (ℝ → ℝ) → B}
    (hd : DiffAlongTilts P θ θdot) (hh : BddScore P h) :
    Tendsto (fun n : ℕ => √(n : ℝ) • (θ (pathLaw P h n) - θ P)) atTop (𝓝 (θdot h)) :=
  tendsto_pathLaw_of_tilt hh ((hd.2.2.2 h hh).mono_left (nhdsGT_le_nhdsNE 0))

theorem tilt_dqm_bound (hh : BddScore P h) {t : ℝ} (ht0 : t ≠ 0) (ht : |t| * supNorm h ≤ 1 / 2) :
    ∫ x, ((√(1 + t * h x) - 1) / t - h x / 2) ^ 2 ∂P ≤ t ^ 2 * supNorm h ^ 4 := by
  have hpt : ∀ x, ((√(1 + t * h x) - 1) / t - h x / 2) ^ 2 ≤ t ^ 2 * supNorm h ^ 4 := by
    intro x
    have hb := abs_sqrt_one_add_sub_le (y := t * h x)
      (by linarith [(density_bounds hh ht x).1])
    have e : (√(1 + t * h x) - 1) / t - h x / 2 = (√(1 + t * h x) - 1 - t * h x / 2) / t := by
      field_simp
    have hx4 : h x ^ 4 ≤ supNorm h ^ 4 := by
      have := pow_le_pow_left₀ (sq_nonneg _) (sq_le_supNorm_sq hh x) 2
      rw [← pow_mul, ← pow_mul] at this
      exact this
    rw [e, div_pow]
    calc (√(1 + t * h x) - 1 - t * h x / 2) ^ 2 / t ^ 2 ≤ ((t * h x) ^ 2) ^ 2 / t ^ 2 := by
          exact div_le_div_of_nonneg_right (sq_le_sq' (abs_le.1 hb).1 (abs_le.1 hb).2)
            (sq_nonneg t)
      _ = t ^ 2 * h x ^ 4 := by field_simp
      _ ≤ t ^ 2 * supNorm h ^ 4 := by gcongr
  have := norm_integral_le_of_norm_le_const (μ := P)
    (f := fun x => ((√(1 + t * h x) - 1) / t - h x / 2) ^ 2) (C := t ^ 2 * supNorm h ^ 4)
    (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt x)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at this
  exact (le_abs_self _).trans this

theorem tiltDQM (hh : BddScore P h) : TiltDQM P h := by
  have hlim : Tendsto (fun t : ℝ => t ^ 2 * supNorm h ^ 4) (𝓝[≠] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |t| * supNorm h ≤ 1 / 2 := by
    have : Tendsto (fun t : ℝ => |t| * supNorm h) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) 0 0 (by simp)
    exact (this.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).filter_mono
      nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun t => integral_nonneg fun x => sq_nonneg _) ?_ hlim
  filter_upwards [hev, self_mem_nhdsWithin] with t ht ht0
  exact tilt_dqm_bound hh ht0 ht

theorem sampleLaw_pathLaw (hh : BddScore P h) {n : ℕ} (hn : supNorm h ^ 2 < n) :
    sampleLaw (pathLaw P h n) n = (sampleLaw P n).withDensity
      fun x => ENNReal.ofReal (∏ i, (1 + (√(n : ℝ))⁻¹ * h (x i))) := by
  have hlt := abs_inv_sqrt_mul_lt hh hn
  have hpos : ∀ y, 0 ≤ 1 + (√(n : ℝ))⁻¹ * h y := fun y => by
    have := abs_mul_score_le hh hlt.le y
    linarith [neg_abs_le ((√(n : ℝ))⁻¹ * h y)]
  have := isProbabilityMeasure_tilt hh hlt
  set G : ℝ → ENNReal := fun y => ENNReal.ofReal (1 + (√(n : ℝ))⁻¹ * h y) with hG_def
  have hG : Measurable G := ENNReal.measurable_ofReal.comp (measurable_density hh _)
  rw [pathLaw_eq_tilt hh hn]
  unfold sampleLaw
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have key : (Set.univ.pi s).indicator
      (fun x : Fin n → ℝ => ENNReal.ofReal (∏ i, (1 + (√(n : ℝ))⁻¹ * h (x i)))) =
      fun x => ∏ i, (s i).indicator G (x i) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx, ENNReal.ofReal_prod_of_nonneg (fun i _ => hpos _)]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [key]
  refine (lintegral_prod_eq_prod_lintegral_of_indepFun (μ := Measure.pi fun _ : Fin n => P)
    Finset.univ (fun i x => (s i).indicator G (x i))
    (iIndepFun_pi (μ := fun _ => P) fun i => (hG.indicator (hs i)).aemeasurable)
    (fun i => (hG.indicator (hs i)).comp (measurable_pi_apply i))).trans ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  refine ((measurePreserving_eval (fun _ => P) i).lintegral_comp (hG.indicator (hs i))).trans ?_
  rw [lintegral_indicator (hs i), tilt, withDensity_apply _ (hs i)]

/-! ### The expansion of the log likelihood ratio -/

omit [IsProbabilityMeasure P] in
theorem lan_remainder_bound (hh : BddScore P h) {n : ℕ} (hn : 0 < n)
    (hc : (√(n : ℝ))⁻¹ * supNorm h ≤ 1 / 2) (x : Fin n → ℝ) :
    |∑ i, Real.log (1 + (√(n : ℝ))⁻¹ * h (x i)) -
        ((√(n : ℝ))⁻¹ * ∑ i, h (x i) - (∫ y, h y ^ 2 ∂P) / 2) +
        ((n : ℝ)⁻¹ * ∑ i, h (x i) ^ 2 - ∫ y, h y ^ 2 ∂P) / 2| ≤
      2 * supNorm h ^ 3 * (√(n : ℝ))⁻¹ := by
  set c := (√(n : ℝ))⁻¹ with hc_def
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hc0 : 0 < c := inv_pos.2 (Real.sqrt_pos.2 hn')
  have hc2 : c ^ 2 = (n : ℝ)⁻¹ := by rw [hc_def, inv_pow, Real.sq_sqrt hn'.le]
  have habs : ∀ i, |c * h (x i)| ≤ c * supNorm h := fun i => by
    rw [abs_mul, abs_of_pos hc0]
    exact mul_le_mul_of_nonneg_left (abs_le_supNorm hh _) hc0.le
  have e1 : ∑ i, c * h (x i) = c * ∑ i, h (x i) := (Finset.mul_sum _ _ _).symm
  have e2 : ∑ i, (c * h (x i)) ^ 2 / 2 = c ^ 2 / 2 * ∑ i, h (x i) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e : ∑ i, Real.log (1 + c * h (x i)) - (c * ∑ i, h (x i) - (∫ y, h y ^ 2 ∂P) / 2) +
      ((n : ℝ)⁻¹ * ∑ i, h (x i) ^ 2 - ∫ y, h y ^ 2 ∂P) / 2 =
      ∑ i, (Real.log (1 + c * h (x i)) - c * h (x i) + (c * h (x i)) ^ 2 / 2) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, e1, e2, ← hc2]
    ring
  have hnc : (n : ℝ) * c ^ 2 = 1 := by rw [hc2, mul_inv_cancel₀ hn'.ne']
  rw [e]
  calc |∑ i, (Real.log (1 + c * h (x i)) - c * h (x i) + (c * h (x i)) ^ 2 / 2)|
        ≤ ∑ i, |Real.log (1 + c * h (x i)) - c * h (x i) + (c * h (x i)) ^ 2 / 2| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, 2 * (c * supNorm h) ^ 3 := Finset.sum_le_sum fun i _ =>
          (abs_log_one_add_sub_le ((habs i).trans hc)).trans (by gcongr; exact habs i)
    _ = 2 * supNorm h ^ 3 * c := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          linear_combination (2 * supNorm h ^ 3 * c) * hnc

theorem le_abs_of_remainder {D M Q r ε : ℝ} (hR : |D + (M - Q) / 2| ≤ r) (hr : 2 * r < ε)
    (hD : ε ≤ |D|) : ε ≤ |M - Q| := by
  have h1 := abs_add_le (D + (M - Q) / 2) (-((M - Q) / 2))
  rw [abs_neg, add_neg_cancel_right] at h1
  have h2 : |(M - Q) / 2| = |M - Q| / 2 := by rw [abs_div, abs_two]
  linarith

/-- **Local asymptotic normality**, the expansion of the log likelihood ratio under `Pⁿ`. -/
theorem lan_expansion (hh : BddScore P h) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => sampleLaw P n {x | ε ≤ |∑ i, Real.log (1 + (√(n : ℝ))⁻¹ * h (x i)) -
      ((√(n : ℝ))⁻¹ * ∑ i, h (x i) - (∫ y, h y ^ 2 ∂P) / 2)|}) atTop (𝓝 0) := by
  have hm := hh.1
  obtain ⟨hmeas, hind, hid, -⟩ := iidSample_canonP P
  set Y : ℕ → (ℕ → ℝ) → ℝ := fun k ω => h (ω k) ^ 2 with hY_def
  have hYm : ∀ k, Measurable (Y k) := fun k => (hm.comp (hmeas k)).pow_const 2
  have hYind : iIndepFun Y (canonP P) := hind.comp (fun _ y => h y ^ 2) fun _ => hm.pow_const 2
  have hYid : ∀ k, IdentDistrib (Y k) (Y 0) (canonP P) (canonP P) :=
    fun k => (hid k).comp (hm.pow_const 2)
  have hYint : Integrable (Y 0) (canonP P) :=
    integrable_of_abs_le (hYm 0) (supNorm h ^ 2) fun ω => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact sq_le_supNorm_sq hh _
  have hmean : ∫ ω, Y 0 ω ∂canonP P = ∫ y, h y ^ 2 ∂P := by
    have := integral_map (μ := canonP P) (φ := fun ω : ℕ → ℝ => ω 0) (f := fun y => h y ^ 2)
      (measurable_pi_apply 0).aemeasurable (hm.pow_const 2).aestronglyMeasurable
    rw [map_coord_canonP] at this
    exact this.symm
  have hslln := strong_law_ae Y hYint (fun i j hij => hYind.indepFun hij) hYid
  rw [hmean] at hslln
  have hmeasure := tendstoInMeasure_of_tendsto_ae (μ := canonP P)
    (f := fun (n : ℕ) ω => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y i ω)
    (g := fun _ => ∫ y, h y ^ 2 ∂P)
    (fun n => ((Finset.measurable_sum _ fun i _ => hYm i).const_smul
      ((n : ℝ)⁻¹)).aestronglyMeasurable)
    hslln
  have hB := hmeasure (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  have hBeq : ∀ n : ℕ, canonP P {ω | ENNReal.ofReal ε ≤
      edist ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y i ω) (∫ y, h y ^ 2 ∂P)} =
      sampleLaw P n {x | ε ≤ |(n : ℝ)⁻¹ * ∑ i, h (x i) ^ 2 - ∫ y, h y ^ 2 ∂P|} := by
    intro n
    rw [← measure_restrictN_preimage P n (measurableSet_le measurable_const (by fun_prop))]
    congr 1
    ext ω
    simp only [Y, Set.mem_preimage, Set.mem_ofPred_eq, restrictN, edist_dist, Real.dist_eq,
      smul_eq_mul, ENNReal.ofReal_le_ofReal_iff (abs_nonneg _),
      Fin.sum_univ_eq_sum_range (fun i => h (ω i) ^ 2) n]
  have hev : ∀ᶠ n : ℕ in atTop,
      sampleLaw P n {x | ε ≤ |∑ i, Real.log (1 + (√(n : ℝ))⁻¹ * h (x i)) -
        ((√(n : ℝ))⁻¹ * ∑ i, h (x i) - (∫ y, h y ^ 2 ∂P) / 2)|} ≤
      sampleLaw P n {x | ε ≤ |(n : ℝ)⁻¹ * ∑ i, h (x i) ^ 2 - ∫ y, h y ^ 2 ∂P|} := by
    filter_upwards [eventually_gt_atTop 0,
      eventually_inv_sqrt_mul_lt (supNorm h) (by norm_num : (0 : ℝ) < 1 / 2),
      eventually_inv_sqrt_mul_lt (4 * supNorm h ^ 3) hε] with n hn0 hc1 hc2
    refine measure_mono fun x hx => ?_
    exact le_abs_of_remainder (lan_remainder_bound hh hn0 hc1.le x) (by linarith) hx
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Eventually.of_forall fun n => zero_le) hev
  exact hB.congr hBeq

theorem lan_score_clt (hh : BddScore P h) :
    TendstoInDistribution (fun (n : ℕ) (x : Fin n → ℝ) => (√(n : ℝ))⁻¹ * ∑ i, h (x i)) atTop id
      (fun n => sampleLaw P n) (gaussianReal 0 (∫ y, h y ^ 2 ∂P).toNNReal) := by
  have hm := hh.1
  obtain ⟨hmeas, hind, hid, -⟩ := iidSample_canonP P
  set X : ℕ → (ℕ → ℝ) → ℝ := fun k ω => h (ω k) with hX_def
  have hXind : iIndepFun X (canonP P) := hind.comp (fun _ => h) fun _ => hm
  have hXid : ∀ k, IdentDistrib (X k) (X 0) (canonP P) (canonP P) := fun k => (hid k).comp hm
  have hX2 : MemLp (X 0) 2 (canonP P) :=
    MemLp.of_bound (hm.comp (hmeas 0)).aestronglyMeasurable (supNorm h)
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact abs_le_supNorm hh _)
  have hint : ∀ f : ℝ → ℝ, Measurable f → ∫ ω, f (ω 0) ∂canonP P = ∫ y, f y ∂P := by
    intro f hf
    have := integral_map (μ := canonP P) (φ := fun ω : ℕ → ℝ => ω 0) (f := f)
      (measurable_pi_apply 0).aemeasurable hf.aestronglyMeasurable
    rw [map_coord_canonP] at this
    exact this.symm
  have hmean : (canonP P)[X 0] = 0 := (hint h hm).trans hh.2.2
  have hvar : Var[X 0; canonP P] = ∫ y, h y ^ 2 ∂P := by
    rw [variance_eq_sub hX2, hmean]
    simpa using hint (fun y => h y ^ 2) (hm.pow_const 2)
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (P' := gaussianReal 0 Var[X 0; canonP P].toNNReal) (Y := id) HasLaw.id hX2 hXind hXid
  rw [hvar, hmean] at hclt
  rw [← tendstoInDistribution_canon_iff P _ (fun n => by fun_prop)]
  refine hclt.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun _ => rfl)
  simp [X, restrictN, Fin.sum_univ_eq_sum_range (fun i => h (ω i)) n]

/-! ### Contiguity -/

theorem integrable_prod_comp {n : ℕ} {φ : ℝ → ℝ} (hφ : Integrable φ P) :
    Integrable (fun x : Fin n → ℝ => ∏ i, φ (x i)) (sampleLaw P n) := by
  unfold sampleLaw
  exact Integrable.fintype_prod (f := fun _ => φ) (μ := fun _ => P) fun _ => hφ

theorem integral_prod_comp {n : ℕ} (φ : ℝ → ℝ) :
    ∫ x, ∏ i, φ (x i) ∂sampleLaw P n = (∫ y, φ y ∂P) ^ n := by
  unfold sampleLaw
  rw [integral_fintype_prod_eq_pow φ, Fintype.card_fin]

theorem integral_density_sq (hh : BddScore P h) (t : ℝ) :
    ∫ y, (1 + t * h y) ^ 2 ∂P = 1 + t ^ 2 * ∫ y, h y ^ 2 ∂P := by
  have hi := integrable_score hh
  have hi2 := integrable_score_sq hh
  have e : (fun y => (1 + t * h y) ^ 2) = fun y => 1 + (2 * t) * h y + t ^ 2 * h y ^ 2 := by
    funext y; ring
  have i1 : Integrable (fun y => (2 * t) * h y) P := hi.const_mul _
  have i2 : Integrable (fun y => 1 + (2 * t) * h y) P := (integrable_const 1).add i1
  rw [e, integral_add i2 (hi2.const_mul _), integral_add (integrable_const 1) i1,
    integral_const_mul, integral_const_mul, hh.2.2]
  simp

theorem integral_density_inv_le (hh : BddScore P h) {t : ℝ} (ht : |t| * supNorm h ≤ 1 / 2) :
    ∫ y, (1 + t * h y)⁻¹ ∂P ≤ 1 + 2 * t ^ 2 * ∫ y, h y ^ 2 ∂P := by
  have hi := integrable_score hh
  have hi2 := integrable_score_sq hh
  have hinv : Integrable (fun y => (1 + t * h y)⁻¹) P :=
    integrable_of_abs_le (measurable_density hh t).inv 2 fun y => by
      have := (density_bounds hh ht y).1
      rw [abs_of_pos (inv_pos.2 (by linarith)), inv_eq_one_div, div_le_iff₀ (by linarith)]
      linarith
  have i1 : Integrable (fun y => (-t) * h y) P := hi.const_mul _
  have i2 : Integrable (fun y => 1 + (-t) * h y) P := (integrable_const 1).add i1
  have i3 : Integrable (fun y => (2 * t ^ 2) * h y ^ 2) P := hi2.const_mul _
  calc ∫ y, (1 + t * h y)⁻¹ ∂P ≤ ∫ y, (1 + (-t) * h y + (2 * t ^ 2) * h y ^ 2) ∂P := by
        refine integral_mono hinv (i2.add i3) fun y => ?_
        have hl := (density_bounds hh ht y).1
        obtain ⟨a1, a2⟩ := abs_le.1 (abs_mul_score_le hh ht y)
        rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
        nlinarith [mul_nonneg (sq_nonneg (t * h y)) (show 0 ≤ 1 + 2 * (t * h y) by linarith)]
    _ = 1 + 2 * t ^ 2 * ∫ y, h y ^ 2 ∂P := by
        rw [integral_add i2 i3, integral_add (integrable_const 1) i1, integral_const_mul,
          integral_const_mul, hh.2.2]
        simp

theorem withDensity_le_of_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {L : α → ℝ}
    (hL0 : ∀ x, 0 ≤ L x) (hL2 : Integrable (fun x => L x ^ 2) μ) {A : Set α}
    (hA : MeasurableSet A) {M : ℝ} (hM : 0 < M) :
    μ.withDensity (fun x => ENNReal.ofReal (L x)) A ≤
      ENNReal.ofReal M * μ A + ENNReal.ofReal ((∫ x, L x ^ 2 ∂μ) / M) := by
  rw [withDensity_apply _ hA, ← lintegral_indicator hA]
  calc ∫⁻ x, A.indicator (fun x => ENNReal.ofReal (L x)) x ∂μ
        ≤ ∫⁻ x, (ENNReal.ofReal M * A.indicator 1 x + ENNReal.ofReal (L x ^ 2 / M)) ∂μ := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ A
          · simp only [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
            rcases le_total (L x) M with hle | hle
            · exact le_add_right (ENNReal.ofReal_le_ofReal hle)
            · refine le_add_left (ENNReal.ofReal_le_ofReal ?_)
              rw [le_div_iff₀ hM, sq]
              exact mul_le_mul_of_nonneg_left hle (hL0 x)
          · simp [Set.indicator_of_notMem hx]
    _ = ENNReal.ofReal M * μ A + ENNReal.ofReal ((∫ x, L x ^ 2 ∂μ) / M) := by
          rw [lintegral_add_left ((measurable_one.indicator hA).const_mul _),
            lintegral_const_mul _ (measurable_one.indicator hA), lintegral_indicator_one hA,
            ← integral_div, ofReal_integral_eq_lintegral_ofReal (hL2.div_const M)
              (ae_of_all _ fun x => by positivity)]

theorem measure_le_of_inv {α : Type*} [MeasurableSpace α] {μ : Measure α} {L : α → ℝ}
    (hL0 : ∀ x, 0 < L x) (hLi : Integrable (fun x => (L x)⁻¹) μ) {A : Set α}
    (hA : MeasurableSet A) {M : ℝ} (hM : 0 < M) (hLm : Measurable L) :
    μ A ≤ ENNReal.ofReal M * μ.withDensity (fun x => ENNReal.ofReal (L x)) A +
      ENNReal.ofReal ((∫ x, (L x)⁻¹ ∂μ) / M) := by
  rw [← lintegral_indicator_one hA, withDensity_apply _ hA, ← lintegral_indicator hA]
  calc ∫⁻ x, A.indicator 1 x ∂μ
        ≤ ∫⁻ x, (ENNReal.ofReal M * A.indicator (fun x => ENNReal.ofReal (L x)) x +
          ENNReal.ofReal ((L x)⁻¹ / M)) ∂μ := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ A
          · simp only [Set.indicator_of_mem hx, Pi.one_apply]
            rw [← ENNReal.ofReal_mul hM.le, ← ENNReal.ofReal_one]
            have hLx := hL0 x
            rcases le_total 1 (M * L x) with hle | hle
            · exact le_add_right (ENNReal.ofReal_le_ofReal hle)
            · refine le_add_left (ENNReal.ofReal_le_ofReal ?_)
              rw [le_div_iff₀ hM, one_mul]
              calc M = M * L x * (L x)⁻¹ := by field_simp
                _ ≤ 1 * (L x)⁻¹ := mul_le_mul_of_nonneg_right hle (inv_nonneg.2 hLx.le)
                _ = (L x)⁻¹ := one_mul _
          · simp [Set.indicator_of_notMem hx]
    _ = _ := by
          rw [lintegral_add_left ((hLm.ennreal_ofReal.indicator hA).const_mul _),
            lintegral_const_mul _ (hLm.ennreal_ofReal.indicator hA),
            ← integral_div, ofReal_integral_eq_lintegral_ofReal (hLi.div_const M)
              (ae_of_all _ fun x => by have := hL0 x; positivity)]

theorem tendsto_zero_of_forall_le {a b : ℕ → ENNReal} (ha : Tendsto a atTop (𝓝 0)) {K : ℝ}
    (hb : ∀ M : ℝ, 0 < M → ∀ᶠ n in atTop, b n ≤ ENNReal.ofReal M * a n + ENNReal.ofReal (K / M)) :
    Tendsto b atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ, -, hδpos, hδε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have hδ : 0 < δ := ENNReal.ofReal_pos.1 hδpos
  set M := 2 * |K| / δ + 1 with hM_def
  have hM : 0 < M := by positivity
  have hKM : K / M ≤ δ / 2 := by
    rw [div_le_iff₀ hM]
    have : δ / 2 * M = |K| + δ / 2 := by rw [hM_def]; field_simp
    linarith [le_abs_self K]
  have hpos : (0 : ENNReal) < ENNReal.ofReal (δ / (2 * M)) :=
    ENNReal.ofReal_pos.2 (by positivity)
  filter_upwards [hb M hM, ENNReal.tendsto_nhds_zero.1 ha _ hpos] with n hn ha'
  calc b n ≤ ENNReal.ofReal M * a n + ENNReal.ofReal (K / M) := hn
    _ ≤ ENNReal.ofReal M * ENNReal.ofReal (δ / (2 * M)) + ENNReal.ofReal (δ / 2) := by
        gcongr
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_mul hM.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        field_simp
        ring
    _ ≤ ε := hδε.le

/-- **Local asymptotic normality**, mutual contiguity of `P_{n,h}ⁿ` and `Pⁿ`. -/
theorem contiguous (hh : BddScore P h) (A : ∀ n, Set (Fin n → ℝ))
    (hA : ∀ n, MeasurableSet (A n)) :
    Tendsto (fun n => sampleLaw P n (A n)) atTop (𝓝 0) ↔
      Tendsto (fun n => sampleLaw (pathLaw P h n) n (A n)) atTop (𝓝 0) := by
  have hQ : 0 ≤ ∫ y, h y ^ 2 ∂P := integral_nonneg fun y => sq_nonneg _
  have hc2 : ∀ n : ℕ, (√(n : ℝ))⁻¹ ^ 2 = (n : ℝ)⁻¹ := fun n => by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hLm : ∀ n : ℕ, Measurable fun x : Fin n → ℝ => ∏ i, (1 + (√(n : ℝ))⁻¹ * h (x i)) :=
    fun n => Finset.measurable_prod _ fun i _ =>
      (measurable_density hh _).comp (measurable_pi_apply i)
  constructor
  · intro hP
    refine tendsto_zero_of_forall_le hP (K := Real.exp (∫ y, h y ^ 2 ∂P)) fun M hM => ?_
    filter_upwards [eventually_good (supNorm h)] with n ⟨hn0, hn, hc⟩
    rw [sampleLaw_pathLaw hh hn]
    have hL2 : Integrable (fun x : Fin n → ℝ => (∏ i, (1 + (√(n : ℝ))⁻¹ * h (x i))) ^ 2)
        (sampleLaw P n) := by
      simp_rw [← Finset.prod_pow]
      exact integrable_prod_comp (integrable_of_abs_le ((measurable_density hh _).pow_const 2)
        (9 / 4) fun y => by
          obtain ⟨b1, b2⟩ := density_bounds hh hc y
          rw [abs_of_nonneg (by positivity)]
          nlinarith)
    refine (withDensity_le_of_sq (fun x => Finset.prod_nonneg fun i _ => by
      linarith [(density_bounds hh hc (x i)).1]) hL2 (hA n) hM).trans ?_
    gcongr
    simp_rw [← Finset.prod_pow]
    rw [integral_prod_comp (fun y => (1 + (√(n : ℝ))⁻¹ * h y) ^ 2), integral_density_sq hh,
      hc2 n, inv_mul_eq_div]
    exact one_add_div_pow_le_exp hn0 (by positivity)
  · intro hQn
    refine tendsto_zero_of_forall_le hQn (K := Real.exp (2 * ∫ y, h y ^ 2 ∂P)) fun M hM => ?_
    filter_upwards [eventually_good (supNorm h)] with n ⟨hn0, hn, hc⟩
    rw [sampleLaw_pathLaw hh hn]
    have hLi : Integrable (fun x : Fin n → ℝ => (∏ i, (1 + (√(n : ℝ))⁻¹ * h (x i)))⁻¹)
        (sampleLaw P n) := by
      simp_rw [← Finset.prod_inv_distrib]
      exact integrable_prod_comp (φ := fun y => (1 + (√(n : ℝ))⁻¹ * h y)⁻¹)
        (integrable_of_abs_le (f := fun y => (1 + (√(n : ℝ))⁻¹ * h y)⁻¹)
          (measurable_density hh _).inv 2 fun y => by
          show |(1 + (√(n : ℝ))⁻¹ * h y)⁻¹| ≤ 2
          have := (density_bounds hh hc y).1
          rw [abs_of_pos (inv_pos.2 (by linarith)), inv_eq_one_div, div_le_iff₀ (by linarith)]
          linarith)
    refine (measure_le_of_inv (fun x => Finset.prod_pos fun i _ => by
      linarith [(density_bounds hh hc (x i)).1]) hLi (hA n) hM (hLm n)).trans ?_
    gcongr
    simp_rw [← Finset.prod_inv_distrib]
    rw [integral_prod_comp (fun y => (1 + (√(n : ℝ))⁻¹ * h y)⁻¹)]
    calc (∫ y, (1 + (√(n : ℝ))⁻¹ * h y)⁻¹ ∂P) ^ n
          ≤ (1 + 2 * (√(n : ℝ))⁻¹ ^ 2 * ∫ y, h y ^ 2 ∂P) ^ n :=
            pow_le_pow_left₀ (integral_nonneg fun y => by
              have := (density_bounds hh hc y).1
              exact (inv_pos.2 (by linarith)).le) (integral_density_inv_le hh hc) n
      _ = (1 + (2 * ∫ y, h y ^ 2 ∂P) / n) ^ n := by rw [hc2 n]; ring
      _ ≤ Real.exp (2 * ∫ y, h y ^ 2 ∂P) := one_add_div_pow_le_exp hn0 (by positivity)

/-! ### Slutsky's lemma -/

set_option backward.isDefEq.respectTransparency.types false in
/-- Slutsky's lemma on varying sample spaces. -/
theorem asympLin_tendstoInDistribution_of_sub {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {E : Type*} [SeminormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X : ∀ n, Ω n → E} (Y : ∀ n, Ω n → E) (Z : Ω' → E)
    (hXZ : TendstoInDistribution X atTop Z μ μ')
    (hXY : ∀ ε > 0, Tendsto (fun n => μ n {ω | ε ≤ ‖Y n ω - X n ω‖}) atTop (𝓝 0))
    (hY : ∀ n, AEMeasurable (Y n) (μ n)) :
    TendstoInDistribution Y atTop Z μ μ' := by
  have hZ : AEMeasurable Z μ' := hXZ.aemeasurable_limit
  have hX : ∀ i, AEMeasurable (X i) (μ i) := hXZ.forall_aemeasurable
  rcases isEmpty_or_nonempty E with hE | hE
  · simp
  let x₀ : E := hE.some
  refine ⟨hY, hZ, ?_⟩
  suffices ∀ (F : E → ℝ) (hF_bounded : ∃ (C : ℝ), ∀ x y, dist (F x) (F y) ≤ C)
      (hF_lip : ∃ L, LipschitzWith L F),
      Tendsto (fun n ↦ ∫ ω, F ω ∂((μ n).map (Y n))) atTop (𝓝 (∫ ω, F ω ∂(μ'.map Z))) by
    rwa [tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro F ⟨M, hF_bounded⟩ ⟨L, hF_lip⟩
  have hF_cont : Continuous F := hF_lip.continuous
  obtain rfl | hL := eq_zero_or_pos L
  · simp only [LipschitzWith.zero_iff] at hF_lip
    specialize hF_lip x₀
    simp only [← hF_lip, integral_const, smul_eq_mul]
    simp
  simp_rw [Metric.tendsto_nhds, Real.dist_eq]
  suffices ∀ ε > 0, ∀ᶠ n in atTop, |∫ ω, F ω ∂((μ n).map (Y n)) - ∫ ω, F ω ∂(μ'.map Z)| < L * ε by
    intro ε hε
    convert! this (ε / L) (by positivity)
    field_simp
  intro ε hε
  have h_le n : |∫ ω, F ω ∂((μ n).map (Y n)) - ∫ ω, F ω ∂(μ'.map Z)|
      ≤ L * (ε / 2) + M * (μ n).real {ω | ε / 2 ≤ ‖Y n ω - X n ω‖}
        + |∫ ω, F ω ∂((μ n).map (X n)) - ∫ ω, F ω ∂(μ'.map Z)| := by
    have hXn := hX n
    have hYn := hY n
    refine (abs_sub_le (∫ ω, F ω ∂((μ n).map (Y n))) (∫ ω, F ω ∂((μ n).map (X n)))
      (∫ ω, F ω ∂(μ'.map Z))).trans ?_
    gcongr
    have h_int_Y : Integrable (fun x ↦ F (Y n x)) (μ n) := by
      refine Integrable.of_bound (by fun_prop) (‖F x₀‖ + M) (ae_of_all _ fun a ↦ ?_)
      specialize hF_bounded (Y n a) x₀
      rw [← sub_le_iff_le_add']
      exact (abs_sub_abs_le_abs_sub (F (Y n a)) (F x₀)).trans hF_bounded
    have h_int_X : Integrable (fun x ↦ F (X n x)) (μ n) := by
      refine Integrable.of_bound (by fun_prop) (‖F x₀‖ + M) (ae_of_all _ fun a ↦ ?_)
      specialize hF_bounded (X n a) x₀
      rw [← sub_le_iff_le_add']
      exact (abs_sub_abs_le_abs_sub (F (X n a)) (F x₀)).trans hF_bounded
    have h_int_sub : Integrable (fun a ↦ ‖F (Y n a) - F (X n a)‖) (μ n) := by
      rw [integrable_norm_iff (by fun_prop)]
      exact h_int_Y.sub h_int_X
    rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop),
      ← integral_sub h_int_Y h_int_X, ← Real.norm_eq_abs]
    calc ‖∫ a, F (Y n a) - F (X n a) ∂(μ n)‖
    _ ≤ ∫ a, ‖F (Y n a) - F (X n a)‖ ∂(μ n) := norm_integral_le_integral_norm _
    _ = ∫ a in {x | ‖Y n x - X n x‖ < ε / 2}, ‖F (Y n a) - F (X n a)‖ ∂(μ n)
        + ∫ a in {x | ε / 2 ≤ ‖Y n x - X n x‖}, ‖F (Y n a) - F (X n a)‖ ∂(μ n) := by
      symm
      simp_rw [← not_lt]
      refine integral_add_compl₀ ?_ h_int_sub
      exact nullMeasurableSet_lt (by fun_prop) (by fun_prop)
    _ ≤ ∫ a in {x | ‖Y n x - X n x‖ < ε / 2}, L * (ε / 2) ∂(μ n)
        + ∫ a in {x | ε / 2 ≤ ‖Y n x - X n x‖}, M ∂(μ n) := by
      gcongr ?_ + ?_
      · refine setIntegral_mono_on₀ h_int_sub.integrableOn integrableOn_const ?_ ?_
        · exact nullMeasurableSet_lt (by fun_prop) (by fun_prop)
        · exact fun x hx ↦ hF_lip.norm_sub_le_of_le hx.le
      · refine setIntegral_mono h_int_sub.integrableOn integrableOn_const fun a ↦ ?_
        rw [← dist_eq_norm]
        convert hF_bounded _ _
    _ = L * (ε / 2) * (μ n).real {x | ‖Y n x - X n x‖ < ε / 2}
        + M * (μ n).real {ω | ε / 2 ≤ ‖Y n ω - X n ω‖} := by
      simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter,
        smul_eq_mul]
      ring
    _ ≤ L * (ε / 2) + M * (μ n).real {ω | ε / 2 ≤ ‖Y n ω - X n ω‖} := by
      rw [mul_assoc]
      gcongr
      grw [measureReal_le_one, mul_one]
  have h_tendsto :
      Tendsto (fun n ↦ L * (ε / 2) + M * (μ n).real {ω | ε / 2 ≤ ‖Y n ω - X n ω‖}
        + |∫ ω, F ω ∂((μ n).map (X n)) - ∫ ω, F ω ∂(μ'.map Z)|) atTop (𝓝 (L * ε / 2)) := by
    suffices Tendsto (fun n ↦ L * (ε / 2) + M * (μ n).real {ω | ε / 2 ≤ ‖Y n ω - X n ω‖}
        + |∫ ω, F ω ∂((μ n).map (X n)) - ∫ ω, F ω ∂(μ'.map Z)|) atTop
          (𝓝 (L * ε / 2 + M * 0 + 0)) by
      simpa
    refine (Tendsto.add ?_ (Tendsto.const_mul _ ?_)).add ?_
    · rw [mul_div_assoc]
      exact tendsto_const_nhds
    · have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hXY (ε / 2) (by positivity))
      rw [ENNReal.toReal_zero] at this
      exact this
    · replace hXZ := hXZ.tendsto
      simp_rw [tendsto_iff_forall_lipschitz_integral_tendsto] at hXZ
      simpa [tendsto_iff_dist_tendsto_zero] using! hXZ F ⟨M, hF_bounded⟩ ⟨L, hF_lip⟩
  have h_lt : L * ε / 2 < L * ε := half_lt_self (by positivity)
  filter_upwards [h_tendsto.eventually_lt_const h_lt] with n hn using (h_le n).trans_lt hn

/-! ### Asymptotic normality of the experiments -/

section AsympNormal

open scoped RealInnerProductSpace

variable {k : ℕ} {hs : Fin k → ℝ → ℝ}

/-- A linear combination of scores is a score. -/
theorem bddScore_sum (hh : ∀ j, BddScore P (hs j)) (t : Fin k → ℝ) :
    BddScore P (fun y => ∑ j, t j * hs j y) := by
  refine ⟨Finset.measurable_sum _ fun j _ => measurable_const.mul (hh j).1,
    ⟨∑ j, |t j| * supNorm (hs j), fun y => ?_⟩, ?_⟩
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le_supNorm (hh j) y) (abs_nonneg _)
  · rw [integral_finsetSum _ fun j _ => (integrable_score (hh j)).const_mul (t j)]
    exact Finset.sum_eq_zero fun j _ => by rw [integral_const_mul, (hh j).2.2, mul_zero]

theorem integrable_score_mul (hh : ∀ j, BddScore P (hs j)) (i j : Fin k) :
    Integrable (fun y => hs i y * hs j y) P :=
  integrable_of_abs_le ((hh i).1.mul (hh j).1) (supNorm (hs i) * supNorm (hs j)) fun y => by
    rw [abs_mul]
    exact mul_le_mul (abs_le_supNorm (hh i) y) (abs_le_supNorm (hh j) y) (abs_nonneg _)
      (supNorm_nonneg (hh i))

/-- The quadratic form of the Gram matrix `(P h_i h_j)_{ij}`. -/
theorem gram_quad (hh : ∀ j, BddScore P (hs j)) (t : Fin k → ℝ) :
    dotProduct t (Matrix.mulVec (Matrix.of fun i j => ∫ y, hs i y * hs j y ∂P) t) =
      ∫ y, (∑ j, t j * hs j y) ^ 2 ∂P := by
  have e : ∀ y, (∑ j, t j * hs j y) ^ 2 = ∑ i, ∑ j, t i * t j * (hs i y * hs j y) := by
    intro y
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => (integrable_score_mul hh i j).const_mul _]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (integrable_score_mul hh i j).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  ring

theorem gram_posSemidef (hh : ∀ j, BddScore P (hs j)) :
    (Matrix.of fun i j => ∫ y, hs i y * hs j y ∂P).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.IsHermitian.ext fun i j => ?_) fun t => ?_
  · simp [mul_comm]
  · rw [star_trivial, gram_quad hh t]
    exact integral_nonneg fun y => sq_nonneg _

/-- The projections of the Gaussian law `N_k(0, (P h_i h_j)_{ij})`. -/
theorem map_inner_gram (hh : ∀ j, BddScore P (hs j)) (t : EuclideanSpace ℝ (Fin k)) :
    (multivariateGaussian 0 (Matrix.of fun i j => ∫ y, hs i y * hs j y ∂P)).map
        (fun v => ⟪v, t⟫) =
      gaussianReal 0 (∫ y, (∑ j, t j * hs j y) ^ 2 ∂P).toNNReal := by
  have hfun : (fun v : EuclideanSpace ℝ (Fin k) => ⟪v, t⟫) = innerSL ℝ t := by
    funext v
    rw [innerSL_apply_apply, real_inner_comm]
  rw [hfun, IsGaussian.map_eq_gaussianReal,
    ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id,
    integral_id_multivariateGaussian, map_zero]
  congr 2
  rw [show (⇑(innerSL ℝ t)) = fun u => ⟪t, u⟫ from funext fun u => innerSL_apply_apply ℝ t u,
    ← covarianceBilin_self IsGaussian.memLp_two_id,
    covarianceBilin_multivariateGaussian (gram_posSemidef hh), gram_quad hh]

theorem tendstoInDistribution_of_map_eq {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {E : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {X : ∀ n, Ω n → E}
    {ν : Measure E} [IsProbabilityMeasure ν] {Ω' : Type*} [MeasurableSpace Ω']
    {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {Z : Ω' → E}
    (h : TendstoInDistribution X atTop id μ ν) (hZ : AEMeasurable Z μ') (hν : μ'.map Z = ν) :
    TendstoInDistribution X atTop Z μ μ' := by
  refine ⟨h.forall_aemeasurable, hZ, ?_⟩
  have e : (⟨μ'.map Z, inferInstance⟩ : ProbabilityMeasure E) = ⟨ν.map id, inferInstance⟩ :=
    Subtype.ext (by simp [hν])
  rw [e]
  exact h.tendsto

/-- The multivariate central limit theorem for finitely many scores (Cramér–Wold). -/
theorem lan_joint_score_clt (hh : ∀ j, BddScore P (hs j)) :
    TendstoInDistribution (fun (n : ℕ) (x : Fin n → ℝ) =>
        (WithLp.toLp 2 fun j => (√(n : ℝ))⁻¹ * ∑ i, hs j (x i) : EuclideanSpace ℝ (Fin k)))
      atTop id (fun n => sampleLaw P n)
      (multivariateGaussian 0 (Matrix.of fun i j => ∫ y, hs i y * hs j y ∂P)) := by
  have hΦ : ∀ n, Measurable (fun x : Fin n → ℝ =>
      (WithLp.toLp 2 fun j => (√(n : ℝ))⁻¹ * ∑ i, hs j (x i) : EuclideanSpace ℝ (Fin k))) :=
    fun n => (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun j =>
      (Finset.measurable_sum _ fun i _ => (hh j).1.comp (measurable_pi_apply i)).const_mul _)
  rw [← tendstoInDistribution_canon_iff P _ hΦ]
  refine TendstoInDistribution.of_inner aemeasurable_id
    (fun n => ((hΦ n).comp (measurable_restrictN n)).aemeasurable) fun t => ?_
  have hg := bddScore_sum hh t.ofLp
  have hgm : ∀ n, Measurable (fun x : Fin n → ℝ =>
      (√(n : ℝ))⁻¹ * ∑ i, ∑ j, t.ofLp j * hs j (x i)) :=
    fun n => (Finset.measurable_sum _ fun i _ => hg.1.comp (measurable_pi_apply i)).const_mul _
  have hc := (tendstoInDistribution_canon_iff P _ hgm _).mpr (lan_score_clt hg)
  refine tendstoInDistribution_of_map_eq
    (hc.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun _ => rfl)) (by fun_prop)
    (map_inner_gram hh t)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- The log likelihood ratio of `P_{n,h}ⁿ` with respect to `Pⁿ` is `∑ log(1 + n^{-1/2} h(x_i))`
almost surely, once `n > ‖h‖_∞²`. -/
theorem log_rnDeriv_sampleLaw (hh : BddScore P h) {n : ℕ} (hn : supNorm h ^ 2 < n) :
    ∀ᵐ x ∂sampleLaw P n,
      Real.log ((sampleLaw (pathLaw P h n) n).rnDeriv (sampleLaw P n) x).toReal =
        ∑ i, Real.log (1 + (√(n : ℝ))⁻¹ * h (x i)) := by
  have hlt := abs_inv_sqrt_mul_lt hh hn
  have hpos : ∀ y, 0 < 1 + (√(n : ℝ))⁻¹ * h y := fun y => by
    have := (abs_mul_score_le hh le_rfl y).trans_lt hlt
    linarith [neg_abs_le ((√(n : ℝ))⁻¹ * h y)]
  rw [sampleLaw_pathLaw hh hn]
  filter_upwards [Measure.rnDeriv_withDensity (sampleLaw P n)
    (f := fun x : Fin n → ℝ => ENNReal.ofReal (∏ i, (1 + (√(n : ℝ))⁻¹ * h (x i))))
    (Finset.measurable_prod _ fun i _ =>
      (measurable_density hh _).comp (measurable_pi_apply i)).ennreal_ofReal] with x hx
  rw [hx, ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => (hpos _).le),
    Real.log_prod fun i _ => (hpos _).ne']

theorem norm_le_sum_abs (v : EuclideanSpace ℝ (Fin k)) : ‖v‖ ≤ ∑ j, |v j| := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun j _ => abs_nonneg _, ?_⟩
  simp only [Real.norm_eq_abs]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => abs_nonneg _

/-- **Local asymptotic normality**: the bounded-tilt experiments `(Pⁿ_{n,h} : h ∈ 𝓗)` are
asymptotically normal in the sense of van der Vaart and Wellner (2023, p. 559). -/
theorem lan_asympNormal (P : Measure ℝ) [IsProbabilityMeasure P] : AsympNormalTilts P := by
  intro k hs hh
  simp only [Set.mem_ofPred_eq] at hh
  refine asympLin_tendstoInDistribution_of_sub _ _ (lan_joint_score_clt hh) (fun ε hε => ?_)
    (fun n => ((PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun j =>
      (Real.measurable_log.comp (Measure.measurable_rnDeriv _ _).ennreal_toReal).add_const
        _)).aemeasurable)
  set δ := ε / (k + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  set D : ∀ n : ℕ, Fin k → (Fin n → ℝ) → ℝ := fun n j x =>
    Real.log ((sampleLaw (pathLaw P (hs j) n) n).rnDeriv (sampleLaw P n) x).toReal +
      (∫ y, hs j y ^ 2 ∂P) / 2 - (√(n : ℝ))⁻¹ * ∑ i, hs j (x i) with hD
  have hkδ : ∑ _j : Fin k, δ < ε := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hδ,
      ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun n => ∑ j, sampleLaw P n {x | δ ≤ |D n j x|}) ?_ (fun _ => zero_le) (fun n => ?_)
  · rw [show (0 : ENNReal) = ∑ _j : Fin k, 0 by simp]
    refine tendsto_finsetSum _ fun j _ => ?_
    refine (lan_expansion (hh j) hδ0).congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (supNorm (hs j) ^ 2)]
      with n hn
    refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [log_rnDeriv_sampleLaw (hh j) hn] with x hx
    simp only [hD, hx]
    rw [show ∑ i, Real.log (1 + (√(n : ℝ))⁻¹ * hs j (x i)) + (∫ y, hs j y ^ 2 ∂P) / 2 -
      (√(n : ℝ))⁻¹ * ∑ i, hs j (x i) = ∑ i, Real.log (1 + (√(n : ℝ))⁻¹ * hs j (x i)) -
      ((√(n : ℝ))⁻¹ * ∑ i, hs j (x i) - (∫ y, hs j y ^ 2 ∂P) / 2) by ring]
  · refine (measure_mono fun x hx => ?_).trans (measure_iUnion_fintype_le _ _)
    simp only [Set.mem_ofPred_eq] at hx
    by_contra hne
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hne
    have h1 := norm_le_sum_abs (k := k) (WithLp.toLp 2 fun j => D n j x)
    have h2 : ∑ j, |(WithLp.toLp 2 fun j => D n j x : EuclideanSpace ℝ (Fin k)) j| ≤
        ∑ _j : Fin k, δ := Finset.sum_le_sum fun j _ => by
      simpa using (hne j).le
    have h3 : (WithLp.toLp 2 fun j => D n j x : EuclideanSpace ℝ (Fin k)) =
        (WithLp.toLp 2 fun j =>
          Real.log ((sampleLaw (pathLaw P (hs j) n) n).rnDeriv (sampleLaw P n) x).toReal +
            (∫ y, hs j y ^ 2 ∂P) / 2 : EuclideanSpace ℝ (Fin k)) -
          WithLp.toLp 2 fun j => (√(n : ℝ))⁻¹ * ∑ i, hs j (x i) := by
      ext j
      simp [hD]
    rw [← h3] at hx
    linarith

end AsympNormal

end QuantileProcess.IntegratedQuantile
