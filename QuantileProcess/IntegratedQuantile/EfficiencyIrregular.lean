/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.ConvolutionTilt
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# No regular estimator with an unbounded derivative

Let `θ` be a real parameter with `(θ(P_{t,h}) - θ(P))/t → P[φh]` as `t → 0` for every `h ∈ 𝓗`,
where `φ ∈ L¹(P)`, `Pφ = 0` and `Pφ² = ∞`. Then no estimator sequence is regular at `P`
(`not_isRegular_of_not_memLp`). The convolution theorem on a one-dimensional tilt submodel is
`convolutionTilt1`.

Proof. If `T_n` is regular with limit `L`, then for every `h ∈ 𝓗` with `Ph² > 0` the
convolution theorem on the submodel `{P_{t, sh}}` (whose experiments are asymptotically normal,
`lan_asympNormal`) gives `L = N(0, σ_h²) ∗ W_h` with `σ_h² = (P[φh])²/Ph²`, so
`|L̂(s)| ≤ e^{-σ_h² s²/2}`. With `h_M = φ 1{|φ| ≤ M} - P[φ 1{|φ| ≤ M}]`,
`σ_{h_M}² ≥ P[φ² 1{|φ| ≤ M}] → ∞`, so `L̂(s) = 0` for `s ≠ 0`, contradicting continuity at `0`.
Along `P_{n, sh} = P_{s n^{-1/2}, h}` the derivative gives `√n (θ(P_{n,sh}) - θ(P)) → s P[φh]`.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core QuantileProcess.External

/-- `n^{-1/2} → 0` through nonzero values. -/
lemma tendsto_inv_sqrt_nhdsNE : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  · filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [mem_compl_iff, mem_singleton_iff, inv_eq_zero]
    exact Real.sqrt_ne_zero'.2 (by exact_mod_cast hn)

/-- A real derivative `P[φh]` of `(θ(P_{t,h}) - θ(P))/t` in the form of the definition. -/
lemma tendsto_tilt_of_kappa (P : Measure ℝ) (θ : Measure ℝ → ℝ) (φ : ℝ → ℝ)
    (hθ : ∀ h, BddScore P h → Tendsto (fun t => (θ (tilt P h t) - θ P) / t) (𝓝[≠] 0)
      (𝓝 (∫ x, φ x * h x ∂P)))
    {h : ℝ → ℝ} (hh : BddScore P h) :
    Tendsto (fun t : ℝ => t⁻¹ • (θ (tilt P h t) - θ P)) (𝓝[≠] 0) (𝓝 (∫ x, h x * φ x ∂P)) := by
  have := hθ h hh
  simp_rw [mul_comm (φ _)] at this
  exact this.congr fun t => by rw [smul_eq_mul, div_eq_inv_mul]

/-- Along `P_{n, sh}`, `√n (θ(P_{n,sh}) - θ(P)) → s P[φh]`. -/
lemma tendsto_sqrt_mul_kappa_pathLaw (P : Measure ℝ) [IsProbabilityMeasure P]
    (θ : Measure ℝ → ℝ) (φ : ℝ → ℝ)
    (hθ : ∀ h, BddScore P h → Tendsto (fun t => (θ (tilt P h t) - θ P) / t) (𝓝[≠] 0)
      (𝓝 (∫ x, φ x * h x ∂P)))
    {h : ℝ → ℝ} (hh : BddScore P h) (s : ℝ) :
    Tendsto (fun n : ℕ => √(n : ℝ) * (θ (pathLaw P (s • h) n) - θ P)) atTop
      (𝓝 (s * ∫ x, φ x * h x ∂P)) := by
  have hsh := hh.smul s
  have h1 := (hθ _ hsh).comp tendsto_inv_sqrt_nhdsNE
  have hint : ∫ x, φ x * (s • h) x ∂P = s * ∫ x, φ x * h x ∂P := by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← integral_const_mul]
    congr 1
    ext x
    ring
  rw [hint] at h1
  refine h1.congr' ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
    (supNorm (s • h) ^ 2)] with n hn
  simp only [Function.comp_apply]
  rw [pathLaw_eq_tilt hsh hn, div_inv_eq_mul, mul_comm]

/-- Regularity and the convolution theorem bound the characteristic function of the limit. -/
lemma norm_charFun_le_of_isRegular (P : Measure ℝ)
    [IsProbabilityMeasure P] (θ : Measure ℝ → ℝ) (φ : ℝ → ℝ)
    (hθ : ∀ h, BddScore P h → Tendsto (fun t => (θ (tilt P h t) - θ P) / t) (𝓝[≠] 0)
      (𝓝 (∫ x, φ x * h x ∂P)))
    (T : ∀ n, (Fin n → ℝ) → ℝ) (L : Measure ℝ) [IsProbabilityMeasure L]
    (hreg : IsRegular P θ T L) {h : ℝ → ℝ} (hh : BddScore P h) (hpos : 0 < ∫ x, h x ^ 2 ∂P)
    (s : ℝ) :
    ‖charFun L s‖ ≤
      Real.exp (-((∫ x, φ x * h x ∂P) ^ 2 / ∫ x, h x ^ 2 ∂P) * s ^ 2 / 2) := by
  obtain ⟨W, hW, hL⟩ := convolutionTilt1 P h hh hpos
    ((lan_asympNormal P).mono (by rintro _ ⟨s, rfl⟩; exact hh.smul s)) θ (∫ x, φ x * h x ∂P)
    (fun s => tendsto_sqrt_mul_kappa_pathLaw P θ φ hθ hh s) T hreg.1 L
    (fun s => hreg.2 _ (hh.smul s))
  have hv0 : 0 ≤ (∫ x, φ x * h x ∂P) ^ 2 / ∫ x, h x ^ 2 ∂P := by positivity
  rw [hL, charFun_conv, charFun_gaussianReal, norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (norm_charFun_le_one _)).trans (le_of_eq ?_)
  generalize (∫ x, φ x * h x ∂P) ^ 2 / ∫ x, h x ^ 2 ∂P = v at hv0 ⊢
  rw [Complex.norm_exp]
  congr 1
  simp [pow_two, max_eq_left hv0]
  ring

/-- The truncation `φ 1{|φ| ≤ M}`. -/
noncomputable def truncAbs (φ : ℝ → ℝ) (M : ℕ) (x : ℝ) : ℝ := if |φ x| ≤ M then φ x else 0

lemma measurable_truncAbs {φ : ℝ → ℝ} (hφm : Measurable φ) (M : ℕ) :
    Measurable (truncAbs φ M) :=
  Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hφm) measurable_const) hφm
    measurable_const

lemma abs_truncAbs_le (φ : ℝ → ℝ) (M : ℕ) (x : ℝ) : |truncAbs φ M x| ≤ M := by
  unfold truncAbs
  split_ifs with h
  · exact h
  · simp

lemma abs_truncAbs_le_abs (φ : ℝ → ℝ) (M : ℕ) (x : ℝ) : |truncAbs φ M x| ≤ |φ x| := by
  unfold truncAbs
  split_ifs with h
  · exact le_rfl
  · simp

lemma mul_truncAbs (φ : ℝ → ℝ) (M : ℕ) (x : ℝ) : φ x * truncAbs φ M x = truncAbs φ M x ^ 2 := by
  unfold truncAbs
  split_ifs with h <;> ring

lemma integrable_truncAbs {P : Measure ℝ} [IsProbabilityMeasure P] {φ : ℝ → ℝ}
    (hφm : Measurable φ) (M : ℕ) : Integrable (truncAbs φ M) P :=
  Integrable.of_bound (measurable_truncAbs hφm M).aestronglyMeasurable M
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact abs_truncAbs_le φ M x)

lemma integrable_truncAbs_sq {P : Measure ℝ} [IsProbabilityMeasure P] {φ : ℝ → ℝ}
    (hφm : Measurable φ) (M : ℕ) : Integrable (fun x => truncAbs φ M x ^ 2) P :=
  Integrable.of_bound ((measurable_truncAbs hφm M).pow_const 2).aestronglyMeasurable ((M : ℝ) ^ 2)
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncAbs_le φ M x) 2)

/-- If `Pφ² = ∞`, then `P[φ² 1{|φ| ≤ M}]` is unbounded. -/
lemma exists_integral_truncAbs_sq_gt {P : Measure ℝ} [IsProbabilityMeasure P] {φ : ℝ → ℝ}
    (hφm : Measurable φ) (hφ2 : ¬ MemLp φ 2 P) (K : ℝ) :
    ∃ M : ℕ, K < ∫ x, truncAbs φ M x ^ 2 ∂P := by
  by_contra hcon
  push Not at hcon
  apply hφ2
  rw [memLp_two_iff_integrable_sq hφm.aestronglyMeasurable]
  refine ⟨(hφm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => sq_nonneg (φ x))]
  have hlim : (fun x => ENNReal.ofReal (φ x ^ 2)) =
      fun x => ⨆ M : ℕ, ENNReal.ofReal (truncAbs φ M x ^ 2) := by
    ext x
    apply le_antisymm
    · obtain ⟨M, hM⟩ := exists_nat_ge |φ x|
      refine le_iSup_of_le M (le_of_eq ?_)
      simp [truncAbs, hM]
    · refine iSup_le fun M => ENNReal.ofReal_le_ofReal ?_
      unfold truncAbs
      split_ifs <;> simp [sq_nonneg]
  have hmono : Monotone fun (M : ℕ) (x : ℝ) => ENNReal.ofReal (truncAbs φ M x ^ 2) := by
    intro M N hMN x
    refine ENNReal.ofReal_le_ofReal ?_
    unfold truncAbs
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (h1.trans (by exact_mod_cast hMN)) h2
    · simp [sq_nonneg]
    · exact le_rfl
  rw [hlim, lintegral_iSup (fun M => ((measurable_truncAbs hφm M).pow_const 2).ennreal_ofReal)
    hmono]
  refine lt_of_le_of_lt (iSup_le fun M => ?_) (ENNReal.ofReal_lt_top (r := K))
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_truncAbs_sq hφm M)
    (ae_of_all _ fun x => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hcon M)

/-- If `Pφ² = ∞`, some `h ∈ 𝓗` with `Ph² > 0` has `(P[φh])²/Ph² ≥ K`. -/
lemma exists_bddScore_ratio_ge {P : Measure ℝ} [IsProbabilityMeasure P] {φ : ℝ → ℝ}
    (hφm : Measurable φ) (hφ1 : Integrable φ P) (hφ0 : ∫ x, φ x ∂P = 0) (hφ2 : ¬ MemLp φ 2 P)
    (K : ℝ) : ∃ h, BddScore P h ∧ 0 < ∫ x, h x ^ 2 ∂P ∧
      K ≤ (∫ x, φ x * h x ∂P) ^ 2 / ∫ x, h x ^ 2 ∂P := by
  set A := ∫ x, |φ x| ∂P
  obtain ⟨M, hM⟩ := exists_integral_truncAbs_sq_gt hφm hφ2 (max K (A ^ 2))
  set g := truncAbs φ M
  set q := ∫ x, g x ^ 2 ∂P
  set a := ∫ x, g x ∂P
  have hg := integrable_truncAbs (P := P) hφm M
  have hg2 := integrable_truncAbs_sq (P := P) hφm M
  have haA : |a| ≤ A :=
    (abs_integral_le_integral_abs).trans
      (integral_mono hg.abs hφ1.abs fun x => abs_truncAbs_le_abs φ M x)
  have hφh : ∫ x, φ x * (g x - a) ∂P = q := by
    have : (fun x => φ x * (g x - a)) = fun x => g x ^ 2 - a * φ x := by
      ext x
      have := mul_truncAbs φ M x
      linear_combination this
    rw [this, integral_sub hg2 (hφ1.const_mul a), integral_const_mul, hφ0, mul_zero, sub_zero]
  have hh2 : ∫ x, (g x - a) ^ 2 ∂P = q - a ^ 2 := by
    have : (fun x => (g x - a) ^ 2) = fun x => (g x ^ 2 - (2 * a) * g x) + a ^ 2 := by
      ext x
      ring
    have hgi : Integrable (fun x => g x ^ 2 - 2 * a * g x) P := hg2.sub (hg.const_mul _)
    rw [this, integral_add hgi (integrable_const _),
      integral_sub hg2 (hg.const_mul _), integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    ring
  have hqK : K < q := lt_of_le_of_lt (le_max_left _ _) hM
  have hqA : A ^ 2 < q := lt_of_le_of_lt (le_max_right _ _) hM
  have ha2 : a ^ 2 ≤ A ^ 2 := by
    rw [← sq_abs a]
    exact pow_le_pow_left₀ (abs_nonneg a) haA 2
  have hv : 0 < q - a ^ 2 := by linarith
  refine ⟨fun x => g x - a, ⟨(measurable_truncAbs hφm M).sub measurable_const,
    ⟨M + |a|, fun x => ?_⟩, ?_⟩, ?_, ?_⟩
  · have h1 := abs_le.1 (abs_truncAbs_le φ M x)
    have h2 := abs_le.1 (le_refl |a|)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [integral_sub hg (integrable_const a), integral_const]
    simp [a]
    exact sub_self _
  · rw [hh2]
    exact hv
  · rw [hφh, hh2, le_div_iff₀ hv]
    have hq0 : 0 ≤ q := (sq_nonneg A).trans hqA.le
    nlinarith [sq_nonneg a]

/-- **No regular estimator when the gradient is not square integrable.** -/
theorem not_isRegular_of_not_memLp (P : Measure ℝ)
    [IsProbabilityMeasure P] (θ : Measure ℝ → ℝ) (φ : ℝ → ℝ) (hφm : Measurable φ)
    (hφ1 : Integrable φ P) (hφ0 : ∫ x, φ x ∂P = 0) (hφ2 : ¬ MemLp φ 2 P)
    (hθ : ∀ h, BddScore P h → Tendsto (fun t => (θ (tilt P h t) - θ P) / t) (𝓝[≠] 0)
      (𝓝 (∫ x, φ x * h x ∂P)))
    (T : ∀ n, (Fin n → ℝ) → ℝ) (L : Measure ℝ) [IsProbabilityMeasure L] :
    ¬ IsRegular P θ T L := by
  intro hreg
  have hzero : ∀ s : ℝ, s ≠ 0 → charFun L s = 0 := by
    intro s hs
    have hs2 : 0 < s ^ 2 / 2 := by positivity
    have hbound : ∀ K : ℝ, ‖charFun L s‖ ≤ Real.exp (-(K * (s ^ 2 / 2))) := by
      intro K
      obtain ⟨h, hh, hpos, hK⟩ := exists_bddScore_ratio_ge hφm hφ1 hφ0 hφ2 K
      refine (norm_charFun_le_of_isRegular P θ φ hθ T L hreg hh hpos s).trans
        (Real.exp_le_exp.2 ?_)
      nlinarith [mul_le_mul_of_nonneg_right hK hs2.le]
    have hlim : Tendsto (fun K : ℝ => Real.exp (-(K * (s ^ 2 / 2)))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hs2))
    exact norm_le_zero_iff.1 (ge_of_tendsto' hlim hbound)
  have hext : charFun L = fun _ => 0 :=
    continuous_charFun.ext_on (dense_compl_singleton 0) continuous_const fun s hs => hzero s hs
  have h0 := congr_fun hext 0
  rw [charFun_zero] at h0
  simp at h0

end QuantileProcess.IntegratedQuantile
