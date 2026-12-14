/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.EfficiencyAL
import QuantileProcess.Core.Empirical.DonskerKS

/-!
# The integrated quantile at a single level

Let `α ∈ (0, 1)`, assume `E[X₋²] < ∞` and that `Q` is continuous at `α`, and put `q = Q(α)`. Then
`GL_n(α)` is an efficient estimator of `GL_P(α)` with influence function
`ψ_α(x) = x ∧ q - E[X₁ ∧ q]`, and the lower expected shortfall `GL_P(α)/α` is efficiently
estimated by `GL_n(α)/α` (`efficiency_level_reg`, `EfficiencyWReg`). No finite mean is assumed.
This file proves the inputs of the asymptotically linear criterion.

The tightness of `√n ‖F_n - F‖_∞` (`DonskerKS`) and Le Cam's third
lemma enter through their proofs `donskerKS` and `leCamThird`.

Proof, through `asympLin_regular_efficient` with `B = ℝ`. With
`D_ε = {x : |F(x) - α| ≤ ε}`, `λ(D_ε) ≤ Q(α + 2ε) - Q(α - ε) → 0`, and by the pathwise decomposition
`0 ≤ ρ(α; G, F) ≤ ‖G - F‖_∞ λ(D_{‖G - F‖_∞})`. (i): `G = F_n`, the linear term by
the linear part of the pathwise decomposition, and the remainder `√n ρ ≤ ‖𝓕_n‖_∞ λ(D_{‖F_n - F‖_∞}) → 0` in probability
by `donskerKS` (which also gives `‖F_n - F‖_∞ → 0` in probability, in place of the
Glivenko–Cantelli theorem). (ii): the central limit theorem. (iii): `F_t = F + t H_h`, the
linear term `t P[hψ_α]` by Fubini, the remainder `≤ |t| ‖h‖_∞ λ(D_{|t| ‖h‖_∞}) = o(t)`.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core QuantileProcess.External

/-! ### The remainder near a level -/

section Remainder

variable {F G : ℝ → ℝ} {α : ℝ}

/-- `Q(α + 2δ) - Q(α - δ)`, the bound on `λ(D_δ)`. -/
noncomputable def levelGap (F : ℝ → ℝ) (α δ : ℝ) : ℝ :=
  quantileFn F (α + 2 * δ) - quantileFn F (α - δ)

/-- `D_δ ⊆ [Q(α - δ), Q(α + 2δ)]`, hence `ρ(α; G, F) ≤ δ λ(D_δ) ≤ δ (Q(α + 2δ) - Q(α - δ))`
when `‖G - F‖_∞ ≤ δ`. -/
theorem remainder_le_levelGap (hF : IsCDF F)
    (hr : Integrable fun x => remainderKernel α (G x) (F x)) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ x, |G x - F x| ≤ δ) (h1 : 0 < α - δ) (h2 : α + 2 * δ < 1) :
    ∫ x, remainderKernel α (G x) (F x) ≤ δ * levelGap F α δ := by
  have hm1 : α - δ ∈ Ioo (0 : ℝ) 1 := ⟨h1, by linarith⟩
  have hm2 : α + 2 * δ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, h2⟩
  have hab : quantileFn F (α - δ) ≤ quantileFn F (α + 2 * δ) :=
    hF.monotoneOn_quantile hm1 hm2 (by linarith)
  set s := Icc (quantileFn F (α - δ)) (quantileFn F (α + 2 * δ)) with hs
  have hpt : ∀ x, remainderKernel α (G x) (F x) ≤ s.indicator (fun _ => δ) x := by
    intro x
    have hind : 0 ≤ s.indicator (fun _ => δ) x := Set.indicator_nonneg (fun _ _ => hδ0) x
    refine (remainderKernel_le _ _ _).trans ?_
    split_ifs with hx
    · rcases eq_or_lt_of_le hδ0 with h0 | h0
      · have : |G x - F x| = 0 := le_antisymm (h0 ▸ hδ x) (abs_nonneg _)
        rw [this]
        exact hind
      · have hx' : |α - F x| ≤ δ := by
          have := hδ x
          rw [abs_sub_comm] at hx
          linarith [abs_sub_comm (F x) α]
        rw [abs_le] at hx'
        have hxs : x ∈ s := by
          constructor
          · exact (hF.quantile_le_iff hm1).mpr (by linarith)
          · by_contra hc
            have := (hF.quantile_le_iff hm2).mp (not_le.mp hc).le
            linarith
        rw [Set.indicator_of_mem hxs]
        exact hδ x
    · exact hind
  calc ∫ x, remainderKernel α (G x) (F x) ≤ ∫ x, s.indicator (fun _ => δ) x :=
        integral_mono hr ((integrable_indicator_iff measurableSet_Icc).mpr
          (integrableOn_const measure_Icc_lt_top.ne)) hpt
    _ = δ * levelGap F α δ := by
        rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le hab,
          smul_eq_mul, mul_comm, levelGap]

theorem levelGap_nonneg (hF : IsCDF F) {δ : ℝ} (hδ0 : 0 ≤ δ) (h1 : 0 < α - δ)
    (h2 : α + 2 * δ < 1) : 0 ≤ levelGap F α δ :=
  sub_nonneg.mpr (hF.monotoneOn_quantile ⟨h1, by linarith⟩ ⟨by linarith, h2⟩ (by linarith))

/-- `λ(D_δ) → 0` as `δ → 0`, by continuity of `Q` at `α`. -/
theorem tendsto_levelGap (hQ : ContinuousAt (quantileFn F) α) :
    Tendsto (levelGap F α) (𝓝 0) (𝓝 0) := by
  have h1 : Tendsto (fun δ : ℝ => α + 2 * δ) (𝓝 0) (𝓝 α) :=
    Continuous.tendsto' (by fun_prop) 0 α (by simp)
  have h2 : Tendsto (fun δ : ℝ => α - δ) (𝓝 0) (𝓝 α) :=
    Continuous.tendsto' (by fun_prop) 0 α (by simp)
  have h := (hQ.tendsto.comp h1).sub (hQ.tendsto.comp h2)
  rw [sub_self] at h
  exact h

/-- For `c > 0` there is `η > 0` such that every `δ ∈ [0, η]` satisfies the conditions of
`remainder_le_levelGap` and `0 ≤ Q(α + 2δ) - Q(α - δ) < c`. -/
theorem exists_levelGap_small (hF : IsCDF F) (hα : α ∈ Ioo (0 : ℝ) 1)
    (hQ : ContinuousAt (quantileFn F) α) {c : ℝ} (hc : 0 < c) :
    ∃ η > 0, ∀ δ, 0 ≤ δ → δ ≤ η →
      0 < α - δ ∧ α + 2 * δ < 1 ∧ 0 ≤ levelGap F α δ ∧ levelGap F α δ < c := by
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.eventually_nhds_iff.mp
    ((tendsto_levelGap hQ).eventually (Metric.ball_mem_nhds (0 : ℝ) hc))
  refine ⟨min (ε₀ / 2) (min (α / 2) ((1 - α) / 4)), by
    have := hα.1; have := hα.2; positivity, fun δ hδ0 hδ => ?_⟩
  have hδ1 := hδ.trans (min_le_left _ _)
  have hδ2 := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ3 := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h1 : 0 < α - δ := by linarith [hα.1]
  have h2 : α + 2 * δ < 1 := by linarith [hα.2]
  have hb := hball (y := δ) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ0]; linarith)
  rw [Real.dist_eq, sub_zero] at hb
  exact ⟨h1, h2, levelGap_nonneg hF hδ0 h1 h2, (le_abs_self _).trans_lt hb⟩

/-- The pathwise decomposition at the level `α`, with the bound on the remainder. -/
theorem decomp_level (hF : IsCDF F) (hG : IsCDF G) (hFl : IntegrableOn F (Iic 0))
    (hGl : IntegrableOn G (Iic 0)) (hα : α ∈ Ioo (0 : ℝ) 1) :
    ∃ ρ, 0 ≤ ρ ∧ (∀ δ, 0 ≤ δ → (∀ x, |G x - F x| ≤ δ) → 0 < α - δ → α + 2 * δ < 1 →
      ρ ≤ δ * levelGap F α δ) ∧
      intQuantileFn G α - intQuantileFn F α =
        -(∫ x, (G x - F x) * (if F x < α then 1 else 0)) + ρ := by
  obtain ⟨-, -, -, hr, heq⟩ := pathwise_decomposition hF hG hFl hGl hα
  exact ⟨_, integral_nonneg fun x => remainderKernel_nonneg _ _ _,
    fun δ hδ0 hδ h1 h2 => remainder_le_levelGap hF hr hδ0 hδ h1 h2, heq⟩

end Remainder

/-! ### (i): the empirical cdf -/

section Sample

variable (P : Measure ℝ) [IsProbabilityMeasure P]

theorem level_empCdf_finSeq_eq {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    ∑ j, (n : ℝ)⁻¹ * (if x j ≤ t then 1 else 0) = empCdf (finSeq x) n t := by
  rw [empCdf, Finset.mul_sum,
    ← Fin.sum_univ_eq_sum_range (fun i => (n : ℝ)⁻¹ * if finSeq x i ≤ t then (1 : ℝ) else 0) n]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [finSeq, j.isLt]

/-- The sample decomposition: `√n (T_n - θ(P)) - n^{-1/2} ∑ ψ_α(x_i) = √n ρ(α; F_n, F)`. -/
theorem sample_level_decomp (hneg : Integrable (fun y : ℝ => max (-y) 0) P) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ∃ ρ, 0 ≤ ρ ∧ (∀ δ, 0 ≤ δ → (∀ t, |empCdf (finSeq x) n t - cdf P t| ≤ δ) →
      0 < α - δ → α + 2 * δ < 1 → ρ ≤ δ * levelGap (cdf P) α δ) ∧
      √(n : ℝ) * (intQuantileFn (empCdf (finSeq x) n) α - intQuantileFn (cdf P) α) -
        (√(n : ℝ))⁻¹ * ∑ i, (min (x i) (quantileFn (cdf P) α) -
          ∫ y, min y (quantileFn (cdf P) α) ∂P) = √(n : ℝ) * ρ := by
  have hF := isCDF_cdf (P)
  have hG := isCDF_empCdf (finSeq x) hn
  obtain ⟨ρ, hρ0, hρ, heq⟩ := decomp_level hF hG
    (integrableOn_cdf_Iic hneg 0) (integrableOn_empCdf_Iic _ n 0) hα
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hw1 : ∑ _j : Fin n, (n : ℝ)⁻¹ = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hn'
  obtain ⟨-, hlin⟩ := neg_integral_finiteCdf_sub (μ := P) hneg
    (fun _ => (n : ℝ)⁻¹) x hw1 hα
  simp only [level_empCdf_finSeq_eq] at hlin
  refine ⟨ρ, hρ0, hρ, ?_⟩
  have hpsi : ∀ j, psiL P (x j) α =
      min (x j) (quantileFn (cdf P) α) - ∫ y, min y (quantileFn (cdf P) α) ∂P :=
    fun j => psiL_of_mem hα
  rw [heq, hlin]
  simp only [hpsi, ← Finset.mul_sum]
  have hsq : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hn)
  have hs : (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  rw [hs]
  field_simp
  ring

/-- `T_n` is measurable (it is continuous in the sample). -/
theorem level_measurable_estimator (n : ℕ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    Measurable fun x : Fin n → ℝ => intQuantileFn (empCdf (finSeq x) n) α := by
  have hfin : Continuous fun x : Fin n → ℝ => finSeq x := continuous_pi fun i => by
    by_cases hi : i < n
    · simp only [finSeq, hi, dite_true]
      exact continuous_apply _
    · simp only [finSeq, hi, dite_false]
      exact continuous_const
  have hc : Continuous fun x : Fin n → ℝ => empIntQuantileC (finSeq x) n ⟨α, hα⟩ :=
    (continuous_eval_const _).comp ((continuous_empIntQuantileC n).comp hfin)
  exact hc.measurable

/-- **(i)**: the remainder `√n ρ(α; F_n, F)` tends to `0` in probability. -/
theorem level_remainder_tendsto (h2 : LeftSecondMoment P) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hQα : ContinuousAt (quantileFn (cdf P)) α) :
    ∀ ε > 0, Tendsto (fun n : ℕ => sampleLaw P n {x | ε ≤
      |√(n : ℝ) * (intQuantileFn (empCdf (finSeq x) n) α - intQuantileFn (cdf P) α) -
        (√(n : ℝ))⁻¹ * ∑ i, (min (x i) (quantileFn (cdf P) α) -
          ∫ y, min y (quantileFn (cdf P) α) ∂P)|}) atTop (𝓝 0) := by
  intro ε hε
  have hneg : Integrable (fun y : ℝ => max (-y) 0) P := h2.integrable one_le_two
  have hF := isCDF_cdf (P)
  rw [ENNReal.tendsto_atTop_zero]
  intro e he
  obtain ⟨e', he'0, he'⟩ : ∃ e' : ℝ, 0 < e' ∧ ENNReal.ofReal e' ≤ e := by
    by_cases ht : e = ⊤
    · exact ⟨1, one_pos, ht ▸ le_top⟩
    · exact ⟨e.toReal, ENNReal.toReal_pos he.ne' ht, (ENNReal.ofReal_toReal ht).le⟩
  obtain ⟨M, hM⟩ := donskerKS P e' he'0
  set M₀ := max M 0 with hM₀
  have hM₀0 : 0 ≤ M₀ := le_max_right _ _
  obtain ⟨η, hη0, hη⟩ := exists_levelGap_small hF hα hQα (c := ε / (M₀ + 1)) (by positivity)
  have hsqrt : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hsqrt.eventually_ge_atTop (M₀ / η)).and (eventually_gt_atTop 0))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hnη, hn0⟩ := hN n hn
  refine le_trans (measure_mono fun x hx => ?_) ((hM n).trans he')
  simp only [mem_ofPred_eq] at hx ⊢
  by_contra hcon
  push Not at hcon
  have hG := isCDF_empCdf (finSeq x) hn0
  have hbdd : BddAbove (range fun t => |empCdf (finSeq x) n t - cdf P t|) :=
    ⟨1, by
      rintro _ ⟨t, rfl⟩
      exact abs_sub_le_iff.mpr ⟨by linarith [hG.le_one t, hF.nonneg t],
        by linarith [hF.le_one t, hG.nonneg t]⟩⟩
  set δ := ⨆ t, |empCdf (finSeq x) n t - cdf P t| with hδ
  have hδt : ∀ t, |empCdf (finSeq x) n t - cdf P t| ≤ δ := fun t => le_ciSup hbdd t
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδt 0)
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn0)
  have hM' : √(n : ℝ) * δ ≤ M₀ := hcon.trans (le_max_left _ _)
  have hδη : δ ≤ η := by
    rw [div_le_iff₀ hη0] at hnη
    exact le_of_mul_le_mul_left (hM'.trans (by linarith)) hsn
  obtain ⟨h1, h2', hg0, hgc⟩ := hη δ hδ0 hδη
  obtain ⟨ρ, hρ0, hρ, heq⟩ := sample_level_decomp P hneg hα hn0 x
  rw [heq, abs_of_nonneg (mul_nonneg hsn.le hρ0)] at hx
  have hb := hρ δ hδ0 hδt h1 h2'
  have hA : √(n : ℝ) * ρ ≤ (√(n : ℝ) * δ) * levelGap (cdf P) α δ := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hb hsn.le
  have hB : (√(n : ℝ) * δ) * levelGap (cdf P) α δ ≤ M₀ * levelGap (cdf P) α δ :=
    mul_le_mul_of_nonneg_right hM' hg0
  have hC : M₀ * levelGap (cdf P) α δ ≤ M₀ * (ε / (M₀ + 1)) :=
    mul_le_mul_of_nonneg_left hgc.le hM₀0
  have hD : M₀ * (ε / (M₀ + 1)) < ε := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

end Sample

/-! ### (ii): the central limit theorem -/

/-- The central limit theorem for `n^{-1/2} ∑ ψ(x_i)` under `Pⁿ`, through the canonical
sequence. -/
theorem level_clt_sample (P : Measure ℝ) [IsProbabilityMeasure P] (ψ : ℝ → ℝ) (hψm : Measurable ψ)
    (hψ2 : MemLp ψ 2 P) (hψ0 : ∫ x, ψ x ∂P = 0) :
    TendstoInDistribution (fun (n : ℕ) (x : Fin n → ℝ) => (√(n : ℝ))⁻¹ * ∑ i, ψ (x i))
      atTop id (fun n => sampleLaw P n)
      (gaussianReal 0 (Var[fun ω : ℕ → ℝ => ψ (ω 0); canonP P]).toNNReal) := by
  obtain ⟨hmeas, hind, hid, -⟩ := iidSample_canonP P
  have hX0 : MemLp (fun ω : ℕ → ℝ => ψ (ω 0)) 2 (canonP P) := by
    have h := hψ2
    rw [← map_coord_canonP P 0] at h
    exact h.comp_of_map (hmeas 0).aemeasurable
  have hind' : iIndepFun (fun k (ω : ℕ → ℝ) => ψ (ω k)) (canonP P) :=
    hind.comp (fun _ => ψ) (fun _ => hψm)
  have hid' : ∀ k, IdentDistrib (fun ω : ℕ → ℝ => ψ (ω k)) (fun ω => ψ (ω 0))
      (canonP P) (canonP P) := fun k => (hid k).comp hψm
  have hY : HasLaw (id : ℝ → ℝ)
      (gaussianReal 0 (Var[fun ω : ℕ → ℝ => ψ (ω 0); canonP P]).toNNReal)
      (gaussianReal 0 (Var[fun ω : ℕ → ℝ => ψ (ω 0); canonP P]).toNNReal) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have h := tendstoInDistribution_inv_sqrt_mul_sum_sub (X := fun k (ω : ℕ → ℝ) => ψ (ω k))
    hY hX0 hind' hid'
  have hmean : ∫ ω, ψ (ω 0) ∂(canonP P) = 0 := by
    rw [← integral_map (hmeas 0).aemeasurable hψm.aestronglyMeasurable, map_coord_canonP, hψ0]
  have heq : (fun (n : ℕ) (ω : ℕ → ℝ) => (√(n : ℝ))⁻¹ *
      (∑ k ∈ Finset.range n, ψ (ω k) - n * ∫ ω, ψ (ω 0) ∂(canonP P))) =
      fun n ω => (fun (n : ℕ) (x : Fin n → ℝ) => (√(n : ℝ))⁻¹ * ∑ i, ψ (x i)) n
        (restrictN n ω) := by
    funext n ω
    rw [hmean, mul_zero, sub_zero]
    simp only [restrictN]
    rw [Fin.sum_univ_eq_sum_range (fun k => ψ (ω k)) n]
  rw [heq] at h
  exact (tendstoInDistribution_canon_iff P _ (fun n => by fun_prop) _).mp h

/-! ### (iii): bounded tilts -/

section Tilt

variable {P : Measure ℝ} [IsProbabilityMeasure P] {h : ℝ → ℝ}

omit [IsProbabilityMeasure P] in
theorem level_tilt_density_bounds (hh : BddScore P h) {t : ℝ} (ht : |t| * supNorm h < 1) (y : ℝ) :
    0 ≤ 1 + t * h y ∧ 1 + t * h y ≤ 2 := by
  have h1 : |t * h y| ≤ |t| * supNorm h := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le_supNorm hh y) (abs_nonneg t)
  have h2 := abs_le.mp (h1.trans ht.le)
  constructor <;> linarith [h2.1, h2.2]

omit [IsProbabilityMeasure P] in
theorem level_integral_tilt (hh : BddScore P h) {t : ℝ} (ht : |t| * supNorm h < 1) (g : ℝ → ℝ) :
    ∫ y, g y ∂tilt P h t = ∫ y, (1 + t * h y) * g y ∂P := by
  rw [tilt, integral_withDensity_eq_integral_toReal_smul (Core.measurable_tilt_density hh t)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [ENNReal.toReal_ofReal (level_tilt_density_bounds hh ht y).1, smul_eq_mul]

theorem level_abs_indicator_one_le (s : Set ℝ) (y : ℝ) : |s.indicator (1 : ℝ → ℝ) y| ≤ 1 := by
  by_cases hy : y ∈ s <;> simp [hy]

/-- `F_t - F = t H_h` with `|H_h| ≤ ‖h‖_∞`. -/
theorem level_abs_cdf_tilt_sub_le (hh : BddScore P h) {t : ℝ} (ht : |t| * supNorm h < 1) (x : ℝ) :
    |cdf (tilt P h t) x - cdf P x| ≤ |t| * supNorm h := by
  have := isProbabilityMeasure_tilt hh ht
  have e : ∀ R : Measure ℝ, [IsProbabilityMeasure R] →
      cdf R x = ∫ y, (Iic x).indicator 1 y ∂R := fun R _ => by
    rw [cdf_eq_real]
    exact (integral_indicator_one measurableSet_Iic).symm
  have hI : Integrable ((Iic x).indicator (1 : ℝ → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have hHI : Integrable (fun y => h y * (Iic x).indicator 1 y) P :=
    hI.bdd_mul hh.1.aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact abs_le_supNorm hh y)
  have hfun : (fun y => (1 + t * h y) * (Iic x).indicator 1 y) =
      fun y => (Iic x).indicator 1 y + t * (h y * (Iic x).indicator 1 y) := by
    funext y; ring
  rw [e, e, level_integral_tilt hh ht, hfun, integral_add hI (hHI.const_mul t), integral_const_mul,
    add_sub_cancel_left, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
  have hb := MeasureTheory.norm_integral_le_of_norm_le_const (μ := P)
    (f := fun y => h y * (Iic x).indicator 1 y) (C := supNorm h) (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_mul]
      calc |h y| * |(Iic x).indicator 1 y| ≤ supNorm h * 1 :=
            mul_le_mul (abs_le_supNorm hh y) (level_abs_indicator_one_le _ y) (abs_nonneg _)
              (supNorm_nonneg hh)
        _ = supNorm h := mul_one _)
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at hb

/-- The linear term along the tilt: `∫ (F_t - F) 1{F < α} = t P[h (q - X)₊]`. -/
theorem level_tilt_linear (hh : BddScore P h) {t : ℝ} (ht : |t| * supNorm h < 1)
    (hneg : Integrable (fun y : ℝ => max (-y) 0) P) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    ∫ x, (cdf (tilt P h t) x - cdf P x) * (if cdf P x < α then 1 else 0) =
      t * ∫ y, h y * max (quantileFn (cdf P) α - y) 0 ∂P := by
  have := isProbabilityMeasure_tilt hh ht
  set q := quantileFn (cdf P) α with hq
  have hnegR : Integrable (fun y : ℝ => max (-y) 0) (tilt P h t) := Core.integrable_tilt hh ht hneg
  have hGC := qGalois_cdf (μ := P)
  have hx : ∀ x, cdf P x < α ↔ x < q := fun x => by
    rw [← not_le, ← not_le, hGC α hα x]
  have hfun : (fun x => (cdf (tilt P h t) x - cdf P x) *
      (if cdf P x < α then (1 : ℝ) else 0)) =
      (Iio q).indicator fun x => cdf (tilt P h t) x - cdf P x := by
    funext x
    by_cases hxq : x < q
    · rw [Set.indicator_of_mem (show x ∈ Iio q from hxq)]
      simp only [(hx x).mpr hxq, ↓reduceIte, mul_one]
    · rw [Set.indicator_of_notMem (show x ∉ Iio q from hxq)]
      simp only [mt (hx x).mp hxq, ↓reduceIte, mul_zero]
  have hZ : Integrable (fun y : ℝ => max (q - y) 0) P :=
    (integral_min_eq (μ := P) hneg q).2.1
  have hHZ : Integrable (fun y => h y * max (q - y) 0) P :=
    hZ.bdd_mul hh.1.aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact abs_le_supNorm hh y)
  rw [hfun, integral_indicator measurableSet_Iio, ← integral_Iic_eq_integral_Iio,
    integral_sub (integrableOn_cdf_Iic hnegR q)
      (integrableOn_cdf_Iic hneg q),
    integral_Iic_cdf_eq hnegR, integral_Iic_cdf_eq hneg,
    level_integral_tilt hh ht]
  have hfun2 : (fun y : ℝ => (1 + t * h y) * max (q - y) 0) =
      fun y => max (q - y) 0 + t * (h y * max (q - y) 0) := by
    funext y; ring
  rw [hfun2, integral_add hZ (hHZ.const_mul t), integral_const_mul]
  ring

/-- `P[h ψ_α] = -P[h (q - X)₊]` for `h ∈ 𝓗`, with `ψ_α = X ∧ q - E (X ∧ q)`. -/
theorem level_deriv_eq (hneg : Integrable (fun y : ℝ => max (-y) 0) P) (hh : BddScore P h)
    (q : ℝ) :
    ∫ x, h x * (min x q - ∫ y, min y q ∂P) ∂P = -∫ y, h y * max (q - y) 0 ∂P := by
  have hZ : Integrable (fun y : ℝ => max (q - y) 0) P :=
    (integral_min_eq (μ := P) hneg q).2.1
  have hHZ : Integrable (fun y => h y * max (q - y) 0) P :=
    hZ.bdd_mul hh.1.aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact abs_le_supNorm hh y)
  have hfun : (fun x => h x * (min x q - ∫ y, min y q ∂P)) =
      fun x => (q - ∫ y, min y q ∂P) * h x - h x * max (q - x) 0 := by
    funext x
    rw [min_comm, min_eq_sub_max]
    ring
  rw [hfun, integral_sub ((integrable_score hh).const_mul _) hHZ, integral_const_mul, hh.2.2,
    mul_zero, zero_sub]

/-- The derivative of `GL(α)` along the tilt paths as `t ↓ 0`. -/
theorem level_tilt_tendsto_pos (hneg : Integrable (fun y : ℝ => max (-y) 0) P) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hQα : ContinuousAt (quantileFn (cdf P)) α)
    (hh : BddScore P h) :
    Tendsto (fun t : ℝ => t⁻¹ • (intQuantileFn (cdf (tilt P h t)) α - intQuantileFn (cdf P) α))
      (𝓝[>] 0) (𝓝 (∫ x, h x * (min x (quantileFn (cdf P) α) -
        ∫ y, min y (quantileFn (cdf P) α) ∂P) ∂P)) := by
  set q := quantileFn (cdf P) α with hq
  set s := supNorm h with hs
  set L := ∫ y, h y * max (q - y) 0 ∂P with hL
  have hF := isCDF_cdf (P)
  have hs0 : 0 ≤ s := supNorm_nonneg hh
  rw [level_deriv_eq hneg hh q]
  have hδ : Tendsto (fun t : ℝ => t * s) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).mul_const s
  have hbound : Tendsto (fun t : ℝ => s * levelGap (cdf P) α (t * s)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_levelGap hQα).comp hδ).const_mul s
  obtain ⟨η, hη0, hη⟩ := exists_levelGap_small hF hα hQα one_pos
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ hbound
  filter_upwards [hδ.eventually (Iic_mem_nhds hη0), self_mem_nhdsWithin] with t hnη ht0
  have ht0 : 0 < t := ht0
  have hts0 : 0 ≤ t * s := mul_nonneg ht0.le hs0
  obtain ⟨h1, h2, -, -⟩ := hη (t * s) hts0 hnη
  have ht : |t| * s < 1 := by rw [abs_of_pos ht0]; linarith [hα.2]
  have := isProbabilityMeasure_tilt hh ht
  have hG := isCDF_cdf (tilt P h t)
  obtain ⟨ρ, hρ0, hρ, heq⟩ := decomp_level hF hG
    (integrableOn_cdf_Iic hneg 0)
    (integrableOn_cdf_Iic (Core.integrable_tilt hh ht hneg) 0) hα
  have hb := hρ (t * s) hts0 (fun x => by
    have := level_abs_cdf_tilt_sub_le hh ht x
    rwa [abs_of_pos ht0] at this) h1 h2
  rw [heq, level_tilt_linear hh ht hneg hα]
  have e : t⁻¹ • (-(t * L) + ρ) - -L = t⁻¹ * ρ := by
    rw [smul_eq_mul]
    field_simp
    ring
  rw [e, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.2 ht0.le) hρ0)]
  calc t⁻¹ * ρ ≤ t⁻¹ * (t * s * levelGap (cdf P) α (t * s)) :=
        mul_le_mul_of_nonneg_left hb (inv_nonneg.2 ht0.le)
    _ = s * levelGap (cdf P) α (t * s) := by field_simp

/-- **(iii)**: `(GL_{P_{t,h}}(α) - GL_P(α))/t → P[h ψ_α]` as `t → 0`. -/
theorem level_tilt_tendsto (hneg : Integrable (fun y : ℝ => max (-y) 0) P) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hQα : ContinuousAt (quantileFn (cdf P)) α)
    (hh : BddScore P h) :
    Tendsto (fun t : ℝ => t⁻¹ • (intQuantileFn (cdf (tilt P h t)) α - intQuantileFn (cdf P) α))
      (𝓝[≠] 0) (𝓝 (∫ x, h x * (min x (quantileFn (cdf P) α) -
        ∫ y, min y (quantileFn (cdf P) α) ∂P) ∂P)) :=
  tendsto_tiltPaths_of_pos (θ := fun R => intQuantileFn (cdf R) α)
    (θdot := fun g => ∫ x, g x * (min x (quantileFn (cdf P) α) -
      ∫ y, min y (quantileFn (cdf P) α) ∂P) ∂P)
    (fun g _ => by simp only [Pi.smul_apply, smul_eq_mul, neg_mul, integral_neg, one_mul])
    (fun g hg => level_tilt_tendsto_pos hneg hα hQα hg) hh

end Tilt

end QuantileProcess.IntegratedQuantile
