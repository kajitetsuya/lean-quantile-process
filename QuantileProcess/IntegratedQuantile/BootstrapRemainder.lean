/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.Core.Bootstrap.Mean
import QuantileProcess.IntegratedQuantile.TailsRemainder
import QuantileProcess.IntegratedQuantile.TailsKMoment

/-!
# The bootstrap remainder

`bootMean n f = (nⁿ)⁻¹ ∑_I f(I)` (Core) is the expectation over Efron's resample given the data.

* `bootMean_sq_empCdf`: given the data, `n F_n^*(t)` is binomial with parameters `n` and
  `F_n(t)`, so `E*[(F_n^*(t) - F_n(t))²] = F_n(t)(1 - F_n(t))/n`.
* `integral_bootMean_sq`: `E[(F_n^*(t) - F(t))²] = (2 - 1/n) F(t)(1 - F(t))/n`.
* `tendsto_bootMean_remainder`: under `E[K(X₁)²] < ∞`, the bootstrap remainder
  `‖ρ_n^{F_n^*}‖_{L¹} = (√n/2) ∫ (F_n^* - F)²` tends to `0` in probability under the joint law of
  the data and the resample: `E[P*(‖ρ_n^{F_n^*}‖ > ε)] → 0`. (For `F_n` itself this is
  `remainder_tendstoInMeasure_of_C3`.)

Proof of the last: split `(√n/2) ∫ (F_n^* - F)²` at `0` and `t_n = n^{3/2}`; the expectations of
the first two parts are at most `n^{-1/2} E[X₋]` and `K(t_n) t_n^{-1/3}`, by the second-moment
formula; on `{max_i X_i ≤ t_n}` the third part is `½ t_n^{1/3} ∫_{t_n}^∞ F̄² → 0`; and
`P(max_i X_i > t_n) ≤ t_n^{2/3} F̄(t_n) → 0`, using the tail lemma for `E[K(X₊)²] < ∞`
(`IsCDF.tendsto_of_integrableOn_intSurvivalFn_sq`).
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal


/-- The resampled empirical cdf as a sum over `Fin n`. -/
theorem empCdf_resample (x : ℕ → ℝ) (n : ℕ) (I : Fin n → Fin n) (t : ℝ) :
    empCdf (resample x n I) n t = (n : ℝ)⁻¹ * ∑ j : Fin n, if x (I j) ≤ t then 1 else 0 := by
  rw [empCdf, Finset.sum_range]
  simp [resample]

/-- `E*[(F_n^*(t) - c)²] = F_n(t)(1 - F_n(t))/n + (F_n(t) - c)²`. -/
theorem bootMean_sub_sq (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (t c : ℝ) :
    bootMean n (fun I => (empCdf (resample x n I) n t - c) ^ 2) =
      empCdf x n t * (1 - empCdf x n t) / n + (empCdf x n t - c) ^ 2 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨p, hpdef⟩ : ∃ p, p = empCdf x n t := ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b : Fin n → ℝ, b = fun i : Fin n => if x i ≤ t then (1 : ℝ) else 0 :=
    ⟨fun i : Fin n => if x i ≤ t then (1 : ℝ) else 0, rfl⟩
  have hp : p = (n : ℝ)⁻¹ * ∑ i, b i := by rw [hpdef, hbdef, empCdf, Finset.sum_range]
  have hb2 : ∀ i, b i ^ 2 = b i := fun i => by rw [hbdef]; dsimp only; split_ifs <;> norm_num
  obtain ⟨a, hadef⟩ : ∃ a : Fin n → ℝ, a = fun i => b i - p := ⟨fun i => b i - p, rfl⟩
  have hsb : ∑ i, b i = n * p := by rw [hp]; field_simp
  have hsa : ∑ i, a i = 0 := by
    simp only [hadef, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hsb, sub_self]
  have hsa2 : ∑ i, a i * a i = n * (p * (1 - p)) := by
    have e : ∀ i, a i * a i = (1 - 2 * p) * b i + p ^ 2 := fun i => by
      rw [hadef]; dsimp only; linear_combination hb2 i
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hsb, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hG : ∀ I : Fin n → Fin n, empCdf (resample x n I) n t - c =
      (n : ℝ)⁻¹ * ∑ j, a (I j) + (p - c) := by
    intro I
    rw [empCdf_resample, hadef]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [hbdef]
    field_simp
    ring
  have e : ∀ I : Fin n → Fin n, (empCdf (resample x n I) n t - c) ^ 2 =
      ((n : ℝ)⁻¹ ^ 2 * ∑ j, ∑ j', a (I j) * a (I j')) +
        ((2 * (p - c) * (n : ℝ)⁻¹) * ∑ j, a (I j) + (p - c) ^ 2) := by
    intro I
    rw [hG I, ← Finset.sum_mul_sum]
    ring
  simp only [e]
  rw [bootMean_add, bootMean_const_mul, bootMean_add, bootMean_const_mul, bootMean_const hn,
    bootMean_finsetSum, bootMean_finsetSum]
  simp only [bootMean_finsetSum]
  have hdiag : ∀ j : Fin n, ∑ j' : Fin n, bootMean n (fun I => a (I j) * a (I j')) =
      p * (1 - p) := by
    intro j
    rw [Finset.sum_eq_single j (fun j' _ hj' => bootMean_apply_mul_apply_eq_zero hj' hsa a)
      (fun h => absurd (Finset.mem_univ j) h)]
    rw [bootMean_apply hn j (fun i => a i * a i), hsa2]
    field_simp
  simp only [hdiag, bootMean_apply hn _ a, hsa, mul_zero, Finset.sum_const_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hpdef]
  field_simp
  ring

theorem bootMean_sq_empCdf (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (t : ℝ) :
    bootMean n (fun I => (empCdf (resample x n I) n t - empCdf x n t) ^ 2) =
      empCdf x n t * (1 - empCdf x n t) / n := by
  rw [bootMean_sub_sq x hn, sub_self]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} {X : ℕ → Ω → ℝ}

theorem integral_bootMean_sq (hX : IIDSample μ P X) {n : ℕ} (hn : 0 < n) (t : ℝ) :
    ∫ ω, bootMean n (fun I => (empCdf (resample (fun i => X i ω) n I) n t -
        cdf μ t) ^ 2) ∂P =
      (2 - 1 / n) * cdf μ t * (1 - cdf μ t) / n := by
  have := hX.isProbabilityMeasure
  have hb := isCDF_cdf μ
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨f, hf⟩ : ∃ f, f = cdf μ t := ⟨_, rfl⟩
  have hpm : Measurable fun ω => empCdf (fun i => X i ω) n t := by
    unfold empCdf
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ => Measurable.ite
      (measurableSet_le (hX.measurable i) measurable_const) measurable_const measurable_const)
  have hpb : ∀ ω, |empCdf (fun i => X i ω) n t - f| ≤ 1 := fun ω => by
    have ha := isCDF_empCdf (fun i => X i ω) hn
    rw [abs_le, hf]
    constructor <;> linarith [ha.nonneg t, ha.le_one t, hb.nonneg t, hb.le_one t]
  have hD : Integrable (fun ω => empCdf (fun i => X i ω) n t - f) P :=
    Integrable.of_bound (hpm.sub measurable_const).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hpb ω)
  have hD2 : Integrable (fun ω => (empCdf (fun i => X i ω) n t - f) ^ 2) P :=
    Integrable.of_bound ((hpm.sub measurable_const).pow_const 2).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one]
        exact hpb ω)
  have hind1 : ∀ i, Integrable (fun ω => if X i ω ≤ t then (1 : ℝ) else 0) P := fun i =>
    Integrable.of_bound (Measurable.ite (measurableSet_le (hX.measurable i) measurable_const)
      measurable_const measurable_const).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by split_ifs <;> simp)
  have hE1 : ∫ ω, (empCdf (fun i => X i ω) n t - f) ∂P = 0 := by
    have hp : ∫ ω, empCdf (fun i => X i ω) n t ∂P = f := by
      simp only [empCdf]
      rw [integral_const_mul, integral_finsetSum _ fun i _ => hind1 i]
      simp only [integral_ite_sample_le_eq_cdf hX, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← hf]
      field_simp
    rw [integral_sub (hD.add (integrable_const f) |>.congr (ae_of_all _ fun ω => by simp))
      (integrable_const _), hp, integral_const, probReal_univ, one_smul, sub_self]
  have hE2 : ∫ ω, (empCdf (fun i => X i ω) n t - f) ^ 2 ∂P = f * (1 - f) / n := by
    have h := integral_empProc_sq hX hn t
    have e : ∀ ω, empProc μ (fun i => X i ω) n t ^ 2 = n * (empCdf (fun i => X i ω) n t - f) ^ 2 := by
      intro ω
      rw [empProc, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hf]
    simp_rw [e] at h
    rw [integral_const_mul, ← hf] at h
    rw [eq_div_iff hnR, mul_comm, h]
  have hpt : ∀ ω, bootMean n (fun I => (empCdf (resample (fun i => X i ω) n I) n t -
      cdf μ t) ^ 2) = f * (1 - f) / n + ((1 - 2 * f) / n * (empCdf (fun i => X i ω) n t - f)
        + (1 - 1 / n) * (empCdf (fun i => X i ω) n t - f) ^ 2) := by
    intro ω
    rw [bootMean_sub_sq _ hn, ← hf]
    field_simp
    ring
  simp_rw [hpt]
  have hI : Integrable (fun ω => (1 - 2 * f) / n * (empCdf (fun i => X i ω) n t - f) +
      (1 - 1 / n) * (empCdf (fun i => X i ω) n t - f) ^ 2) P :=
    (hD.const_mul _).add (hD2.const_mul _)
  rw [integral_add (integrable_const _) hI,
    integral_add (hD.const_mul _) (hD2.const_mul _), integral_const, integral_const_mul,
    integral_const_mul, hE1, hE2, probReal_univ, one_smul, ← hf]
  field_simp
  ring

/-- `(ω, t) ↦ (F_n^*(t) - F(t))²` is jointly measurable for each resample index map. -/
theorem measurable_resample_sq_uncurry (μ : Measure ℝ) (hX : ∀ i, Measurable (X i)) (n : ℕ)
    (I : Fin n → Fin n) :
    Measurable fun q : Ω × ℝ =>
      (empCdf (resample (fun i => X i q.1) n I) n q.2 - cdf μ q.2) ^ 2 := by
  have hY : ∀ k, Measurable fun ω => resample (fun i => X i ω) n I k := by
    intro k
    by_cases hk : k < n
    · simp only [resample, hk, dite_true]
      exact hX _
    · simp only [resample, hk, dite_false]
      exact measurable_const
  exact ((Core.measurable_empCdf_uncurry (X := fun k ω => resample (fun i => X i ω) n I k) hY n).sub
    ((cdf μ).mono.measurable.comp measurable_snd)).pow_const 2

/-- `ω ↦ P*(ε < ‖ρ_n^{F_n^*}‖_{L¹})` is measurable. -/
theorem measurable_bootMean_ite (μ : Measure ℝ) (hX : ∀ i, Measurable (X i)) (n : ℕ) (ε : ℝ) :
    Measurable fun ω => bootMean n fun I =>
      if ε < √(n : ℝ) / 2 * ∫ t, (empCdf (resample (fun i => X i ω) n I) n t -
        cdf μ t) ^ 2 then (1 : ℝ) else 0 := by
  unfold bootMean
  refine measurable_const.mul (Finset.measurable_sum _ fun I _ => ?_)
  have hI : Measurable fun ω => ∫ t, (empCdf (resample (fun i => X i ω) n I) n t -
      cdf μ t) ^ 2 :=
    (measurable_resample_sq_uncurry μ hX n I).stronglyMeasurable.integral_prod_right'.measurable
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_const.mul hI))
    measurable_const measurable_const

/-- The key estimate: for `n ≥ 1`, `t > 0` and `ε > 0`,
`E[P*(ε < ‖ρ_n^{F_n^*}‖_{L¹})] ≤ n F̄(t) + (√n/2)/ε · (2/n (∫_{-∞}^0 F + K(t)) + ∫_t^∞ F̄²)`. -/
theorem integral_bootMean_ite_le (hX : IIDSample μ P X) (hW : CondW μ) {n : ℕ} (hn : 0 < n)
    {t : ℝ} (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) :
    ∫ ω, bootMean n (fun I =>
      if ε < √(n : ℝ) / 2 * ∫ s, (empCdf (resample (fun i => X i ω) n I) n s -
        cdf μ s) ^ 2 then 1 else 0) ∂P ≤
      n * (1 - cdf μ t) + √(n : ℝ) / 2 / ε * (2 / n * ((∫ x in Iic 0, cdf μ x) +
        intSurvivalFn (cdf μ) t) + ∫ x in Ioi t, (1 - cdf μ x) ^ 2) := by
  have := hX.isProbabilityMeasure
  have hb := isCDF_cdf μ
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set F := cdf μ with hFdef
  set c : ℝ := √(n : ℝ) / 2 / ε with hcdef
  have hc0 : 0 ≤ c := by positivity
  set N : ℝ := (Fintype.card (Fin n → Fin n) : ℝ) with hNdef
  have hN0 : 0 < N := by rw [hNdef]; exact_mod_cast Fintype.card_pos
  set A : ℝ := ∫ x in Iic 0, F x with hAdef
  set J : ℝ := ∫ x in Ioi t, (1 - F x) ^ 2 with hJdef
  have hAnn : 0 ≤ A := setIntegral_nonneg measurableSet_Iic fun x _ => hb.nonneg x
  have hKnn : 0 ≤ intSurvivalFn F t := hb.intSurvivalFn_nonneg ht.le
  have hJnn : 0 ≤ J := setIntegral_nonneg measurableSet_Ioi fun x _ => sq_nonneg _
  -- the resampled cdf and its square deviation
  have hGb : ∀ ω (I : Fin n → Fin n) s,
      0 ≤ empCdf (resample (fun i => X i ω) n I) n s ∧
        empCdf (resample (fun i => X i ω) n I) n s ≤ 1 := fun ω I s =>
    ⟨(isCDF_empCdf _ hn).nonneg s, (isCDF_empCdf _ hn).le_one s⟩
  -- the dominating variable
  set h : (Fin n → Fin n) → Ω → ℝ → ℝ≥0∞ := fun I ω s => if s ≤ t then
    ENNReal.ofReal ((empCdf (resample (fun i => X i ω) n I) n s - F s) ^ 2)
    else ENNReal.ofReal ((1 - F s) ^ 2) with hhdef
  have hhm : ∀ I, Measurable (Function.uncurry (h I)) := fun I =>
    Measurable.ite (measurableSet_le measurable_snd measurable_const)
      (ENNReal.measurable_ofReal.comp (measurable_resample_sq_uncurry μ hX.measurable n I))
      (ENNReal.measurable_ofReal.comp
        ((measurable_const.sub (hb.mono.measurable.comp measurable_snd)).pow_const 2))
  set Φ : Ω → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal N⁻¹ * ∑ I, ENNReal.ofReal c * ∫⁻ s, h I ω s with hΦdef
  have hΦm : Measurable Φ := measurable_const.mul (Finset.measurable_sum _ fun I _ =>
    measurable_const.mul (hhm I).lintegral_prod_right')
  set S := {ω | ∃ i < n, t < X i ω} with hSdef
  -- the pointwise bound
  have hpt : ∀ ω, ENNReal.ofReal (bootMean n (fun I =>
      if ε < √(n : ℝ) / 2 * ∫ s, (empCdf (resample (fun i => X i ω) n I) n s - F s) ^ 2
        then 1 else 0)) ≤ S.indicator 1 ω + Φ ω := by
    intro ω
    by_cases hS : ω ∈ S
    · rw [indicator_of_mem hS, Pi.one_apply]
      refine le_add_right ?_
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [bootMean, inv_mul_le_iff₀ hN0, mul_one]
      calc _ ≤ ∑ _I : Fin n → Fin n, (1 : ℝ) :=
            Finset.sum_le_sum fun I _ => by split_ifs <;> norm_num
        _ = N := by simp [hNdef]
    · rw [indicator_of_notMem hS, zero_add]
      have hG : ∀ i < n, X i ω ≤ t := by
        intro i hi
        by_contra hc
        exact hS ⟨i, hi, not_le.mp hc⟩
      rw [bootMean, ENNReal.ofReal_mul (inv_nonneg.mpr hN0.le),
        ENNReal.ofReal_sum_of_nonneg fun I _ => by split_ifs <;> norm_num]
      simp only [hΦdef]
      gcongr with I
      split_ifs with hlt
      · have hQ : ENNReal.ofReal (∫ s, (empCdf (resample (fun i => X i ω) n I) n s - F s) ^ 2)
            ≤ ∫⁻ s, h I ω s := by
          have e : ∀ s, ENNReal.ofReal ((empCdf (resample (fun i => X i ω) n I) n s - F s) ^ 2)
              = h I ω s := by
            intro s
            simp only [hhdef]
            split_ifs with hs
            · rfl
            · push Not at hs
              have h1 : empCdf (resample (fun i => X i ω) n I) n s = 1 := by
                refine empCdf_eq_one_of_le hn fun k hk => ?_
                simp only [resample, hk, dite_true]
                exact (hG _ (I ⟨k, hk⟩).isLt).trans hs.le
              rw [h1]
          by_cases hint : Integrable
              (fun s => (empCdf (resample (fun i => X i ω) n I) n s - F s) ^ 2)
          · rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun s => sq_nonneg _),
              lintegral_congr e]
          · rw [integral_undef hint, ENNReal.ofReal_zero]
            exact bot_le
        calc ENNReal.ofReal 1 ≤ ENNReal.ofReal (c *
              ∫ s, (empCdf (resample (fun i => X i ω) n I) n s - F s) ^ 2) := by
              refine ENNReal.ofReal_le_ofReal ?_
              rw [hcdef, div_mul_eq_mul_div, one_le_div hε]
              exact hlt.le
          _ = ENNReal.ofReal c * ENNReal.ofReal
              (∫ s, (empCdf (resample (fun i => X i ω) n I) n s - F s) ^ 2) :=
            ENNReal.ofReal_mul hc0
          _ ≤ _ := by gcongr
      · simp
  -- the expectation of `Φ`
  have hk : ∀ s, ∑ I, ∫⁻ ω, h I ω s ∂P = ENNReal.ofReal N * (if s ≤ t then
      ENNReal.ofReal ((2 - 1 / n) * F s * (1 - F s) / n) else ENNReal.ofReal ((1 - F s) ^ 2)) := by
    intro s
    simp only [hhdef]
    split_ifs with hs
    · have hQi : ∀ I : Fin n → Fin n, Integrable
          (fun ω => (empCdf (resample (fun i => X i ω) n I) n s - F s) ^ 2) P := by
        intro I
        refine Integrable.of_bound ((measurable_resample_sq_uncurry μ hX.measurable n I).comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
          (ae_of_all _ fun ω => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one, abs_le]
        obtain ⟨h0, h1⟩ := hGb ω I s
        constructor <;> linarith [hb.nonneg s, hb.le_one s]
      rw [Finset.sum_congr rfl fun I _ => (ofReal_integral_eq_lintegral_ofReal (hQi I)
        (ae_of_all _ fun ω => sq_nonneg _)).symm,
        ← ENNReal.ofReal_sum_of_nonneg fun I _ => integral_nonneg fun ω => sq_nonneg _,
        ← integral_finsetSum _ fun I _ => hQi I, ← ENNReal.ofReal_mul hN0.le]
      congr 1
      have e : ∀ ω, ∑ I : Fin n → Fin n,
          (empCdf (resample (fun i => X i ω) n I) n s - F s) ^ 2 =
          N * bootMean n (fun I => (empCdf (resample (fun i => X i ω) n I) n s - F s) ^ 2) := by
        intro ω
        rw [bootMean, ← hNdef, mul_inv_cancel_left₀ hN0.ne']
      simp_rw [e]
      rw [integral_const_mul, hFdef, integral_bootMean_sq hX hn s]
    · rw [Finset.sum_congr rfl fun I _ => by rw [lintegral_const, measure_univ, mul_one],
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hNdef, ENNReal.ofReal_natCast]
  have hkm : Measurable fun s => (if s ≤ t then
      ENNReal.ofReal ((2 - 1 / n) * F s * (1 - F s) / n) else ENNReal.ofReal ((1 - F s) ^ 2)) :=
    Measurable.ite (measurableSet_le measurable_id measurable_const)
      (ENNReal.measurable_ofReal.comp (((measurable_const.mul hb.mono.measurable).mul
        (measurable_const.sub hb.mono.measurable)).div_const _))
      (ENNReal.measurable_ofReal.comp ((measurable_const.sub hb.mono.measurable).pow_const 2))
  have hA : IntegrableOn F (Iic 0) := integrableOn_cdf_Iic hW.1 0
  have hI : IntegrableOn (fun x => (1 - F x) ^ 2) (Ioi t) :=
    (integrableOn_one_sub_cdf_sq_Ici hW t).mono_set Ioi_subset_Ici_self
  have hkint : ∫⁻ s, (if s ≤ t then
      ENNReal.ofReal ((2 - 1 / n) * F s * (1 - F s) / n) else ENNReal.ofReal ((1 - F s) ^ 2)) ≤
      ENNReal.ofReal (2 / n * (A + intSurvivalFn F t) + J) := by
    rw [← lintegral_add_compl _ (measurableSet_Iic (a := t)), compl_Iic,
      setLIntegral_congr_fun
        (g := fun x => ENNReal.ofReal ((2 - 1 / n) * F x * (1 - F x) / n)) measurableSet_Iic
        (fun x (hx : x ≤ t) => by simp only [hx, ↓reduceIte]),
      setLIntegral_congr_fun (g := fun x => ENNReal.ofReal ((1 - F x) ^ 2)) measurableSet_Ioi
        (fun x (hx : t < x) => by simp only [not_le.mpr hx, ↓reduceIte]),
      ENNReal.ofReal_add (by positivity) hJnn, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add hAnn hKnn, hJdef,
      ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun x => sq_nonneg _)]
    gcongr
    calc ∫⁻ x in Iic t, ENNReal.ofReal ((2 - 1 / n) * F x * (1 - F x) / n)
        ≤ ∫⁻ x in Iic t, ENNReal.ofReal (2 / n) * ENNReal.ofReal (F x * (1 - F x)) := by
          refine lintegral_mono fun x => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h0 : 0 ≤ F x * (1 - F x) := mul_nonneg (hb.nonneg x) (hb.fbar_nonneg x)
          have h1 : 0 ≤ 1 / (n : ℝ) := by positivity
          calc (2 - 1 / n) * F x * (1 - F x) / n = (2 - 1 / n) / n * (F x * (1 - F x)) := by
                ring
            _ ≤ 2 / n * (F x * (1 - F x)) := by
                gcongr
                linarith
      _ = ENNReal.ofReal (2 / n) * ∫⁻ x in Iic t, ENNReal.ofReal (F x * (1 - F x)) :=
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
            (hb.mono.measurable.mul (measurable_const.sub hb.mono.measurable)))
      _ ≤ _ := by
          gcongr
          -- `∫_{x ≤ t} F F̄ ≤ ∫_{x ≤ 0} F + ∫_0^t F̄`
          rw [← Iic_union_Ioc_eq_Iic ht.le]
          refine (lintegral_union_le _ _ _).trans (add_le_add ?_ ?_)
          · rw [hAdef, ofReal_integral_eq_lintegral_ofReal hA (ae_of_all _ fun x => hb.nonneg x)]
            refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
            exact mul_le_of_le_one_right (hb.nonneg x) (hb.fbar_le_one x)
          · have hK : intSurvivalFn F t = ∫ x in Ioc 0 t, (1 - F x) := by
              rw [intSurvivalFn, intervalIntegral.integral_of_le ht.le]
            rw [hK, ofReal_integral_eq_lintegral_ofReal (hb.intervalIntegrable_fbar 0 t).1
              (ae_of_all _ fun x => hb.fbar_nonneg x)]
            refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
            exact mul_le_of_le_one_left (hb.fbar_nonneg x) (hb.le_one x)
  have hEΦ : ∫⁻ ω, Φ ω ∂P ≤ ENNReal.ofReal (c * (2 / n * (A + intSurvivalFn F t) + J)) := by
    have hm1 : ∀ I, Measurable fun ω => ∫⁻ s, h I ω s := fun I => (hhm I).lintegral_prod_right'
    simp only [hΦdef]
    simp_rw [← Finset.mul_sum]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finsetSum' _ fun I _ => (hm1 I).aemeasurable,
      Finset.sum_congr rfl fun I _ => lintegral_lintegral_swap (hhm I).aemeasurable,
      ← lintegral_finsetSum' (f := fun I s => ∫⁻ ω, h I ω s ∂P) _
        fun I _ => (hhm I).lintegral_prod_left'.aemeasurable,
      lintegral_congr hk, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc _ ≤ ENNReal.ofReal N⁻¹ * (ENNReal.ofReal c *
          (ENNReal.ofReal N * ENNReal.ofReal (2 / n * (A + intSurvivalFn F t) + J))) := by gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul hN0.le, ← ENNReal.ofReal_mul hc0,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hN0.le)]
          congr 1
          field_simp
  -- conclude
  have hfm := measurable_bootMean_ite μ hX.measurable n ε
  have hnn : ∀ ω, 0 ≤ bootMean n (fun I =>
      if ε < √(n : ℝ) / 2 * ∫ s, (empCdf (resample (fun i => X i ω) n I) n s - F s) ^ 2
        then (1 : ℝ) else 0) := fun ω =>
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun I _ => by split_ifs <;> norm_num)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hfm.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by
    have : 0 ≤ 1 - F t := hb.fbar_nonneg t
    positivity) ?_
  calc _ ≤ ∫⁻ ω, (S.indicator 1 ω + Φ ω) ∂P := lintegral_mono hpt
    _ = ∫⁻ ω, S.indicator 1 ω ∂P + ∫⁻ ω, Φ ω ∂P := lintegral_add_right _ hΦm
    _ ≤ n * ENNReal.ofReal (1 - F t) + ENNReal.ofReal (c * (2 / n * (A + intSurvivalFn F t) + J)) :=
        add_le_add ((lintegral_indicator_one_le S).trans (measure_exists_lt_le hX n t)) hEΦ
    _ = _ := by
        rw [ENNReal.ofReal_add (by have := hb.fbar_nonneg t; positivity) (by positivity),
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- **The bootstrap remainder**: the bootstrap remainder is negligible in probability under the
joint law of the data and the resample. -/
theorem tendsto_bootMean_remainder (hX : IIDSample μ P X)
    (hK : MemLp (fun ω => intSurvivalFn (cdf μ) (X 0 ω)) 2 P) {ε : ℝ} (hε : 0 < ε) :
    (∀ n, Measurable fun ω => bootMean n fun I =>
      if ε < √(n : ℝ) / 2 * ∫ t, (empCdf (resample (fun i => X i ω) n I) n t -
        cdf μ t) ^ 2 then 1 else 0) ∧
    Tendsto (fun n => ∫ ω, bootMean n (fun I =>
      if ε < √(n : ℝ) / 2 * ∫ t, (empCdf (resample (fun i => X i ω) n I) n t -
        cdf μ t) ^ 2 then 1 else 0) ∂P) atTop (𝓝 0) := by
  refine ⟨fun n => measurable_bootMean_ite μ hX.measurable n ε, ?_⟩
  have := hX.isProbabilityMeasure
  have hX' := hX
  have hmap := hX.map_eq
  subst hmap
  have hm := hX.measurable 0
  have hb := isCDF_cdf (P.map (X 0))
  have hW := condW_of_memLp_intSurvivalFn hm hK
  obtain ⟨-, hC3⟩ := (memLp_intSurvivalFn_iff hm).mp hK
  obtain ⟨h1, h2, h3, -⟩ := hb.tendsto_of_integrableOn_intSurvivalFn_sq (condC3_iff.mp hC3)
  set F := cdf (P.map (X 0)) with hFdef
  set A : ℝ := ∫ x in Iic 0, F x with hAdef
  -- `t_n = (√n)³ = n^{3/2}`
  have hsq : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have htn : Tendsto (fun n : ℕ => (√(n : ℝ)) ^ 3) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp hsq
  have ha : Tendsto (fun n : ℕ => (n : ℝ) * (1 - F ((√(n : ℝ)) ^ 3))) atTop (𝓝 0) := by
    refine (h1.comp htn).congr fun n => ?_
    simp only [Function.comp, rpow_two_thirds_sqrt_cube]
  have hinv : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsq
  have hbn : Tendsto (fun n : ℕ => (n : ℝ) * (1 - F ((√(n : ℝ)) ^ 3)) +
      √(n : ℝ) / 2 / ε * (2 / n * (A + intSurvivalFn F ((√(n : ℝ)) ^ 3)) +
        ∫ x in Ioi ((√(n : ℝ)) ^ 3), (1 - F x) ^ 2)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ => (n : ℝ) * (1 - F ((√(n : ℝ)) ^ 3)) +
        ε⁻¹ * (A * (√(n : ℝ))⁻¹ +
          ((√(n : ℝ)) ^ 3) ^ (-(1 : ℝ) / 3) * intSurvivalFn F ((√(n : ℝ)) ^ 3) +
          1 / 2 * (((√(n : ℝ)) ^ 3) ^ ((1 : ℝ) / 3) *
            ∫ x in Ioi ((√(n : ℝ)) ^ 3), (1 - F x) ^ 2))) atTop (𝓝 0) := by
      have := ha.add ((((hinv.const_mul A).add (h2.comp htn)).add
        ((h3.comp htn).const_mul (1 / 2))).const_mul ε⁻¹)
      simpa using this
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [rpow_neg_one_third_sqrt_cube, rpow_one_third_sqrt_cube]
    have hns : (n : ℝ) = √(n : ℝ) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    obtain ⟨s, hsdef⟩ : ∃ s, s = √(n : ℝ) := ⟨_, rfl⟩
    rw [← hsdef] at hns hs ⊢
    rw [hns]
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbn
    (Eventually.of_forall fun n => integral_nonneg fun ω =>
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun I _ => by split_ifs <;> norm_num)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have htpos : 0 < (√(n : ℝ)) ^ 3 :=
    pow_pos (Real.sqrt_pos.mpr (by exact_mod_cast hn)) 3
  exact integral_bootMean_ite_le hX' hW hn htpos hε

end QuantileProcess.IntegratedQuantile
