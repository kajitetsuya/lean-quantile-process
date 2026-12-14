/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.TailsDecomp
import QuantileProcess.IntegratedQuantile.TailsConditions
import QuantileProcess.Core.Empirical.Sample
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.IdentDistrib

/-!
# The remainder of the integrated quantile process is negligible

For an i.i.d. sample with law `μ` and cdf `F`, under (W) and (R3) (in particular under (W) and
(R2)), `‖R_n‖_{L¹(0,1)} = ∫_0^1 R_n → 0` in probability, where `R_n` is the remainder
`remainderProc` of the exact decomposition of the integrated quantile process.

The argument: put `t_n = n^{3/2}`, so `√n = t_n^{1/3}`. By the decomposition,
`∫_0^1 R_n = (2√n)⁻¹ ∫ 𝔽_n²`. On the event that every observation is at most `t_n`,
`F_n = 1` on `(t_n, ∞)`, so `𝔽_n² = n F̄²` there and
`∫_0^1 R_n = V_n := (2√n)⁻¹ (∫_{x ≤ t_n} 𝔽_n² + n ∫_{x > t_n} F̄²)`.
The complement of the event has probability at most `n F̄(t_n) = t_n^{2/3} F̄(t_n) → 0`.
Since `E 𝔽_n(x)² = F(x) F̄(x)` (independence),
`E V_n ≤ (2√n)⁻¹ (E[X₋] + K(t_n)) + ½ t_n^{1/3} ∫_{t_n}^∞ F̄² → 0` by the tail limits under
`∫_0^∞ K F̄² < ∞`, and Markov's inequality concludes.

* `integral_empProc_sq`: `E[𝔽_n(x)²] = F(x) F̄(x)` for `n ≥ 1`.
* `remainder_tendstoInMeasure_of_C3`, `remainder_tendstoInMeasure_of_C2`: the negligibility of
  the remainder under (W) and (R3), respectively (W) and (R2).
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

section Remainder

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ} {X : ℕ → Ω → ℝ}

/-- `(ω, x) ↦ 𝔽_n(x)²` is jointly measurable. -/
theorem measurable_empProc_sq_uncurry (μ : Measure ℝ) (hX : ∀ i, Measurable (X i)) (n : ℕ) :
    Measurable (fun p : Ω × ℝ => empProc μ (fun i => X i p.1) n p.2 ^ 2) := by
  unfold empProc
  exact (measurable_const.mul ((Core.measurable_empCdf_uncurry hX n).sub
    ((cdf μ).mono.measurable.comp measurable_snd))).pow_const 2

variable [IsProbabilityMeasure P]

/-- `P(X_i ≤ x) = F(x)`, as an integral of the indicator. -/
theorem integral_ite_sample_le_eq_cdf (hX : IIDSample μ P X) (i : ℕ) (x : ℝ) :
    ∫ ω, (if X i ω ≤ x then (1 : ℝ) else 0) ∂P = cdf μ x := by
  have e : (fun ω => if X i ω ≤ x then (1 : ℝ) else 0) = {ω | X i ω ≤ x}.indicator 1 := by
    funext ω; simp [Set.indicator]
  rw [e, integral_indicator_one (measurableSet_le (hX.measurable i) measurable_const),
    ← hX.map_eq, cdf_map_eq_measureReal (hX.measurable 0), measureReal_def, measureReal_def]
  congr 1
  exact (hX.identDistrib i).measure_mem_eq measurableSet_Iic

/-- `E[𝔽_n(x)²] = F(x) (1 - F(x))` for `n ≥ 1`. -/
theorem integral_empProc_sq (hX : IIDSample μ P X) {n : ℕ} (hn : 0 < n) (x : ℝ) :
    ∫ ω, empProc μ (fun i => X i ω) n x ^ 2 ∂P = cdf μ x * (1 - cdf μ x) := by
  have := hX.isProbabilityMeasure
  have hXm := hX.measurable
  obtain ⟨c, hc⟩ : ∃ c, c = cdf μ x := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun y => (if y ≤ x then (1 : ℝ) else 0) - c := ⟨_, rfl⟩
  have hφm : Measurable φ := by
    rw [hφ]
    exact (Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
      measurable_const).sub measurable_const
  have hφb : ∀ y, |φ y| ≤ 1 := by
    intro y
    have h0 : 0 ≤ c := hc ▸ (isCDF_cdf μ).nonneg x
    have h1 : c ≤ 1 := hc ▸ (isCDF_cdf μ).le_one x
    rw [hφ]
    dsimp only
    rw [abs_le]
    split_ifs <;> constructor <;> linarith
  have hYm : ∀ i, Measurable fun ω => φ (X i ω) := fun i => hφm.comp (hXm i)
  have hind1 : ∀ i, Integrable (fun ω => if X i ω ≤ x then (1 : ℝ) else 0) P := fun i =>
    Integrable.of_bound (Measurable.ite (measurableSet_le (hXm i) measurable_const)
      measurable_const measurable_const).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by split_ifs <;> simp)
  have hmean : ∀ i, ∫ ω, φ (X i ω) ∂P = 0 := by
    intro i
    simp only [hφ]
    rw [integral_sub (hind1 i) (integrable_const _), integral_ite_sample_le_eq_cdf hX i x,
      integral_const, probReal_univ, one_smul, hc, sub_self]
  have hprod : ∀ i j, ∫ ω, φ (X i ω) * φ (X j ω) ∂P = if i = j then c * (1 - c) else 0 := by
    intro i j
    split_ifs with hij
    · subst hij
      have e : (fun ω => φ (X i ω) * φ (X i ω)) =
          fun ω => (1 - 2 * c) * (if X i ω ≤ x then (1 : ℝ) else 0) + c ^ 2 := by
        funext ω
        simp only [hφ]
        split_ifs <;> ring
      rw [e, integral_add ((hind1 i).const_mul _) (integrable_const _), integral_const_mul,
        integral_ite_sample_le_eq_cdf hX i x, integral_const, probReal_univ, one_smul, ← hc]
      ring
    · have hI : IndepFun (fun ω => φ (X i ω)) (fun ω => φ (X j ω)) P :=
        (hX.indep.indepFun hij).comp hφm hφm
      rw [hI.integral_fun_mul_eq_mul_integral (hYm i).aestronglyMeasurable
        (hYm j).aestronglyMeasurable]
      rw [hmean i, zero_mul]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hrep : ∀ ω, empProc μ (fun i => X i ω) n x ^ 2 = (n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, φ (X i ω) * φ (X j ω) := by
    intro ω
    have hS : empCdf (fun i => X i ω) n x - cdf μ x =
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, φ (X i ω) := by
      simp only [hφ, empCdf, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← hc]
      field_simp
    rw [← Finset.sum_mul_sum, empProc, hS, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    field_simp
  have hYY : ∀ i j, Integrable (fun ω => φ (X i ω) * φ (X j ω)) P := by
    intro i j
    have hmij : Measurable fun ω => φ (X i ω) * φ (X j ω) := (hYm i).mul (hYm j)
    refine Integrable.of_bound hmij.aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have := mul_le_mul (hφb (X i ω)) (hφb (X j ω)) (abs_nonneg _) zero_le_one
    linarith
  simp_rw [hrep]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    hYY i j]
  rw [Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hYY i j]
  simp_rw [hprod, Finset.sum_ite_eq, Finset.mem_range]
  rw [Finset.sum_ite_of_true (fun i hi => Finset.mem_range.mp hi) _ _, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← hc]
  field_simp

/-- `E[𝔽_n(x)²] = F(x) F̄(x)` in `ℝ≥0∞`. -/
theorem lintegral_empProc_sq (hX : IIDSample μ P X) {n : ℕ} (hn : 0 < n) (x : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (empProc μ (fun i => X i ω) n x ^ 2) ∂P =
      ENNReal.ofReal (cdf μ x * (1 - cdf μ x)) := by
  have := hX.isProbabilityMeasure
  have hXm := hX.measurable
  have hb := isCDF_cdf μ
  have hm : Measurable fun ω => empProc μ (fun i => X i ω) n x ^ 2 := by
    unfold empProc empCdf
    exact (measurable_const.mul ((measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      Measurable.ite (measurableSet_le (hXm i) measurable_const) measurable_const
        measurable_const)).sub measurable_const)).pow_const 2
  have hint : Integrable (fun ω => empProc μ (fun i => X i ω) n x ^ 2) P := by
    refine Integrable.of_bound hm.aestronglyMeasurable (n : ℝ) (ae_of_all _ fun ω => ?_)
    have ha := isCDF_empCdf (fun i => X i ω) hn
    have h0a := ha.nonneg x
    have h1a := ha.le_one x
    have h0b := hb.nonneg x
    have h1b := hb.le_one x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), empProc, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    have : (empCdf (fun i => X i ω) n x - cdf μ x) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, abs_le]; constructor <;> linarith
    calc (n : ℝ) * (empCdf (fun i => X i ω) n x - cdf μ x) ^ 2 ≤ n * 1 :=
          mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
      _ = n := mul_one _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω => sq_nonneg _),
    integral_empProc_sq hX hn x]

/-- `P(max_{i<n} X_i > t) ≤ n F̄(t)`. -/
theorem measure_exists_lt_le (hX : IIDSample μ P X) (n : ℕ) (t : ℝ) :
    P {ω | ∃ i < n, t < X i ω} ≤ n * ENNReal.ofReal (1 - cdf μ t) := by
  have e : {ω | ∃ i < n, t < X i ω} = ⋃ i ∈ Finset.range n, {ω | t < X i ω} := by
    ext ω; simp
  rw [e]
  refine (measure_biUnion_finset_le _ _).trans (le_of_eq ?_)
  have h : ∀ i, P {ω | t < X i ω} = ENNReal.ofReal (1 - cdf μ t) := by
    intro i
    rw [← hX.map_eq, ← measure_lt_eq_ofReal_fbar (hX.measurable 0) t]
    exact (hX.identDistrib i).measure_mem_eq measurableSet_Ioi
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The key estimate: for `n ≥ 1`, `t > 0` and `ε ∈ (0, ∞)`,
`P(∫_0^1 R_n ≥ ε) ≤ n F̄(t) + (2√n)⁻¹ (∫_{-∞}^0 F + K(t) + n ∫_t^∞ F̄²) / ε`. -/
theorem measure_remainder_ge_le (hX : IIDSample μ P X) (hW : CondW μ) {n : ℕ} (hn : 0 < n)
    {t : ℝ} (ht : 0 < t) {ε : ℝ≥0∞} (hε0 : ε ≠ 0) (hεtop : ε ≠ ∞) :
    P {ω | ε ≤ ENNReal.ofReal (∫ u in Ioo 0 1, remainderProc μ (fun i => X i ω) n u)} ≤
      ENNReal.ofReal (n * (1 - cdf μ t)) +
        ENNReal.ofReal ((2 * √(n : ℝ))⁻¹ * ((∫ x in Iic 0, cdf μ x) +
          intSurvivalFn (cdf μ) t + n * ∫ x in Ioi t, (1 - cdf μ x) ^ 2)) / ε := by
  have := hX.isProbabilityMeasure
  have hXm := hX.measurable
  have hb := isCDF_cdf μ
  set F : ℝ → ℝ := ⇑(cdf μ) with hFdef
  set c : ℝ := (2 * √(n : ℝ))⁻¹ with hcdef
  have hc0 : 0 ≤ c := by positivity
  -- the dominating variable `V_n`
  set h : Ω → ℝ → ℝ≥0∞ := fun ω x => if x ≤ t then
    ENNReal.ofReal (empProc μ (fun i => X i ω) n x ^ 2)
    else ENNReal.ofReal (n * (1 - F x) ^ 2) with hhdef
  have hhm : Measurable (Function.uncurry h) := by
    refine Measurable.ite (measurableSet_le measurable_snd measurable_const)
      (ENNReal.measurable_ofReal.comp (measurable_empProc_sq_uncurry μ hXm n))
      (ENNReal.measurable_ofReal.comp (measurable_const.mul
        ((measurable_const.sub (hb.mono.measurable.comp measurable_snd)).pow_const 2)))
  set V : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal c * ∫⁻ x, h ω x with hVdef
  have hVm : Measurable V := measurable_const.mul hhm.lintegral_prod_right'
  -- on the good event, `∫_0^1 R_n = V_n`
  have hsub : {ω | ε ≤ ENNReal.ofReal (∫ u in Ioo 0 1, remainderProc μ (fun i => X i ω) n u)} ⊆
      {ω | ∃ i < n, t < X i ω} ∪ {ω | ε ≤ V ω} := by
    intro ω hω
    by_cases hG : ∃ i < n, t < X i ω
    · exact Or.inl hG
    right
    push Not at hG
    have h1 : ENNReal.ofReal (∫ u in Ioo 0 1, remainderProc μ (fun i => X i ω) n u) =
        ENNReal.ofReal c * ∫⁻ x, ENNReal.ofReal (empProc μ (fun i => X i ω) n x ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_remainderProc hW _ hn)
        (ae_of_all _ fun u => remainderProc_nonneg μ _ n u), lintegral_remainderProc hW.1 _ hn]
    have h2 : ∀ x, ENNReal.ofReal (empProc μ (fun i => X i ω) n x ^ 2) = h ω x := by
      intro x
      simp only [hhdef]
      split_ifs with hx
      · rfl
      · push Not at hx
        have h1F : empCdf (fun i => X i ω) n x = 1 :=
          empCdf_eq_one_of_le hn fun i hi => (hG i hi).trans hx.le
        rw [empProc, h1F, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hω' : ε ≤ ENNReal.ofReal (∫ u in Ioo 0 1, remainderProc μ (fun i => X i ω) n u) := hω
    rw [h1, lintegral_congr h2] at hω'
    exact hω'
  -- the expectation of `V_n`
  have hk : ∀ x, ∫⁻ ω, h ω x ∂P = if x ≤ t then ENNReal.ofReal (F x * (1 - F x))
      else ENNReal.ofReal (n * (1 - F x) ^ 2) := by
    intro x
    simp only [hhdef]
    split_ifs
    · exact lintegral_empProc_sq hX hn x
    · rw [lintegral_const, measure_univ, mul_one]
  have hA : IntegrableOn F (Iic 0) := integrableOn_cdf_Iic hW.1 0
  have hI : IntegrableOn (fun x => (1 - F x) ^ 2) (Ioi t) :=
    (integrableOn_one_sub_cdf_sq_Ici hW t).mono_set Ioi_subset_Ici_self
  have hEV : ∫⁻ ω, V ω ∂P ≤ ENNReal.ofReal (c * ((∫ x in Iic 0, F x) + intSurvivalFn F t +
      n * ∫ x in Ioi t, (1 - F x) ^ 2)) := by
    have hlm : Measurable fun ω => ∫⁻ x, h ω x := hhm.lintegral_prod_right'
    simp only [hVdef]
    rw [lintegral_const_mul _ hlm,
      lintegral_lintegral_swap hhm.aemeasurable, lintegral_congr hk,
      ← lintegral_add_compl _ (measurableSet_Iic (a := t)), compl_Iic,
      setLIntegral_congr_fun (g := fun x => ENNReal.ofReal (F x * (1 - F x))) measurableSet_Iic
        (fun x (hx : x ≤ t) => by simp only [hx, ↓reduceIte]),
      setLIntegral_congr_fun (g := fun x => ENNReal.ofReal (n * (1 - F x) ^ 2)) measurableSet_Ioi
        (fun x (hx : t < x) => by simp only [not_le.mpr hx, ↓reduceIte]),
      ENNReal.ofReal_mul hc0]
    gcongr
    have hAnn : 0 ≤ ∫ x in Iic 0, F x :=
      setIntegral_nonneg measurableSet_Iic fun x _ => hb.nonneg x
    have hKnn : 0 ≤ intSurvivalFn F t := hb.intSurvivalFn_nonneg ht.le
    have hInn : 0 ≤ (n : ℝ) * ∫ x in Ioi t, (1 - F x) ^ 2 :=
      mul_nonneg (Nat.cast_nonneg _) (setIntegral_nonneg measurableSet_Ioi fun x _ => sq_nonneg _)
    rw [ENNReal.ofReal_add (add_nonneg hAnn hKnn) hInn, ENNReal.ofReal_add hAnn hKnn]
    gcongr
    · -- `∫_{x ≤ t} F F̄ ≤ ∫_{x ≤ 0} F + ∫_0^t F̄`
      rw [← Iic_union_Ioc_eq_Iic ht.le]
      refine (lintegral_union_le _ _ _).trans (add_le_add ?_ ?_)
      · rw [ofReal_integral_eq_lintegral_ofReal hA (ae_of_all _ fun x => hb.nonneg x)]
        refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
        exact mul_le_of_le_one_right (hb.nonneg x) (hb.fbar_le_one x)
      · have hK : intSurvivalFn F t = ∫ x in Ioc 0 t, (1 - F x) := by
          rw [intSurvivalFn, intervalIntegral.integral_of_le ht.le]
        rw [hK, ofReal_integral_eq_lintegral_ofReal (hb.intervalIntegrable_fbar 0 t).1
          (ae_of_all _ fun x => hb.fbar_nonneg x)]
        refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
        exact mul_le_of_le_one_left (hb.fbar_nonneg x) (hb.le_one x)
    · rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hI.const_mul _)
        (ae_of_all _ fun x => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))]
  calc P {ω | ε ≤ ENNReal.ofReal (∫ u in Ioo 0 1, remainderProc μ (fun i => X i ω) n u)}
      ≤ P ({ω | ∃ i < n, t < X i ω} ∪ {ω | ε ≤ V ω}) := measure_mono hsub
    _ ≤ P {ω | ∃ i < n, t < X i ω} + P {ω | ε ≤ V ω} := measure_union_le _ _
    _ ≤ n * ENNReal.ofReal (1 - F t) + (∫⁻ ω, V ω ∂P) / ε :=
        add_le_add (measure_exists_lt_le hX n t)
          (meas_ge_le_lintegral_div hVm.aemeasurable hε0 hεtop)
    _ ≤ _ := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        gcongr

/-- `((√n)³)^{2/3} = n`. -/
theorem rpow_two_thirds_sqrt_cube (n : ℕ) : ((√(n : ℝ)) ^ 3) ^ ((2 : ℝ) / 3) = n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg _),
    show ((3 : ℕ) : ℝ) * (2 / 3) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    Real.sq_sqrt (Nat.cast_nonneg _)]

/-- `((√n)³)^{1/3} = √n`. -/
theorem rpow_one_third_sqrt_cube (n : ℕ) : ((√(n : ℝ)) ^ 3) ^ ((1 : ℝ) / 3) = √(n : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg _)]
  norm_num

/-- `((√n)³)^{-1/3} = (√n)⁻¹`. -/
theorem rpow_neg_one_third_sqrt_cube (n : ℕ) :
    ((√(n : ℝ)) ^ 3) ^ (-(1 : ℝ) / 3) = (√(n : ℝ))⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg _)]
  norm_num
  exact Real.rpow_neg_one _

/-- Under (W) and (R3), `‖R_n‖_{L¹(0,1)} = ∫_0^1 R_n → 0` in probability. -/
theorem remainder_tendstoInMeasure_of_C3 (hX : IIDSample μ P X) (hW : CondW μ)
    (hC3 : CondC3 μ) :
    TendstoInMeasure P (fun n ω => ∫ u in Ioo 0 1, remainderProc μ (fun i => X i ω) n u) atTop
      (fun _ => 0) := by
  have := hX.isProbabilityMeasure
  have hb := isCDF_cdf μ
  obtain ⟨h1, h2, h3, -⟩ := hb.tendsto_of_integrableOn_intSurvivalFn_sq (condC3_iff.mp hC3)
  set F : ℝ → ℝ := ⇑(cdf μ) with hFdef
  set A : ℝ := ∫ x in Iic 0, F x with hAdef
  -- `t_n = (√n)³ = n^{3/2}`
  have hsq : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have htn : Tendsto (fun n : ℕ => (√(n : ℝ)) ^ 3) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp hsq
  -- the bad event: `n F̄(t_n) = t_n^{2/3} F̄(t_n) → 0`
  have ha : Tendsto (fun n : ℕ => (n : ℝ) * (1 - F ((√(n : ℝ)) ^ 3))) atTop (𝓝 0) := by
    refine (h1.comp htn).congr fun n => ?_
    simp only [Function.comp, rpow_two_thirds_sqrt_cube]
  -- the expectation bound
  have hinv : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsq
  have hbn : Tendsto (fun n : ℕ => (2 * √(n : ℝ))⁻¹ * (A + intSurvivalFn F ((√(n : ℝ)) ^ 3) +
      n * ∫ x in Ioi ((√(n : ℝ)) ^ 3), (1 - F x) ^ 2)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ => A / 2 * (√(n : ℝ))⁻¹ +
        1 / 2 * (((√(n : ℝ)) ^ 3) ^ (-(1 : ℝ) / 3) * intSurvivalFn F ((√(n : ℝ)) ^ 3)) +
        1 / 2 * (((√(n : ℝ)) ^ 3) ^ ((1 : ℝ) / 3) *
          ∫ x in Ioi ((√(n : ℝ)) ^ 3), (1 - F x) ^ 2)) atTop (𝓝 0) := by
      have := ((hinv.const_mul (A / 2)).add ((h2.comp htn).const_mul (1 / 2))).add
        ((h3.comp htn).const_mul (1 / 2))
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
  -- conclude
  refine tendstoInMeasure_of_ne_top fun ε hε hεtop => ?_
  have hup : Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ) * (1 - F ((√(n : ℝ)) ^ 3))) +
      ENNReal.ofReal ((2 * √(n : ℝ))⁻¹ * (A + intSurvivalFn F ((√(n : ℝ)) ^ 3) +
        n * ∫ x in Ioi ((√(n : ℝ)) ^ 3), (1 - F x) ^ 2)) / ε) atTop (𝓝 0) := by
    have e1 := ENNReal.tendsto_ofReal ha
    have e2 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hbn)
      (Or.inr (ENNReal.inv_ne_top.mpr hε.ne'))
    rw [ENNReal.ofReal_zero] at e1 e2
    rw [zero_mul] at e2
    simpa [div_eq_mul_inv] using e1.add e2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun n => by simp) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have htpos : 0 < (√(n : ℝ)) ^ 3 :=
    pow_pos (Real.sqrt_pos.mpr (by exact_mod_cast hn)) 3
  have he : ∀ ω, edist (∫ u in Ioo 0 1, remainderProc μ (fun i => X i ω) n u)
      ((fun _ : Ω => (0 : ℝ)) ω) =
      ENNReal.ofReal (∫ u in Ioo 0 1, remainderProc μ (fun i => X i ω) n u) := by
    intro ω
    rw [edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg
      (setIntegral_nonneg measurableSet_Ioo fun u _ => remainderProc_nonneg μ _ n u)]
  simp_rw [he]
  exact measure_remainder_ge_le hX hW hn htpos hε.ne' hεtop

/-- Under (W) and (R2), `‖R_n‖_{L¹(0,1)} = ∫_0^1 R_n → 0` in probability. Proved by reduction
to the (R3) case via (R2) ⇒ (R3). -/
theorem remainder_tendstoInMeasure_of_C2 (hX : IIDSample μ P X) (hW : CondW μ)
    (hC2 : CondC2 μ) :
    TendstoInMeasure P (fun n ω => ∫ u in Ioo 0 1, remainderProc μ (fun i => X i ω) n u) atTop
      (fun _ => 0) :=
  have := hX.isProbabilityMeasure
  remainder_tendstoInMeasure_of_C3 hX hW (condC2_imp_condC3 hC2)

end Remainder

end QuantileProcess.IntegratedQuantile
