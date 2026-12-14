/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.BootstrapRemainder
import QuantileProcess.IntegratedQuantile.TailsL1Linear

/-!
# A common bound for the remainder of the sample and of the bootstrap

For `G ∈ {F_n, F_n^*}`, with `‖R_n^G‖₁ = (√n/2) ∫ (G - F)²`, and for every `t, ε > 0`,
`P(‖R_n^G‖₁ > ε + (√n/2) ∫_t^∞ F̄²) ≤ n F̄(t) + (E X₋ + K(t)) / (ε √n)`. For the bootstrap the
probability is under the joint law of the sample and the resample: `E[P*(·)]`, with `P*` the
uniform law over the resampling index maps (`bootMean`).

* `integral_remainderProc_eq`: `‖R_n‖₁ = ∫_0^1 R_n = (√n/2) ∫ (F_n - F)²` under (W), `n ≥ 1`.
* `measure_remainder_gt_tail_le`: the bound for `G = F_n`.
* `integral_bootMean_ite_tail_le`: the bound for `G = F_n^*`.
* `tendsto_bootMean_remainder_of_C3`: the bootstrap remainder is negligible under (W) and (R3),
  without `E[X₋²] < ∞`; `tendsto_bootMean_remainder` assumes `E K(X)² < ∞`, that is
  `E[X₋²] < ∞` and (R3).

`measure_remainder_ge_le` and `integral_bootMean_ite_le` bound the probability of
`{‖R_n^G‖₁ ≥ ε}` and keep the tail term `(√n/2) ∫_t^∞ F̄²` inside the Markov bound; here it is
moved into the threshold.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

/-! ### Deterministic steps -/

/-- If `G = 1` on `(t, ∞)` and `(G - F)²` is integrable, then
`∫ (G - F)² = ∫_{x ≤ t} (G - F)² + ∫_t^∞ (1 - F)²`, in `[0, ∞]`. -/
theorem ofReal_integral_sq_split {G F : ℝ → ℝ} {t : ℝ} (hG1 : ∀ x, t < x → G x = 1)
    (hint : Integrable fun x => (G x - F x) ^ 2)
    (hI : IntegrableOn (fun x => (1 - F x) ^ 2) (Ioi t)) :
    ENNReal.ofReal (∫ x, (G x - F x) ^ 2) =
      (∫⁻ x in Iic t, ENNReal.ofReal ((G x - F x) ^ 2)) +
        ENNReal.ofReal (∫ x in Ioi t, (1 - F x) ^ 2) := by
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => sq_nonneg _),
    ← lintegral_add_compl (μ := volume) (fun x => ENNReal.ofReal ((G x - F x) ^ 2))
      (measurableSet_Iic : MeasurableSet (Iic t)), compl_Iic,
    ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun x => sq_nonneg _)]
  congr 1
  refine setLIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi t)) fun x hx => ?_
  rw [hG1 x hx]

/-- The pointwise step of (3.6): if `ofReal Q = H + ofReal J` with `J ≥ 0` and
`ε + s J < s Q` with `s, ε > 0`, then `1 ≤ (s/ε) H`. -/
theorem one_le_of_split {Q J ε s : ℝ} {H : ℝ≥0∞} (hε : 0 < ε) (hs : 0 < s) (hJ : 0 ≤ J)
    (hsplit : ENNReal.ofReal Q = H + ENNReal.ofReal J) (hlt : ε + s * J < s * Q) :
    ENNReal.ofReal 1 ≤ ENNReal.ofReal (s / ε) * H := by
  have hH : H = ENNReal.ofReal (Q - J) := by
    rw [ENNReal.ofReal_sub _ hJ, hsplit, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  rw [hH, ← ENNReal.ofReal_mul (div_nonneg hs.le hε.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_mul_eq_mul_div, one_le_div hε]
  nlinarith

/-- `s/ε · (2/n) · B = B/(ε √n)` for `s = √n/2`. -/
theorem sqrt_div_two_div_mul {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    √(n : ℝ) / 2 / ε * (2 / n * B) = B / (ε * √(n : ℝ)) := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hns : (n : ℝ) = √(n : ℝ) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
  obtain ⟨r, hr⟩ : ∃ r, r = √(n : ℝ) := ⟨_, rfl⟩
  rw [← hr] at hs hns ⊢
  rw [hns]
  field_simp

section Deterministic

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- `‖R_n‖₁ = ∫_0^1 R_n = (√n/2) ∫ (F_n - F)²` under (W), for `n ≥ 1`. -/
theorem integral_remainderProc_eq (hW : CondW μ) (y : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    ∫ u in Ioo 0 1, remainderProc μ y n u =
      √(n : ℝ) / 2 * ∫ x, (empCdf y n x - cdf μ x) ^ 2 := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hE := integrable_empProc_sq hW y hn
  have hsq : ∀ x, empProc μ y n x ^ 2 =
      n * (empCdf y n x - cdf μ x) ^ 2 := fun x => by
    rw [empProc, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have h1 : ∫ x, empProc μ y n x ^ 2 =
      n * ∫ x, (empCdf y n x - cdf μ x) ^ 2 := by
    simp_rw [hsq]
    rw [integral_const_mul]
  have hnn1 : 0 ≤ ∫ u in Ioo 0 1, remainderProc μ y n u :=
    setIntegral_nonneg measurableSet_Ioo fun u _ => remainderProc_nonneg μ y n u
  have hnn2 : 0 ≤ ∫ x, (empCdf y n x - cdf μ x) ^ 2 :=
    integral_nonneg fun x => sq_nonneg _
  have key : ENNReal.ofReal (∫ u in Ioo 0 1, remainderProc μ y n u) =
      ENNReal.ofReal ((2 * √(n : ℝ))⁻¹ * ∫ x, empProc μ y n x ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_remainderProc hW y hn)
      (ae_of_all _ fun u => remainderProc_nonneg μ y n u), lintegral_remainderProc hW.1 y hn,
      ENNReal.ofReal_mul (by positivity),
      ofReal_integral_eq_lintegral_ofReal hE (ae_of_all _ fun x => sq_nonneg _)]
  rw [ENNReal.ofReal_eq_ofReal_iff hnn1 (mul_nonneg (by positivity)
    (integral_nonneg fun x => sq_nonneg _)), h1] at key
  rw [key]
  have hns : (n : ℝ) = √(n : ℝ) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
  obtain ⟨r, hr⟩ : ∃ r, r = √(n : ℝ) := ⟨_, rfl⟩
  rw [← hr] at hs hns ⊢
  rw [hns]
  field_simp

/-- `E X₋ = ∫_{-∞}^0 F`. -/
theorem integral_negPart_eq_integral_Iic (hW : CondW μ) :
    ∫ x in Iic 0, cdf μ x = ∫ y, max (-y) 0 ∂μ := by
  rw [integral_Iic_cdf_eq hW.1 0]
  simp_rw [zero_sub]

/-- `∫_{x ≤ t} F F̄ ≤ E X₋ + K(t)` in `[0, ∞]`, for `t > 0`. -/
theorem lintegral_Iic_cdf_mul_fbar_le (hW : CondW μ) {t : ℝ} (ht : 0 < t) :
    ∫⁻ x in Iic t, ENNReal.ofReal (cdf μ x * (1 - cdf μ x)) ≤
      ENNReal.ofReal (∫ y, max (-y) 0 ∂μ) + ENNReal.ofReal (intSurvivalFn (cdf μ) t) := by
  have hb := isCDF_cdf μ
  set F := cdf μ with hFdef
  have hA : IntegrableOn F (Iic 0) := integrableOn_cdf_Iic hW.1 0
  rw [← Iic_union_Ioc_eq_Iic ht.le, ← integral_negPart_eq_integral_Iic hW]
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

end Deterministic

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} {X : ℕ → Ω → ℝ}

/-- **The remainder bound for `G = F_n`**: under (W), for `n ≥ 1` and `t, ε > 0`,
`P(‖R_n‖₁ > ε + (√n/2) ∫_t^∞ F̄²) ≤ n F̄(t) + (E X₋ + K(t)) / (ε √n)`. -/
theorem measure_remainder_gt_tail_le (hX : IIDSample μ P X) (hW : CondW μ) {n : ℕ} (hn : 0 < n)
    {t : ℝ} (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) :
    P {ω | ε + √(n : ℝ) / 2 * ∫ x in Ioi t, (1 - cdf μ x) ^ 2 <
        ∫ u in Ioo 0 1, remainderProc μ (fun i => X i ω) n u} ≤
      ENNReal.ofReal (n * (1 - cdf μ t)) +
        ENNReal.ofReal ((∫ y, max (-y) 0 ∂μ + intSurvivalFn (cdf μ) t) /
          (ε * √(n : ℝ))) := by
  have := hX.isProbabilityMeasure
  have hb := isCDF_cdf μ
  set F := cdf μ with hFdef
  set s : ℝ := √(n : ℝ) / 2 with hsdef
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hs : 0 < s := by positivity
  set J : ℝ := ∫ x in Ioi t, (1 - F x) ^ 2 with hJdef
  have hJ : 0 ≤ J := setIntegral_nonneg measurableSet_Ioi fun x _ => sq_nonneg _
  have hI : IntegrableOn (fun x => (1 - F x) ^ 2) (Ioi t) :=
    (integrableOn_one_sub_cdf_sq_Ici hW t).mono_set Ioi_subset_Ici_self
  set A : ℝ := ∫ y, max (-y) 0 ∂μ with hAdef
  have hA0 : 0 ≤ A := integral_nonneg fun y => le_max_right _ _
  have hK0 : 0 ≤ intSurvivalFn F t := hb.intSurvivalFn_nonneg ht.le
  -- the dominating variable
  set h : Ω → ℝ → ℝ≥0∞ := fun ω x =>
    ENNReal.ofReal ((empCdf (fun i => X i ω) n x - F x) ^ 2) with hhdef
  have hhm : Measurable (Function.uncurry h) :=
    ENNReal.measurable_ofReal.comp (((Core.measurable_empCdf_uncurry hX.measurable n).sub
      (hb.mono.measurable.comp measurable_snd)).pow_const 2)
  set V : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (s / ε) * ∫⁻ x in Iic t, h ω x with hVdef
  have hVm : Measurable V :=
    measurable_const.mul (hhm.lintegral_prod_right' (ν := volume.restrict (Iic t)))
  set S := {ω | ∃ i < n, t < X i ω} with hSdef
  have hsub : {ω | ε + s * J < ∫ u in Ioo 0 1, remainderProc μ (fun i => X i ω) n u} ⊆
      S ∪ {ω | ENNReal.ofReal 1 ≤ V ω} := by
    intro ω hω
    by_cases hS : ω ∈ S
    · exact Or.inl hS
    right
    have hG : ∀ i < n, X i ω ≤ t := by
      intro i hi
      by_contra hc
      exact hS ⟨i, hi, not_le.mp hc⟩
    have hω' : ε + s * J < s * ∫ x, (empCdf (fun i => X i ω) n x - F x) ^ 2 := by
      have := hω
      simp only [mem_ofPred_eq] at this
      rwa [integral_remainderProc_eq hW _ hn] at this
    by_cases hint : Integrable fun x => (empCdf (fun i => X i ω) n x - F x) ^ 2
    · have hsplit := ofReal_integral_sq_split (G := empCdf (fun i => X i ω) n) (F := F)
        (fun x hx => empCdf_eq_one_of_le hn fun i hi => (hG i hi).trans hx.le) hint hI
      exact one_le_of_split hε hs hJ (hsplit.trans (by simp only [hhdef, hJdef])) hω'
    · rw [integral_undef hint, mul_zero] at hω'
      exfalso
      nlinarith
  -- the expectation of `V`
  have hk : ∀ x, ∫⁻ ω, h ω x ∂P =
      ENNReal.ofReal ((n : ℝ)⁻¹) * ENNReal.ofReal (F x * (1 - F x)) := by
    intro x
    simp only [hhdef]
    rw [← lintegral_empProc_sq hX hn x, ← lintegral_const_mul' _ _
      ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ω => ?_
    rw [← ENNReal.ofReal_mul (by positivity), empProc, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _), ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hEV : ∫⁻ ω, V ω ∂P ≤
      ENNReal.ofReal ((A + intSurvivalFn F t) / (ε * √(n : ℝ))) := by
    have hlm : Measurable fun ω => ∫⁻ x in Iic t, h ω x :=
      hhm.lintegral_prod_right' (ν := volume.restrict (Iic t))
    simp only [hVdef]
    rw [lintegral_const_mul _ hlm, lintegral_lintegral_swap hhm.aemeasurable,
      lintegral_congr hk, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal (s / ε) * (ENNReal.ofReal ((n : ℝ)⁻¹) *
          ∫⁻ x in Iic t, ENNReal.ofReal (F x * (1 - F x)))
        ≤ ENNReal.ofReal (s / ε) * (ENNReal.ofReal ((n : ℝ)⁻¹) *
          (ENNReal.ofReal A + ENNReal.ofReal (intSurvivalFn F t))) := by
          gcongr
          exact lintegral_Iic_cdf_mul_fbar_le hW ht
      _ = ENNReal.ofReal (s / ε * ((n : ℝ)⁻¹ * (A + intSurvivalFn F t))) := by
          rw [← ENNReal.ofReal_add hA0 hK0, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal ((A + intSurvivalFn F t) / (ε * √(n : ℝ))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have e2 : s / ε * ((n : ℝ)⁻¹ * (A + intSurvivalFn F t)) =
              (A + intSurvivalFn F t) / (ε * √(n : ℝ)) / 2 := by
            have := sqrt_div_two_div_mul hn hε (A + intSurvivalFn F t)
            rw [hsdef, ← this]
            ring
          rw [e2]
          have : 0 ≤ (A + intSurvivalFn F t) / (ε * √(n : ℝ)) := by positivity
          linarith
  calc P {ω | ε + s * J < ∫ u in Ioo 0 1, remainderProc μ (fun i => X i ω) n u}
      ≤ P (S ∪ {ω | ENNReal.ofReal 1 ≤ V ω}) := measure_mono hsub
    _ ≤ P S + P {ω | ENNReal.ofReal 1 ≤ V ω} := measure_union_le _ _
    _ ≤ n * ENNReal.ofReal (1 - F t) + ∫⁻ ω, V ω ∂P := by
        refine add_le_add (measure_exists_lt_le hX n t) ?_
        calc P {ω | ENNReal.ofReal 1 ≤ V ω} ≤ (∫⁻ ω, V ω ∂P) / ENNReal.ofReal 1 :=
              meas_ge_le_lintegral_div hVm.aemeasurable (by simp) ENNReal.ofReal_ne_top
          _ = ∫⁻ ω, V ω ∂P := by rw [ENNReal.ofReal_one, div_one]
    _ ≤ _ := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        gcongr

/-- **The remainder bound for `G = F_n^*`**: under (W), for `n ≥ 1` and `t, ε > 0`, under the
joint law of the sample and the resample,
`P(‖R_n^{F_n^*}‖₁ > ε + (√n/2) ∫_t^∞ F̄²) ≤ n F̄(t) + (E X₋ + K(t)) / (ε √n)`, where
`‖R_n^{F_n^*}‖₁ = (√n/2) ∫ (F_n^* - F)²` (`lintegral_pathwise_remainder`). -/
theorem integral_bootMean_ite_tail_le (hX : IIDSample μ P X) (hW : CondW μ) {n : ℕ} (hn : 0 < n)
    {t : ℝ} (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) :
    ∫ ω, bootMean n (fun I =>
      if ε + √(n : ℝ) / 2 * ∫ x in Ioi t, (1 - cdf μ x) ^ 2 <
        √(n : ℝ) / 2 * ∫ s, (empCdf (resample (fun i => X i ω) n I) n s -
          cdf μ s) ^ 2 then 1 else 0) ∂P ≤
      n * (1 - cdf μ t) +
        (∫ y, max (-y) 0 ∂μ + intSurvivalFn (cdf μ) t) / (ε * √(n : ℝ)) := by
  have := hX.isProbabilityMeasure
  have hb := isCDF_cdf μ
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnR
  set F := cdf μ with hFdef
  set s : ℝ := √(n : ℝ) / 2 with hsdef
  have hs : 0 < s := by positivity
  set c : ℝ := s / ε with hcdef
  have hc0 : 0 ≤ c := by positivity
  set N : ℝ := (Fintype.card (Fin n → Fin n) : ℝ) with hNdef
  have hN0 : 0 < N := by rw [hNdef]; exact_mod_cast Fintype.card_pos
  set A : ℝ := ∫ y, max (-y) 0 ∂μ with hAdef
  set J : ℝ := ∫ x in Ioi t, (1 - F x) ^ 2 with hJdef
  have hA0 : 0 ≤ A := integral_nonneg fun ω => le_max_right _ _
  have hK0 : 0 ≤ intSurvivalFn F t := hb.intSurvivalFn_nonneg ht.le
  have hJ : 0 ≤ J := setIntegral_nonneg measurableSet_Ioi fun x _ => sq_nonneg _
  have hI : IntegrableOn (fun x => (1 - F x) ^ 2) (Ioi t) :=
    (integrableOn_one_sub_cdf_sq_Ici hW t).mono_set Ioi_subset_Ici_self
  have hGb : ∀ ω (I : Fin n → Fin n) x,
      0 ≤ empCdf (resample (fun i => X i ω) n I) n x ∧
        empCdf (resample (fun i => X i ω) n I) n x ≤ 1 := fun ω I x =>
    ⟨(isCDF_empCdf _ hn).nonneg x, (isCDF_empCdf _ hn).le_one x⟩
  -- the dominating variable
  set h : (Fin n → Fin n) → Ω → ℝ → ℝ≥0∞ := fun I ω x =>
    ENNReal.ofReal ((empCdf (resample (fun i => X i ω) n I) n x - F x) ^ 2) with hhdef
  have hhm : ∀ I, Measurable (Function.uncurry (h I)) := fun I =>
    ENNReal.measurable_ofReal.comp (measurable_resample_sq_uncurry μ hX.measurable n I)
  set Φ : Ω → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal N⁻¹ * ∑ I, ENNReal.ofReal c * ∫⁻ x in Iic t, h I ω x with hΦdef
  have hΦm : Measurable Φ := measurable_const.mul (Finset.measurable_sum _ fun I _ =>
    measurable_const.mul ((hhm I).lintegral_prod_right' (ν := volume.restrict (Iic t))))
  set S := {ω | ∃ i < n, t < X i ω} with hSdef
  -- the pointwise bound
  have hpt : ∀ ω, ENNReal.ofReal (bootMean n (fun I =>
      if ε + s * J < s * ∫ x, (empCdf (resample (fun i => X i ω) n I) n x - F x) ^ 2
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
      · have hG1 : ∀ x, t < x → empCdf (resample (fun i => X i ω) n I) n x = 1 := by
          intro x hx
          refine empCdf_eq_one_of_le hn fun k hk => ?_
          simp only [resample, hk, dite_true]
          exact (hG _ (I ⟨k, hk⟩).isLt).trans hx.le
        by_cases hint : Integrable
            (fun x => (empCdf (resample (fun i => X i ω) n I) n x - F x) ^ 2)
        · exact one_le_of_split hε hs hJ ((ofReal_integral_sq_split hG1 hint hI).trans
            (by simp only [hhdef, hJdef])) hlt
        · rw [integral_undef hint, mul_zero] at hlt
          exfalso
          nlinarith
      · simp
  -- the expectation of `Φ`
  have hk : ∀ x, ∑ I, ∫⁻ ω, h I ω x ∂P = ENNReal.ofReal N *
      ENNReal.ofReal ((2 - 1 / n) * F x * (1 - F x) / n) := by
    intro x
    simp only [hhdef]
    · have hQi : ∀ I : Fin n → Fin n, Integrable
          (fun ω => (empCdf (resample (fun i => X i ω) n I) n x - F x) ^ 2) P := by
        intro I
        refine Integrable.of_bound ((measurable_resample_sq_uncurry μ hX.measurable n I).comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
          (ae_of_all _ fun ω => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one, abs_le]
        obtain ⟨h0, h1⟩ := hGb ω I x
        constructor <;> linarith [hb.nonneg x, hb.le_one x]
      rw [Finset.sum_congr rfl fun I _ => (ofReal_integral_eq_lintegral_ofReal (hQi I)
        (ae_of_all _ fun ω => sq_nonneg _)).symm,
        ← ENNReal.ofReal_sum_of_nonneg fun I _ => integral_nonneg fun ω => sq_nonneg _,
        ← integral_finsetSum _ fun I _ => hQi I, ← ENNReal.ofReal_mul hN0.le]
      congr 1
      have e : ∀ ω, ∑ I : Fin n → Fin n,
          (empCdf (resample (fun i => X i ω) n I) n x - F x) ^ 2 =
          N * bootMean n (fun I => (empCdf (resample (fun i => X i ω) n I) n x - F x) ^ 2) := by
        intro ω
        rw [bootMean, ← hNdef, mul_inv_cancel_left₀ hN0.ne']
      simp_rw [e]
      rw [integral_const_mul, hFdef, integral_bootMean_sq hX hn x]
  have hkint : ∫⁻ x in Iic t, ENNReal.ofReal ((2 - 1 / n) * F x * (1 - F x) / n) ≤
      ENNReal.ofReal (2 / n * (A + intSurvivalFn F t)) := by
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
      _ ≤ ENNReal.ofReal (2 / n) * (ENNReal.ofReal A + ENNReal.ofReal (intSurvivalFn F t)) := by
          gcongr
          exact lintegral_Iic_cdf_mul_fbar_le hW ht
      _ = ENNReal.ofReal (2 / n * (A + intSurvivalFn F t)) := by
          rw [← ENNReal.ofReal_add hA0 hK0, ← ENNReal.ofReal_mul (by positivity)]
  have hEΦ : ∫⁻ ω, Φ ω ∂P ≤ ENNReal.ofReal (c * (2 / n * (A + intSurvivalFn F t))) := by
    have hm1 : ∀ I, Measurable fun ω => ∫⁻ x in Iic t, h I ω x := fun I =>
      (hhm I).lintegral_prod_right' (ν := volume.restrict (Iic t))
    simp only [hΦdef]
    simp_rw [← Finset.mul_sum]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finsetSum' _ fun I _ => (hm1 I).aemeasurable,
      Finset.sum_congr rfl fun I _ => lintegral_lintegral_swap (hhm I).aemeasurable,
      ← lintegral_finsetSum' (f := fun I x => ∫⁻ ω, h I ω x ∂P) _
        fun I _ => ((hhm I).lintegral_prod_left' (μ := P)).aemeasurable,
      lintegral_congr hk, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc _ ≤ ENNReal.ofReal N⁻¹ * (ENNReal.ofReal c *
          (ENNReal.ofReal N * ENNReal.ofReal (2 / n * (A + intSurvivalFn F t)))) := by gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul hN0.le, ← ENNReal.ofReal_mul hc0,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hN0.le)]
          congr 1
          field_simp
  -- conclude
  have hfm := measurable_bootMean_ite μ hX.measurable n (ε + s * J)
  have hnn : ∀ ω, 0 ≤ bootMean n (fun I =>
      if ε + s * J < √(n : ℝ) / 2 * ∫ x, (empCdf (resample (fun i => X i ω) n I) n x - F x) ^ 2
        then (1 : ℝ) else 0) := fun ω =>
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun I _ => by split_ifs <;> norm_num)
  have hfinal : c * (2 / n * (A + intSurvivalFn F t)) = (A + intSurvivalFn F t) / (ε * √(n : ℝ)) :=
    sqrt_div_two_div_mul hn hε _
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hfm.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by
    have : 0 ≤ 1 - F t := hb.fbar_nonneg t
    positivity) ?_
  calc _ ≤ ∫⁻ ω, (S.indicator 1 ω + Φ ω) ∂P := lintegral_mono hpt
    _ = ∫⁻ ω, S.indicator 1 ω ∂P + ∫⁻ ω, Φ ω ∂P := lintegral_add_right _ hΦm
    _ ≤ n * ENNReal.ofReal (1 - F t) + ENNReal.ofReal (c * (2 / n * (A + intSurvivalFn F t))) :=
        add_le_add ((lintegral_indicator_one_le S).trans (measure_exists_lt_le hX n t)) hEΦ
    _ = _ := by
        rw [hfinal, ENNReal.ofReal_add (by have := hb.fbar_nonneg t; positivity) (by positivity),
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- **Bootstrap negligibility under (W) and (R3)**: the bootstrap remainder
`‖R_n^{F_n^*}‖₁ = (√n/2) ∫ (F_n^* - F)²` tends to `0` in probability under the joint law of the
data and the resample. `E[X₋²] < ∞` is not assumed. -/
theorem tendsto_bootMean_remainder_of_C3 (hX : IIDSample μ P X) (hW : CondW μ) (hC3 : CondC3 μ)
    {ε : ℝ} (hε : 0 < ε) :
    (∀ n, Measurable fun ω => bootMean n fun I =>
      if ε < √(n : ℝ) / 2 * ∫ t, (empCdf (resample (fun i => X i ω) n I) n t -
        cdf μ t) ^ 2 then 1 else 0) ∧
    Tendsto (fun n => ∫ ω, bootMean n (fun I =>
      if ε < √(n : ℝ) / 2 * ∫ t, (empCdf (resample (fun i => X i ω) n I) n t -
        cdf μ t) ^ 2 then 1 else 0) ∂P) atTop (𝓝 0) := by
  refine ⟨fun n => measurable_bootMean_ite μ hX.measurable n ε, ?_⟩
  have := hX.isProbabilityMeasure
  have hb := isCDF_cdf μ
  obtain ⟨h1, h2, h3, -⟩ := hb.tendsto_of_integrableOn_intSurvivalFn_sq (condC3_iff.mp hC3)
  set F := cdf μ with hFdef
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
  exact integral_bootMean_ite_le hX hW hn htpos hε

end QuantileProcess.IntegratedQuantile
