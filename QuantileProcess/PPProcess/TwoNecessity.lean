/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.PPProcess.TwoSample
import QuantileProcess.PPProcess.Necessity

/-!
# Lemma 3 and Theorem 3 with two sample sizes

With `F_m` from `X₁, …, X_m` and `Q_n` from `Y₁, …, Y_n`:

* `ofReal_setNorm_ppProc2_le`: `√n ‖F_m ∘ Q_n - R‖₁ ≤ √n ‖F_m - F‖_∞ + √n ‖H_n - H‖_∞`.
* `lintegral_sq_ppProc2_le` (Lemma 3): if `√n ≤ K √m`, then
  `E (√n ‖F_m ∘ Q_n - R‖₁)² ≤ 2 (K² + 1) ksSqBound`.
* `absolutelyContinuousOnInterval_ppCurve2` (Theorem 3): if `√n ≤ K √m(n)` eventually and the
  two-sample P–P process converges in distribution in `L¹(0, 1)`, then `R` is absolutely
  continuous. The proof is the single-sample one, with the constant `κ` multiplied by `K`.

Only the marginals enter: the two samples need not be independent here.
-/

namespace QuantileProcess.PPProcess

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
  QuantileProcess.QuantileL1
open scoped ENNReal

variable (μX μY : Measure ℝ) [IsProbabilityMeasure μY]

/-- `√n ‖F_m ∘ Q_n - R‖₁ ≤ √n ‖F_m - F‖_∞ + √n ‖H_n - H‖_∞`. -/
theorem ofReal_setNorm_ppProc2_le (x y : ℕ → ℝ) (m n : ℕ) :
    ENNReal.ofReal (setNorm univ (ppProc2 μX μY x y m n)) ≤
      ENNReal.ofReal (√(n : ℝ) * ⨆ t, |empCdf x m t - cdf μX t|) +
      ENNReal.ofReal (√(n : ℝ) *
        ⨆ t, |empCdf (fun i => cdf μX (y i)) n t - cdf (μY.map (cdf μX)) t|) := by
  set DF := ⨆ t, |empCdf x m t - cdf μX t| with hDF
  set DH := ⨆ t, |empCdf (fun i => cdf μX (y i)) n t - cdf (μY.map (cdf μX)) t| with hDH
  have hDF0 : 0 ≤ DF := Real.iSup_nonneg fun _ => abs_nonneg _
  have hDH0 : 0 ≤ DH := Real.iSup_nonneg fun _ => abs_nonneg _
  rw [ofReal_setNorm, Measure.restrict_univ]
  have e1 : ∫⁻ u, ‖(ppProc2 μX μY x y m n : ℝ → ℝ) u‖ₑ ∂unifP =
      ENNReal.ofReal √(n : ℝ) * ∫⁻ u, ‖ppPlot2 x y m n u - ppCurve μX μY u‖ₑ ∂unifP := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ((coeFn_ppProc2 μX μY x y m n).mono fun u hu => ?_)
    dsimp only
    rw [hu, enorm_mul, Real.enorm_of_nonneg (Real.sqrt_nonneg _)]
  rw [e1, ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ← mul_add]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  gcongr
  have hH : ∫⁻ u, ‖cdf μX (empQuantile y n u) - ppCurve μX μY u‖ₑ ∂unifP ≤
      ENNReal.ofReal DH := by
    calc ∫⁻ u, ‖cdf μX (empQuantile y n u) - ppCurve μX μY u‖ₑ ∂unifP
        = ∫⁻ u in Ioo 0 1, ‖quantileFn (empCdf (fun i => cdf μX (y i)) n) u
            - quantileFn (cdf (μY.map (cdf μX))) u‖ₑ := by
          refine lintegral_congr_ae ?_
          filter_upwards [quantile_map_ae_eq μX μY, ae_restrict_mem measurableSet_Ioo]
            with u h1 hu
          rw [← h1, ← empQuantile_comp (cdf μX).mono y hn hu]
          rfl
      _ = ∫⁻ t, ‖empCdf (fun i => cdf μX (y i)) n t - cdf (μY.map (cdf μX)) t‖ₑ :=
          lintegral_quantileFn_sub_eq (isCDF_empCdf _ hn) (isCDF_cdf _)
      _ ≤ ∫⁻ t, (Ico (0 : ℝ) 1).indicator (fun _ => ENNReal.ofReal DH) t := by
          refine lintegral_mono fun t => ?_
          by_cases ht : t ∈ Ico (0 : ℝ) 1
          · rw [indicator_of_mem ht, ← ofReal_norm, Real.norm_eq_abs]
            exact ENNReal.ofReal_le_ofReal
              (le_ciSup (bddAbove_abs_empCdf_sub (fun i => cdf μX (y i)) n _) t)
          rw [indicator_of_notMem ht, nonpos_iff_eq_zero, enorm_eq_zero, sub_eq_zero]
          rw [mem_Ico, not_and_or, not_le, not_lt] at ht
          rcases ht with ht | ht
          · rw [empCdf_eq_zero_of_lt fun i _ => ht.trans_le (cdf_nonneg μX (y i)),
              cdf_map_cdf_eq, show cdf μX ⁻¹' Iic t = ∅ from
                eq_empty_of_forall_notMem fun z (hz : cdf μX z ≤ t) =>
                  absurd (cdf_nonneg μX z) (not_le.mpr (hz.trans_lt ht)),
              measureReal_empty]
          · rw [empCdf_eq_one_of_le hn fun i _ => (cdf_le_one μX (y i)).trans ht,
              cdf_map_cdf_eq, show cdf μX ⁻¹' Iic t = univ from
                eq_univ_of_forall fun z => ((cdf_le_one μX z).trans ht : cdf μX z ≤ t),
              probReal_univ]
      _ = ENNReal.ofReal DH := by
          rw [lintegral_indicator_const measurableSet_Ico, Real.volume_Ico, sub_zero,
            ENNReal.ofReal_one, mul_one]
  calc ∫⁻ u, ‖ppPlot2 x y m n u - ppCurve μX μY u‖ₑ ∂unifP
      ≤ ∫⁻ u, (ENNReal.ofReal DF + ‖cdf μX (empQuantile y n u) - ppCurve μX μY u‖ₑ) ∂unifP := by
        refine setLIntegral_mono' measurableSet_Ioo fun u hu => ?_
        rw [ppPlot2_of_mem x y m n hu, show empCdf x m (empQuantile y n u) - ppCurve μX μY u =
          (empCdf x m (empQuantile y n u) - cdf μX (empQuantile y n u)) +
            (cdf μX (empQuantile y n u) - ppCurve μX μY u) by ring]
        refine (enorm_add_le _ _).trans (add_le_add ?_ le_rfl)
        rw [← ofReal_norm, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal (le_ciSup (bddAbove_abs_empCdf_sub x m μX) _)
    _ = ENNReal.ofReal DF + ∫⁻ u, ‖cdf μX (empQuantile y n u) - ppCurve μX μY u‖ₑ ∂unifP := by
        rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
          Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
    _ ≤ ENNReal.ofReal DF + ENNReal.ofReal DH := by gcongr

/-- `√n ‖F_m - F‖_∞ ≤ K √m ‖F_m - F‖_∞` when `√n ≤ K √m`. -/
theorem sqrt_sup_le_of_le (x : ℕ → ℝ) {m n : ℕ} {K : ℝ} (hK : √(n : ℝ) ≤ K * √(m : ℝ)) :
    √(n : ℝ) * ⨆ t, |empCdf x m t - cdf μX t| ≤
      K * (√(m : ℝ) * ⨆ t, |empCdf x m t - cdf μX t|) := by
  have h0 : 0 ≤ ⨆ t, |empCdf x m t - cdf μX t| := Real.iSup_nonneg fun _ => abs_nonneg _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hK h0

/-- **Lemma 3 with two sample sizes**: if `√n ≤ K √m`, then
`E (√n ‖F_m ∘ Q_n - R‖₁)² ≤ 2 (K² + 1) ksSqBound`. -/
theorem lintegral_sq_ppProc2_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ} (hX : IIDSample μX P X) (hY : IIDSample μY P Y)
    {m n : ℕ} {K : ℝ} (_hK0 : 0 ≤ K) (hK : √(n : ℝ) ≤ K * √(m : ℝ)) :
    ∫⁻ ω, ENNReal.ofReal (setNorm univ
      (ppProc2 μX μY (fun i => X i ω) (fun i => Y i ω) m n)) ^ 2 ∂P ≤
      ENNReal.ofReal (2 * (K ^ 2 + 1) * ksSqBound) := by
  have hYF := hY.comp_measurable (measurable_cdf_coe μX)
  set SM : Ω → ℝ := fun ω => √(m : ℝ) * ⨆ t, |empCdf (fun i => X i ω) m t - cdf μX t| with hSM
  set SF : Ω → ℝ := fun ω => √(n : ℝ) * ⨆ t, |empCdf (fun i => X i ω) m t - cdf μX t| with hSF
  set SH : Ω → ℝ := fun ω => √(n : ℝ) *
    ⨆ t, |empCdf (fun i => cdf μX (Y i ω)) n t - cdf (μY.map (cdf μX)) t| with hSH
  have hSM0 : ∀ ω, 0 ≤ SM ω := fun ω =>
    mul_nonneg (Real.sqrt_nonneg _) (Real.iSup_nonneg fun _ => abs_nonneg _)
  have hSF0 : ∀ ω, 0 ≤ SF ω := fun ω =>
    mul_nonneg (Real.sqrt_nonneg _) (Real.iSup_nonneg fun _ => abs_nonneg _)
  have hSH0 : ∀ ω, 0 ≤ SH ω := fun ω =>
    mul_nonneg (Real.sqrt_nonneg _) (Real.iSup_nonneg fun _ => abs_nonneg _)
  have hSMm : Measurable SM := (measurable_sup_empCdf hX.measurable m μX).const_mul _
  have hSHm : Measurable SH := (measurable_sup_empCdf hYF.measurable n _).const_mul _
  have hFM : ∀ ω, SF ω ≤ K * SM ω := fun ω => sqrt_sup_le_of_le μX _ hK
  have hpt : ∀ ω, ENNReal.ofReal (setNorm univ
      (ppProc2 μX μY (fun i => X i ω) (fun i => Y i ω) m n)) ^ 2 ≤
      ENNReal.ofReal (2 * K ^ 2) * ENNReal.ofReal (SM ω ^ 2) +
        2 * ENNReal.ofReal (SH ω ^ 2) := by
    intro ω
    have h := ofReal_setNorm_ppProc2_le μX μY (fun i => X i ω) (fun i => Y i ω) m n
    rw [← ENNReal.ofReal_add (hSF0 ω) (hSH0 ω),
      ENNReal.ofReal_le_ofReal_iff (add_nonneg (hSF0 ω) (hSH0 ω))] at h
    have hs0 := setNorm_nonneg univ (ppProc2 μX μY (fun i => X i ω) (fun i => Y i ω) m n)
    have h' := hFM ω
    rw [← ENNReal.ofReal_pow hs0, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hSFK : SF ω ^ 2 ≤ K ^ 2 * SM ω ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (hSF0 ω) h' 2
    nlinarith [hSF0 ω, hSH0 ω, sq_nonneg (SF ω - SH ω)]
  calc ∫⁻ ω, ENNReal.ofReal (setNorm univ
        (ppProc2 μX μY (fun i => X i ω) (fun i => Y i ω) m n)) ^ 2 ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (2 * K ^ 2) * ENNReal.ofReal (SM ω ^ 2) +
          2 * ENNReal.ofReal (SH ω ^ 2)) ∂P := lintegral_mono hpt
    _ = ENNReal.ofReal (2 * K ^ 2) * ∫⁻ ω, ENNReal.ofReal (SM ω ^ 2) ∂P +
          2 * ∫⁻ ω, ENNReal.ofReal (SH ω ^ 2) ∂P := by
        rw [lintegral_add_left ((hSMm.pow_const 2).ennreal_ofReal.const_mul _),
          lintegral_const_mul _ (hSMm.pow_const 2).ennreal_ofReal,
          lintegral_const_mul _ (hSHm.pow_const 2).ennreal_ofReal]
    _ ≤ ENNReal.ofReal (2 * K ^ 2) * ENNReal.ofReal ksSqBound +
          2 * ENNReal.ofReal ksSqBound := by
        gcongr
        · exact lintegral_sq_sqrt_sup_le hX m
        · exact lintegral_sq_sqrt_sup_le hYF n
    _ = ENNReal.ofReal (2 * (K ^ 2 + 1) * ksSqBound) := by
        have hks : 0 ≤ ksSqBound := ksSqBound_nonneg
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

theorem ofReal_setNorm_ppProc2_eq (x y : ℕ → ℝ) (m n : ℕ) (A : Set ℝ) :
    ENNReal.ofReal (setNorm A (ppProc2 μX μY x y m n)) =
      ENNReal.ofReal √(n : ℝ) * ∫⁻ u in A, ‖ppPlot2 x y m n u - ppCurve μX μY u‖ₑ ∂unifP := by
  rw [ofReal_setNorm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae (ae_restrict_of_ae ((coeFn_ppProc2 μX μY x y m n).mono fun u hu => ?_))
  dsimp only
  rw [hu, enorm_mul, Real.enorm_of_nonneg (Real.sqrt_nonneg _)]

/-- `√n ∫_a^b |F ∘ Q_n - R̄| ≤ √n ∫_a^b |F_m ∘ Q_n - R| + (b - a) √n ‖F_m - F‖_∞`. -/
theorem lintegral_quantile_comp_le2 (x y : ℕ → ℝ) (m : ℕ) {n : ℕ} (hn : 0 < n) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) :
    ENNReal.ofReal √(n : ℝ) * ∫⁻ u in Ioo a b,
        ‖empQuantile (fun i => cdf μX (y i)) n u - quantile (μY.map (cdf μX)) u‖ₑ ≤
      ENNReal.ofReal (setNorm (Ioo a b) (ppProc2 μX μY x y m n)) +
        ENNReal.ofReal (b - a) * ENNReal.ofReal (√(n : ℝ) * ⨆ t, |empCdf x m t - cdf μX t|) := by
  set DF := ⨆ t, |empCdf x m t - cdf μX t| with hDF
  have hsub : Ioo a b ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo ha hb
  have hres : ∀ f : ℝ → ℝ≥0∞, ∫⁻ u in Ioo a b, f u ∂unifP = ∫⁻ u in Ioo a b, f u := fun f => by
    rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr hsub]
  rw [ofReal_setNorm_ppProc2_eq, hres]
  have hae : ∀ᵐ u ∂(volume.restrict (Ioo a b)),
      quantile (μY.map (cdf μX)) u = ppCurve μX μY u :=
    ae_restrict_of_ae_restrict_of_subset hsub (quantile_map_ae_eq μX μY)
  calc ENNReal.ofReal √(n : ℝ) * ∫⁻ u in Ioo a b,
        ‖empQuantile (fun i => cdf μX (y i)) n u - quantile (μY.map (cdf μX)) u‖ₑ
      = ENNReal.ofReal √(n : ℝ) * ∫⁻ u in Ioo a b,
          ‖cdf μX (empQuantile y n u) - ppCurve μX μY u‖ₑ := by
        congr 1
        refine lintegral_congr_ae ?_
        filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with u h1 hu
        rw [h1, empQuantile_comp (cdf μX).mono y hn (hsub hu)]
    _ ≤ ENNReal.ofReal √(n : ℝ) * ∫⁻ u in Ioo a b,
          (‖ppPlot2 x y m n u - ppCurve μX μY u‖ₑ + ENNReal.ofReal DF) := by
        refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioo fun u hu => ?_)
        rw [ppPlot2_of_mem x y m n (hsub hu), show cdf μX (empQuantile y n u) - ppCurve μX μY u =
          (empCdf x m (empQuantile y n u) - ppCurve μX μY u) +
            (cdf μX (empQuantile y n u) - empCdf x m (empQuantile y n u)) by ring]
        refine (enorm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [← ofReal_norm, Real.norm_eq_abs, abs_sub_comm]
        exact ENNReal.ofReal_le_ofReal (le_ciSup (bddAbove_abs_empCdf_sub x m μX) _)
    _ = ENNReal.ofReal √(n : ℝ) * (∫⁻ u in Ioo a b, ‖ppPlot2 x y m n u - ppCurve μX μY u‖ₑ) +
          ENNReal.ofReal (b - a) * ENNReal.ofReal (√(n : ℝ) * DF) := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ioo, mul_add,
          ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
        ring

/-- **Theorem 3 with two sample sizes**: if eventually `√n ≤ K √m(n)` and
`√n (F_{m(n)} ∘ Q_n - R)` converges in distribution in `L¹(0, 1)`, then `R` is absolutely
continuous on `[0, 1]`. A Brownian bridge is taken as given. -/
theorem absolutelyContinuousOnInterval_ppCurve2 {μX μY : Measure ℝ} [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ} (hX : IIDSample μX P X) (hY : IIDSample μY P Y)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : ℝ → Ω' → ℝ} (hB : IsBrownianBridge B P') {m : ℕ → ℕ} {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ᶠ n : ℕ in atTop, √(n : ℝ) ≤ K * √(m n : ℝ))
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {Z : Ω'' → L1Unit}
    (hconv : TendstoInDistribution
      (fun n ω => ppProc2 μX μY (fun i => X i ω) (fun i => Y i ω) (m n) n) atTop Z
        (fun _ => P) P'') :
    AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1 := by
  set ν := μY.map (cdf μX) with hνdef
  have hH := isCDF_cdf ν
  have hW := hY.comp_measurable (measurable_cdf_coe μX)
  have hPQ' := lintegral_sqrt_cdf_map_lt_top μX μY
  set C : ℝ≥0∞ := ENNReal.ofReal (2 * (K ^ 2 + 1) * ksSqBound)
  have hC : C ≠ ∞ := ENNReal.ofReal_ne_top
  have hbound : ∀ᶠ n in atTop, ∫⁻ ω, ENNReal.ofReal (setNorm univ
      (ppProc2 μX μY (fun i => X i ω) (fun i => Y i ω) (m n) n)) ^ 2 ∂P ≤ C :=
    hK.mono fun n hn => lintegral_sq_ppProc2_le μX μY hX hY hK0 hn
  set SF : ℕ → Ω → ℝ := fun n ω =>
    √(n : ℝ) * ⨆ t, |empCdf (fun i => X i ω) (m n) t - cdf μX t| with hSF
  set SM : ℕ → Ω → ℝ := fun n ω =>
    √(m n : ℝ) * ⨆ t, |empCdf (fun i => X i ω) (m n) t - cdf μX t| with hSM
  have hSF0 : ∀ n ω, 0 ≤ SF n ω := fun n ω =>
    mul_nonneg (Real.sqrt_nonneg _) (Real.iSup_nonneg fun _ => abs_nonneg _)
  have hSM0 : ∀ n ω, 0 ≤ SM n ω := fun n ω =>
    mul_nonneg (Real.sqrt_nonneg _) (Real.iSup_nonneg fun _ => abs_nonneg _)
  have hSFm : ∀ n, Measurable (SF n) := fun n =>
    (measurable_sup_empCdf hX.measurable (m n) μX).const_mul _
  have hSMm : ∀ n, Measurable (SM n) := fun n =>
    (measurable_sup_empCdf hX.measurable (m n) μX).const_mul _
  set κ : ℝ≥0∞ := ENNReal.ofReal K * (1 + ENNReal.ofReal ksSqBound) with hκdef
  have hκ : ∀ᶠ n in atTop, ∫⁻ ω, ENNReal.ofReal (SF n ω) ∂P ≤ κ := by
    filter_upwards [hK] with n hn
    have hpt : ∀ ω, ENNReal.ofReal (SF n ω) ≤ ENNReal.ofReal K * ENNReal.ofReal (SM n ω) :=
      fun ω => by
        rw [← ENNReal.ofReal_mul hK0]
        exact ENNReal.ofReal_le_ofReal (sqrt_sup_le_of_le μX _ hn)
    calc ∫⁻ ω, ENNReal.ofReal (SF n ω) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal K * ENNReal.ofReal (SM n ω) ∂P := lintegral_mono hpt
      _ = ENNReal.ofReal K * ∫⁻ ω, ENNReal.ofReal (SM n ω) ∂P :=
          lintegral_const_mul _ (hSMm n).ennreal_ofReal
      _ ≤ ENNReal.ofReal K * ∫⁻ ω, (1 + ENNReal.ofReal (SM n ω ^ 2)) ∂P := by
          gcongr with ω
          rw [ENNReal.ofReal_pow (hSM0 n ω)]; exact ofReal_le_one_add_sq (hSM0 n ω)
      _ = ENNReal.ofReal K * (1 + ∫⁻ ω, ENNReal.ofReal (SM n ω ^ 2) ∂P) := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ κ := mul_le_mul' le_rfl (add_le_add le_rfl (lintegral_sq_sqrt_sup_le hX (m n)))
  set ρ := (lsMeasure (cdf ν)).withDensity (bridgeAbsMean B P') with hρdef
  set νZ := meanNormMeasure Z P'' hconv.aemeasurable_limit with hνZdef
  have hνZfin : νZ univ < ∞ := by
    rw [hνZdef, meanNormMeasure_apply _ MeasurableSet.univ]
    exact (lintegral_setNorm_univ_le hconv hbound).trans_lt
      (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hC.lt_top⟩)
  set ν' : Measure ℝ := νZ + κ • volume.restrict (Ioo (0 : ℝ) 1) with hν'def
  have hκtop : κ ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩)
  have hν'fin : ν' univ < ∞ := by
    rw [hν'def, Measure.add_apply, Measure.smul_apply, Measure.restrict_apply_univ,
      Real.volume_Ioo, smul_eq_mul]
    exact ENNReal.add_lt_top.mpr ⟨hνZfin, ENNReal.mul_lt_top hκtop.lt_top ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure ν' := ⟨hν'fin⟩
  have hE : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → ρ (Ioo a b) ≤ ν' (Ioo a b) := by
    intro a b ha hb
    rcases le_or_gt b a with hba | hab
    · rw [Ioo_eq_empty (not_lt.mpr hba), measure_empty]; exact bot_le
    rw [hρdef, withDensity_bridgeAbsMean_Ioo hB hH ha hb]
    refine (lintegral_bridge_le_liminf hPQ' hW hB ha hb).trans (le_trans liminf_le_limsup ?_)
    set xs : ℕ → ℝ≥0∞ := fun n => ∫⁻ ω, ENNReal.ofReal
      (setNorm (Ioo a b) (ppProc2 μX μY (fun i => X i ω) (fun i => Y i ω) (m n) n)) ∂P with hxs
    set c : ℝ≥0∞ := ENNReal.ofReal (b - a) * κ with hc
    have hle : ∀ᶠ n : ℕ in atTop, ∫⁻ ω, ENNReal.ofReal √(n : ℝ) * (∫⁻ u in Ioo a b,
        ‖empQuantile (fun i => cdf μX (Y i ω)) n u - quantile ν u‖ₑ) ∂P ≤ xs n + c := by
      filter_upwards [eventually_gt_atTop 0, hκ] with n hn hκn
      calc ∫⁻ ω, ENNReal.ofReal √(n : ℝ) * (∫⁻ u in Ioo a b,
            ‖empQuantile (fun i => cdf μX (Y i ω)) n u - quantile ν u‖ₑ) ∂P
          ≤ ∫⁻ ω, (ENNReal.ofReal (setNorm (Ioo a b)
              (ppProc2 μX μY (fun i => X i ω) (fun i => Y i ω) (m n) n)) +
              ENNReal.ofReal (b - a) * ENNReal.ofReal (SF n ω)) ∂P :=
            lintegral_mono fun ω =>
              lintegral_quantile_comp_le2 μX μY (fun i => X i ω) (fun i => Y i ω) (m n) hn ha hb
        _ = xs n + ENNReal.ofReal (b - a) * ∫⁻ ω, ENNReal.ofReal (SF n ω) ∂P := by
            rw [lintegral_add_right _ ((hSFm n).ennreal_ofReal.const_mul _),
              lintegral_const_mul _ (hSFm n).ennreal_ofReal]
        _ ≤ xs n + c := by rw [hc]; gcongr
    calc limsup (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal √(n : ℝ) * (∫⁻ u in Ioo a b,
          ‖empQuantile (fun i => cdf μX (Y i ω)) n u - quantile ν u‖ₑ) ∂P) atTop
        ≤ limsup (fun n : ℕ => xs n + c) atTop := limsup_le_limsup hle
      _ = limsup xs atTop + c :=
          limsup_add_const atTop xs c (by isBoundedDefault) (by isBoundedDefault)
      _ ≤ νZ (Ioo a b) + κ * ENNReal.ofReal (b - a) := by
          rw [hc, mul_comm]
          gcongr
          rw [hνZdef, meanNormMeasure_apply _ measurableSet_Ioo]
          exact limsup_lintegral_setNorm_le hconv hbound hC (Ioo a b)
      _ = ν' (Ioo a b) := by
          rw [hν'def, Measure.add_apply, Measure.smul_apply,
            Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr (Ioo_subset_Ioo ha hb),
            Real.volume_Ioo, smul_eq_mul]
  have hρc : ρ (Ioo 0 1)ᶜ = 0 :=
    withDensity_absolutelyContinuous _ _ hH.lsMeasure_compl_Ioo
  have hρsplit : ∀ s : Set ℝ, ρ s ≤ ρ (s ∩ Ioo 0 1) := by
    intro s
    calc ρ s ≤ ρ (s ∩ Ioo 0 1 ∪ (Ioo 0 1)ᶜ) :=
          measure_mono fun y hy => by
            by_cases h : y ∈ Ioo (0 : ℝ) 1
            · exact Or.inl ⟨hy, h⟩
            · exact Or.inr h
      _ ≤ ρ (s ∩ Ioo 0 1) + ρ (Ioo 0 1)ᶜ := measure_union_le _ _
      _ = ρ (s ∩ Ioo 0 1) := by rw [hρc, add_zero]
  have : IsFiniteMeasure ρ := ⟨by
    refine ((hρsplit univ).trans ?_).trans_lt hν'fin
    rw [univ_inter]
    exact (hE 0 1 le_rfl le_rfl).trans (measure_mono (subset_univ _))⟩
  have hcomp : ∀ a b : ℝ, a < b → ρ (Ioo a b) ≤ ν' (Ioo a b) := by
    intro a b _
    have e : Ioo a b ∩ Ioo 0 1 = Ioo (max a 0) (min b 1) := by
      ext y
      simp only [mem_inter_iff, mem_Ioo, max_lt_iff, lt_min_iff]
      tauto
    refine (hρsplit _).trans ?_
    rw [e]
    exact (hE _ _ (le_max_right _ _) (min_le_right _ _)).trans
      (measure_mono (Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)))
  have hν'ac : ν' ≪ volume :=
    Measure.AbsolutelyContinuous.add_left_iff.mpr ⟨meanNormMeasure_absolutelyContinuous _,
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left κ⟩
  have hρac : ρ ≪ volume :=
    (Measure.absolutelyContinuous_of_le (Measure.le_of_forall_Ioo_le hcomp)).trans hν'ac
  have hQac : lsMeasure (cdf ν) ≪ volume := by
    refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    have h1 : ρ A = 0 := hρac h0
    rw [hρdef, withDensity_apply _ hA, lintegral_eq_zero_iff (measurable_bridgeAbsMean hB)] at h1
    have h2 : ∀ᵐ u ∂(lsMeasure (cdf ν)).restrict A, False := by
      filter_upwards [h1, ae_restrict_of_ae hH.ae_lsMeasure_mem_Ioo] with u hu hu'
      exact (bridgeAbsMean_pos hB hu').ne' hu
    rw [ae_iff] at h2
    simpa [Measure.restrict_apply_univ] using h2
  have hloc : LocallyAbsCont (quantile ν) := locallyAbsCont_of_absolutelyContinuous hH hQac
  have hR := monotone_ppCurve μX μY
  have hqR : ∀ u ∈ Ioo (0 : ℝ) 1, quantile ν u = ppCurve μX μY u := by
    intro u hu
    refine le_antisymm ((quantile_map_eq_leftLim μX μY hu).trans_le (hR.leftLim_le le_rfl)) ?_
    set b := (u + 1) / 2 with hbdef
    have hub : u < b := by rw [hbdef]; linarith [hu.2]
    have hb1 : b < 1 := by rw [hbdef]; linarith [hu.2]
    have hcont : ContinuousWithinAt (quantile ν) (Ioo u b) u :=
      ((hloc u b hu.1 hub.le hb1).continuousOn u left_mem_uIcc).mono
        (Ioo_subset_Icc_self.trans (by rw [uIcc_of_le hub.le]))
    have : (𝓝[Ioo u b] u).NeBot := left_nhdsWithin_Ioo_neBot hub
    refine ge_of_tendsto hcont (eventually_of_mem self_mem_nhdsWithin fun w hw => ?_)
    rw [quantile_map_eq_leftLim μX μY ⟨hu.1.trans hw.1, hw.2.trans hb1⟩]
    exact hR.le_leftLim hw.1
  refine absolutelyContinuousOnInterval_of_local hR (continuousWithinAt_ppCurve_zero μX μY)
    (continuousWithinAt_ppCurve_one μX μY) fun a b ha hab hb => ?_
  refine (hloc a b ha hab hb).congr fun u hu => ?_
  rw [uIcc_of_le hab] at hu
  exact hqR u ⟨ha.trans_le hu.1, hu.2.trans_lt hb⟩

end QuantileProcess.PPProcess
