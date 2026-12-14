/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.PPProcess.PlotQuantile
import QuantileProcess.Core.Empirical.KSMoment
import QuantileProcess.QuantileL1.Necessity

/-!
# Uniform integrability of `√n ‖R_n - R‖₁` (Lemma 3)

Let `H` be the cdf of `F(Y_i)` and `H_n` the empirical cdf of `{F(Y_i)}_{i<n}`.

* `ofReal_setNorm_ppProcN_le`: `√n ‖R_n - R‖₁ ≤ √n ‖F_n - F‖_∞ + √n ‖H_n - H‖_∞`. On `(0, 1)`,
  `|R_n - R| ≤ ‖F_n - F‖_∞ + |F ∘ Q_n - R|`. By Lemma 2, `F ∘ Q_n` and `R` are the quantile
  functions of `H_n` and `H` almost everywhere, so `∫_0^1 |F ∘ Q_n - R| = ∫ |H_n - H|`, and
  `H_n = H` off `[0, 1)`.
* `lintegral_sq_ppProcN_le` (**Lemma 3**): `E (√n ‖R_n - R‖₁)² ≤ 4 ksSqBound` for every `n`,
  from the uniform second-moment bound `lintegral_sq_sqrt_sup_le` for both samples. The paper
  states uniform integrability. A uniform second-moment bound implies it, and it is the form the
  necessity proof uses.

Only the marginal laws matter here: `X` and `Y` are i.i.d. sequences on a common probability
space, with no assumption on their dependence.
-/

namespace QuantileProcess.PPProcess

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
  QuantileProcess.QuantileL1
open scoped ENNReal

/-! ### Preliminaries -/

theorem _root_.QuantileProcess.Core.IIDSample.comp_measurable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure ℝ} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IIDSample μ P X) {f : ℝ → ℝ} (hf : Measurable f) :
    IIDSample (μ.map f) P (fun i ω => f (X i ω)) where
  measurable i := hf.comp (hX.measurable i)
  indep := hX.indep.comp (fun _ => f) fun _ => hf
  identDistrib i := (hX.identDistrib i).comp hf
  map_eq := by rw [← hX.map_eq, Measure.map_map hf (hX.measurable 0)]; rfl

theorem abs_sub_le_one {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    |a - b| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

theorem bddAbove_abs_empCdf_sub (x : ℕ → ℝ) (n : ℕ) (μ : Measure ℝ) :
    BddAbove (range fun t => |empCdf x n t - cdf μ t|) :=
  ⟨1, by
    rintro _ ⟨t, rfl⟩
    exact abs_sub_le_one ⟨Core.empCdf_nonneg x n t, Core.empCdf_le_one x n t⟩
      ⟨cdf_nonneg μ t, cdf_le_one μ t⟩⟩

theorem rightCts_empCdf (x : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    ContinuousWithinAt (empCdf x n) (Ici t) t := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : empCdf x 0 = fun _ => 0 := by ext s; simp [empCdf]
    rw [this]; exact continuousWithinAt_const
  · exact (isCDF_empCdf x hn).rightCts t

/-- The Kolmogorov–Smirnov supremum is a supremum over the rationals. -/
theorem iSup_abs_empCdf_sub_eq_rat (x : ℕ → ℝ) (n : ℕ) (μ : Measure ℝ) :
    ⨆ t, |empCdf x n t - cdf μ t| = ⨆ q : ℚ, |empCdf x n q - cdf μ q| := by
  have hbdd := bddAbove_abs_empCdf_sub x n μ
  have hbddq : BddAbove (range fun q : ℚ => |empCdf x n q - cdf μ q|) :=
    ⟨1, by
      rintro _ ⟨q, rfl⟩
      exact abs_sub_le_one ⟨Core.empCdf_nonneg x n q, Core.empCdf_le_one x n q⟩
        ⟨cdf_nonneg μ q, cdf_le_one μ q⟩⟩
  refine le_antisymm (ciSup_le fun t => ?_) (ciSup_le fun q => le_ciSup hbdd (q : ℝ))
  by_contra hlt
  rw [not_le] at hlt
  have hc : ContinuousWithinAt (fun s => |empCdf x n s - cdf μ s|) (Ici t) t :=
    ((rightCts_empCdf x n t).sub ((cdf μ).right_continuous t)).abs
  obtain ⟨v, hv, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp (hc.eventually_const_lt hlt)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < v from hv)
  exact absurd (le_ciSup hbddq q) (not_le.mpr (hsub ⟨hq1.le, hq2⟩))

theorem measurable_sup_empCdf {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (n : ℕ) (μ : Measure ℝ) :
    Measurable fun ω => ⨆ t, |empCdf (fun i => X i ω) n t - cdf μ t| := by
  simp_rw [iSup_abs_empCdf_sub_eq_rat]
  refine Measurable.iSup fun q => ?_
  refine (continuous_abs.measurable.comp ((Measurable.const_mul ?_ _).sub_const _))
  exact Finset.measurable_sum _ fun i _ =>
    Measurable.ite (measurableSet_le (hX i) measurable_const) measurable_const measurable_const

/-! ### The pathwise bound -/

variable (μX μY : Measure ℝ) [IsProbabilityMeasure μY]

/-- `√n ‖R_n - R‖₁ ≤ √n ‖F_n - F‖_∞ + √n ‖H_n - H‖_∞`, where `H` is the law of `F(Y_i)`. -/
theorem ofReal_setNorm_ppProcN_le (x y : ℕ → ℝ) (n : ℕ) :
    ENNReal.ofReal (setNorm univ (ppProcN μX μY x y n)) ≤
      ENNReal.ofReal (√(n : ℝ) * ⨆ t, |empCdf x n t - cdf μX t|) +
      ENNReal.ofReal (√(n : ℝ) *
        ⨆ t, |empCdf (fun i => cdf μX (y i)) n t - cdf (μY.map (cdf μX)) t|) := by
  set DF := ⨆ t, |empCdf x n t - cdf μX t| with hDF
  set DH := ⨆ t, |empCdf (fun i => cdf μX (y i)) n t - cdf (μY.map (cdf μX)) t| with hDH
  have hDF0 : 0 ≤ DF := Real.iSup_nonneg fun _ => abs_nonneg _
  have hDH0 : 0 ≤ DH := Real.iSup_nonneg fun _ => abs_nonneg _
  rw [ofReal_setNorm, Measure.restrict_univ]
  have e1 : ∫⁻ u, ‖(ppProcN μX μY x y n : ℝ → ℝ) u‖ₑ ∂unifP =
      ENNReal.ofReal √(n : ℝ) * ∫⁻ u, ‖ppPlot x y n u - ppCurve μX μY u‖ₑ ∂unifP := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ((coeFn_ppProcN μX μY x y n).mono fun u hu => ?_)
    dsimp only
    rw [hu, enorm_mul, Real.enorm_of_nonneg (Real.sqrt_nonneg _)]
  rw [e1, ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ← mul_add]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  gcongr
  -- the quantile part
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
  calc ∫⁻ u, ‖ppPlot x y n u - ppCurve μX μY u‖ₑ ∂unifP
      ≤ ∫⁻ u, (ENNReal.ofReal DF + ‖cdf μX (empQuantile y n u) - ppCurve μX μY u‖ₑ) ∂unifP := by
        refine setLIntegral_mono' measurableSet_Ioo fun u hu => ?_
        rw [ppPlot_of_mem x y n hu, show empCdf x n (empQuantile y n u) - ppCurve μX μY u =
          (empCdf x n (empQuantile y n u) - cdf μX (empQuantile y n u)) +
            (cdf μX (empQuantile y n u) - ppCurve μX μY u) by ring]
        refine (enorm_add_le _ _).trans (add_le_add ?_ le_rfl)
        rw [← ofReal_norm, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal (le_ciSup (bddAbove_abs_empCdf_sub x n μX) _)
    _ = ENNReal.ofReal DF + ∫⁻ u, ‖cdf μX (empQuantile y n u) - ppCurve μX μY u‖ₑ ∂unifP := by
        rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
          Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
    _ ≤ ENNReal.ofReal DF + ENNReal.ofReal DH := by gcongr

/-! ### Lemma 3 -/

/-- **Lemma 3**: `E (√n ‖R_n - R‖₁)² ≤ 4 ksSqBound` for every `n`. A uniform second-moment bound
implies uniform integrability of `{√n ‖R_n - R‖₁}` (the paper's statement); the bound itself is
what the necessity proof uses. `X` and `Y` are i.i.d. with laws `μX` and `μY` on a
common probability space; their dependence is arbitrary. -/
theorem lintegral_sq_ppProcN_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ} (hX : IIDSample μX P X) (hY : IIDSample μY P Y)
    (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (setNorm univ
      (ppProcN μX μY (fun i => X i ω) (fun i => Y i ω) n)) ^ 2 ∂P ≤
      ENNReal.ofReal (4 * ksSqBound) := by
  have hYF := hY.comp_measurable (measurable_cdf_coe μX)
  set SF : Ω → ℝ := fun ω => √(n : ℝ) * ⨆ t, |empCdf (fun i => X i ω) n t - cdf μX t| with hSF
  set SH : Ω → ℝ := fun ω => √(n : ℝ) *
    ⨆ t, |empCdf (fun i => cdf μX (Y i ω)) n t - cdf (μY.map (cdf μX)) t| with hSH
  have hSF0 : ∀ ω, 0 ≤ SF ω := fun ω =>
    mul_nonneg (Real.sqrt_nonneg _) (Real.iSup_nonneg fun _ => abs_nonneg _)
  have hSH0 : ∀ ω, 0 ≤ SH ω := fun ω =>
    mul_nonneg (Real.sqrt_nonneg _) (Real.iSup_nonneg fun _ => abs_nonneg _)
  have hSFm : Measurable SF := (measurable_sup_empCdf hX.measurable n μX).const_mul _
  have hSHm : Measurable SH := (measurable_sup_empCdf hYF.measurable n _).const_mul _
  have hpt : ∀ ω, ENNReal.ofReal (setNorm univ
      (ppProcN μX μY (fun i => X i ω) (fun i => Y i ω) n)) ^ 2 ≤
      2 * ENNReal.ofReal (SF ω ^ 2) + 2 * ENNReal.ofReal (SH ω ^ 2) := by
    intro ω
    have h := ofReal_setNorm_ppProcN_le μX μY (fun i => X i ω) (fun i => Y i ω) n
    rw [← ENNReal.ofReal_add (hSF0 ω) (hSH0 ω),
      ENNReal.ofReal_le_ofReal_iff (add_nonneg (hSF0 ω) (hSH0 ω))] at h
    have hs0 := setNorm_nonneg univ (ppProcN μX μY (fun i => X i ω) (fun i => Y i ω) n)
    rw [← ENNReal.ofReal_pow hs0, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [hSF0 ω, hSH0 ω, sq_nonneg (SF ω - SH ω)]
  calc ∫⁻ ω, ENNReal.ofReal (setNorm univ
        (ppProcN μX μY (fun i => X i ω) (fun i => Y i ω) n)) ^ 2 ∂P
      ≤ ∫⁻ ω, (2 * ENNReal.ofReal (SF ω ^ 2) + 2 * ENNReal.ofReal (SH ω ^ 2)) ∂P :=
        lintegral_mono hpt
    _ = 2 * ∫⁻ ω, ENNReal.ofReal (SF ω ^ 2) ∂P + 2 * ∫⁻ ω, ENNReal.ofReal (SH ω ^ 2) ∂P := by
        rw [lintegral_add_left ((hSFm.pow_const 2).ennreal_ofReal.const_mul _),
          lintegral_const_mul _ (hSFm.pow_const 2).ennreal_ofReal,
          lintegral_const_mul _ (hSHm.pow_const 2).ennreal_ofReal]
    _ ≤ 2 * ENNReal.ofReal ksSqBound + 2 * ENNReal.ofReal ksSqBound := by
        gcongr
        · exact lintegral_sq_sqrt_sup_le hX n
        · exact lintegral_sq_sqrt_sup_le hYF n
    _ = ENNReal.ofReal (4 * ksSqBound) := by
        rw [← add_mul, show (2 : ℝ≥0∞) + 2 = ENNReal.ofReal 4 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num)]

end QuantileProcess.PPProcess
