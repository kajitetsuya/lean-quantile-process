/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.PPProcess.BootstrapLin
import QuantileProcess.QuantileL1.BootstrapQuantile
import QuantileProcess.Core.Empirical.BootModulus

/-!
# Deterministic bounds for the bootstrap remainder

* `norm_ppProcN_sub_linN_le`: for any sample `(x, y)` whose transformed values `F(y_i)` are good
  in the sense of `GoodSample`, if the composition remainder satisfies
  `√n |D_n(Q_n(u)) - D_n(Q(u))| ≤ s` on `(0, 1)`, then
  `‖√n (R_n - R) - L_n‖ ≤ ‖C_n‖ + s`. Here `C_n` is the Bahadur-type remainder of the quantile
  process of the transformed sample. The same bound is used for the data and for the bootstrap
  resample.
* `norm_Cerr_resample_eq_bootRem`: for the resample, `‖C_n^*‖` is the bootstrap delta-method
  remainder `bootRem` of the Bernoulli library.
* `remainder_le_of_good`: the composition remainder of a resample is at most `a` when the
  resampled `x` avoid the modulus bad set and the resampled `F(y)` avoid the
  Kolmogorov–Smirnov bad set.
-/

namespace QuantileProcess.PPProcess

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
  QuantileProcess.QuantileL1
open scoped ENNReal

/-! ### Congruence in the first `n` values -/

section Congr

theorem goodSample_congr {F : ℝ → ℝ} {a b : ℕ → ℝ} {n : ℕ} (h : ∀ i < n, a i = b i) :
    GoodSample F a n ↔ GoodSample F b n := by
  unfold GoodSample
  constructor
  · rintro ⟨hn, hi⟩; exact ⟨hn, fun i hin => h i hin ▸ hi i hin⟩
  · rintro ⟨hn, hi⟩; exact ⟨hn, fun i hin => (h i hin).symm ▸ hi i hin⟩

variable {F : ℝ → ℝ} (hF : IsCDF F) (hPQ : ∫⁻ x, ENNReal.ofReal √(F x * (1 - F x)) < ∞)

theorem empT_congr {a b : ℕ → ℝ} {n : ℕ} (h : ∀ i < n, a i = b i) :
    empT hF hPQ a n = empT hF hPQ b n := by
  unfold empT
  by_cases ha : GoodSample F a n
  · have hb := (goodSample_congr h).mp ha
    rw [dite_eq_left ha, dite_eq_left hb]
    exact Subtype.ext (Core.empCdf_congr h)
  · have hb : ¬ GoodSample F b n := fun hb => ha ((goodSample_congr h).mpr hb)
    rw [dite_eq_right ha, dite_eq_right hb]

theorem quantProcL1_congr {a b : ℕ → ℝ} {n : ℕ} (h : ∀ i < n, a i = b i) :
    quantProcL1 hF hPQ a n = quantProcL1 hF hPQ b n := by
  unfold quantProcL1; rw [empT_congr hF hPQ h]

theorem empProcL1_congr {a b : ℕ → ℝ} {n : ℕ} (h : ∀ i < n, a i = b i) :
    empProcL1 hF hPQ a n = empProcL1 hF hPQ b n := by
  unfold empProcL1
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

end Congr

variable {μX μY : Measure ℝ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]

/-! ### The linearization bound for an arbitrary sample -/

/-- `‖√n (R_n - R) - L_n‖ ≤ ‖C_n‖ + s` when the composition remainder is at most `s`. -/
theorem norm_ppProcN_sub_linN_le (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1)
    (x y : ℕ → ℝ) {n : ℕ} (hn : 0 < n)
    (hg : GoodSample (cdf (μY.map (cdf μX))) (fun i => cdf μX (y i)) n) {s : ℝ}
    (hs : ∀ u ∈ Ioo (0 : ℝ) 1, √(n : ℝ) *
      |(empCdf x n (empQuantile y n u) - cdf μX (empQuantile y n u)) -
        (empCdf x n (quantile μY u) - cdf μX (quantile μY u))| ≤ s) :
    ‖ppProcN μX μY x y n - linN hR x y n‖ ≤
      ‖quantProcL1 (isCDF_cdf _) (propertyQ_map hR).lintegral_lt_top (fun i => cdf μX (y i)) n -
        derivMap (isCDF_cdf _) (propertyQ_map hR).1 (isQuantileDensity_map hR)
          (empProcL1 (isCDF_cdf _) (propertyQ_map hR).lintegral_lt_top
            (fun i => cdf μX (y i)) n)‖ + s := by
  set ν := μY.map (cdf μX) with hνdef
  have hH := isCDF_cdf ν
  have hPQ := propertyQ_map hR
  have hq := isQuantileDensity_map hR
  set w : ℕ → ℝ := fun i => cdf μX (y i) with hw
  set Cerr : L1Unit := quantProcL1 hH hPQ.lintegral_lt_top w n -
    derivMap hH hPQ.1 hq (empProcL1 hH hPQ.lintegral_lt_top w n) with hCerr
  have hs0 : 0 ≤ s := (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)).trans
    (hs (1 / 2) ⟨by norm_num, by norm_num⟩)
  have hpt : ∀ᵐ u ∂unifP,
      ‖((ppProcN μX μY x y n - linN hR x y n : L1Unit) : ℝ → ℝ) u‖ₑ ≤
        ‖(Cerr : ℝ → ℝ) u‖ₑ + ENNReal.ofReal s := by
    have hz := comp_mul_ae_eq hH hPQ.1 hq (Lp.stronglyMeasurable
      (empProcL1 hH hPQ.lintegral_lt_top w n)).measurable
      (((monotone_empCdf w n).measurable.sub hH.measurable).const_mul (√(n : ℝ)))
      (coeFn_empProcL1 hH hPQ.lintegral_lt_top w hn)
    filter_upwards [Lp.coeFn_sub (ppProcN μX μY x y n) (linN hR x y n),
      coeFn_ppProcN μX μY x y n, coeFn_linN hR x y n,
      Lp.coeFn_sub (quantProcL1 hH hPQ.lintegral_lt_top w n)
        (derivMap hH hPQ.1 hq (empProcL1 hH hPQ.lintegral_lt_top w n)),
      coeFn_quantProcL1 hH hPQ.lintegral_lt_top w hg,
      Integrable.coeFn_toL1 (integrable_derivFun hH hPQ.1 hq
        (empProcL1 hH hPQ.lintegral_lt_top w n)), hz, ae_restrict_mem measurableSet_Ioo]
      with u e1 e2 e3 e4 e5 e6 e7 hu
    have eC : (Cerr : ℝ → ℝ) u = √(n : ℝ) * (cdf μX (empQuantile y n u) -
        cdf μX (quantile μY u)) + √(n : ℝ) * (empCdf w n (cdf μX (quantile μY u)) -
          cdf ν (cdf μX (quantile μY u))) * deriv (ppCurve μX μY) u := by
      have hqu : quantileFn (cdf ν) u = cdf μX (quantile μY u) := by
        rw [← ppCurve_of_mem μX μY hu]; exact quantile_map_eq_ppCurve_of_ac hR hu
      have hqnu : quantileFn (empCdf w n) u = cdf μX (empQuantile y n u) :=
        empQuantile_comp (cdf μX).mono y hn hu
      have e6' : (derivMap hH hPQ.1 hq (empProcL1 hH hPQ.lintegral_lt_top w n) : ℝ → ℝ) u =
          -((empProcL1 hH hPQ.lintegral_lt_top w n : ℝ → ℝ) (quantileFn (cdf ν) u) *
            deriv (ppCurve μX μY) u) := e6
      simp only [hCerr]
      rw [e4, Pi.sub_apply, e5, e6', e7]
      simp only [hqu, hqnu, Pi.sub_apply]
      ring
    have eL : ((ppProcN μX μY x y n - linN hR x y n : L1Unit) : ℝ → ℝ) u =
        √(n : ℝ) * ((empCdf x n (empQuantile y n u) - cdf μX (empQuantile y n u)) -
          (empCdf x n (quantile μY u) - cdf μX (quantile μY u))) + (Cerr : ℝ → ℝ) u := by
      rw [e1, Pi.sub_apply, e2, e3, linN_apply_eq x y hn hu, eC, ppPlot_of_mem x y n hu,
        ppCurve_of_mem μX μY hu]
      ring
    rw [eL, add_comm]
    refine (enorm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [← ofReal_norm, Real.norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    have := hs u hu
    rwa [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h : ENNReal.ofReal ‖(ppProcN μX μY x y n - linN hR x y n : L1Unit)‖ ≤
      ENNReal.ofReal (‖Cerr‖ + s) := by
    rw [ofReal_norm_L1Unit, ENNReal.ofReal_add (norm_nonneg _) hs0]
    calc ∫⁻ u, ‖((ppProcN μX μY x y n - linN hR x y n : L1Unit) : ℝ → ℝ) u‖ₑ ∂unifP
        ≤ ∫⁻ u, (‖(Cerr : ℝ → ℝ) u‖ₑ + ENNReal.ofReal s) ∂unifP := lintegral_mono_ae hpt
      _ = ENNReal.ofReal ‖Cerr‖ + ENNReal.ofReal s := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, Measure.restrict_apply_univ,
            Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one, ofReal_norm_L1Unit]
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (norm_nonneg _) hs0)).mp h

/-! ### The quantile remainder of a resample -/

theorem norm_Cerr_resample_eq_bootRem
    (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1) (y : ℕ → ℝ) {n : ℕ}
    (hg : GoodSample (cdf (μY.map (cdf μX))) (fun i => cdf μX (y i)) n) (I : Fin n → Fin n) :
    ‖quantProcL1 (isCDF_cdf _) (propertyQ_map hR).lintegral_lt_top
        (fun i => cdf μX (resample y n I i)) n -
      derivMap (isCDF_cdf _) (propertyQ_map hR).1 (isQuantileDensity_map hR)
        (empProcL1 (isCDF_cdf _) (propertyQ_map hR).lintegral_lt_top
          (fun i => cdf μX (resample y n I i)) n)‖ =
      bootRem (isCDF_cdf _) (propertyQ_map hR).lintegral_lt_top (propertyQ_map hR).1
        (isQuantileDensity_map hR) (fun i => cdf μX (y i)) n I := by
  set ν := μY.map (cdf μX)
  have hH := isCDF_cdf ν
  have hPQ := propertyQ_map hR
  set w : ℕ → ℝ := fun i => cdf μX (y i)
  have hc : ∀ i < n, (fun i => cdf μX (resample y n I i)) i = resample w n I i := fun i hi => by
    simp [resample, hi, w]
  rw [quantProcL1_congr hH hPQ.lintegral_lt_top hc, empProcL1_congr hH hPQ.lintegral_lt_top hc]
  unfold bootRem
  rw [dist_eq_norm, ← smul_pertEmb_empT hH hPQ.lintegral_lt_top (goodSample_resample hg I)]
  rfl

end QuantileProcess.PPProcess
