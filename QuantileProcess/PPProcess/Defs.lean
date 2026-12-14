/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.Core.Empirical.Cdf
import QuantileProcess.Core.Cdf.Quantile
import QuantileProcess.Core.Spaces.Defs

/-!
# The P–P curve, the P–P plot and the P–P process

Let `F` be the cdf of `X_i` and `Q` the quantile function of `Y_i`, with empirical versions
`F_n` and `Q_n`.

* `ppCurve μX μY`: `R(u) = F(Q(u))` for `u ∈ (0, 1)`, with `R(0) = lim_{u↓0} R(u)` and
  `R(1) = lim_{u↑1} R(u)`;
* `ppPlot x y n`: `R_n(u) = F_n(Q_n(u))` for `u ∈ (0, 1)`, with the same endpoint convention;
* `ppProcN μX μY x y n`: the class of `√n (R_n - R)` in `L¹(0, 1)`.

Both `R` and `R_n` are monotone on `(0, 1)` with values in `[0, 1]`, so the endpoint limits
exist; they are written as the infimum and supremum over `(0, 1)` (`endExt`), and `endExt g` is
monotone on all of `ℝ` (`monotone_endExt`). Left of `0` and right of `1` the extension is
constant, which plays no role.
-/

namespace QuantileProcess.PPProcess

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

/-- Extension of `g` from `(0, 1)` to `ℝ`: the infimum of `g` over `(0, 1)` on `(-∞, 0]`, the
supremum on `[1, ∞)`. For `g` monotone and bounded on `(0, 1)` these are `lim_{u↓0} g(u)` and
`lim_{u↑1} g(u)`. -/
noncomputable def endExt (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  if u ≤ 0 then ⨅ v : Ioo (0 : ℝ) 1, g v else if 1 ≤ u then ⨆ v : Ioo (0 : ℝ) 1, g v else g u

/-- The P–P curve `R = F ∘ Q`, with endpoint limits. -/
noncomputable def ppCurve (μX μY : Measure ℝ) : ℝ → ℝ :=
  endExt fun u => cdf μX (quantile μY u)

/-- The P–P plot `R_n = F_n ∘ Q_n`, with endpoint limits. -/
noncomputable def ppPlot (x y : ℕ → ℝ) (n : ℕ) : ℝ → ℝ :=
  endExt fun u => empCdf x n (empQuantile y n u)

section EndExt

variable {g : ℝ → ℝ}

theorem endExt_of_mem {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : endExt g u = g u := by
  simp [endExt, not_le.mpr hu.1, not_le.mpr hu.2]

variable (hg : MonotoneOn g (Ioo 0 1)) (hg0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ g u)
  (hg1 : ∀ u ∈ Ioo (0 : ℝ) 1, g u ≤ 1)
include hg0 hg1

omit hg1 in
theorem bddBelow_range_Ioo : BddBelow (range fun v : Ioo (0 : ℝ) 1 => g v) :=
  ⟨0, by rintro _ ⟨v, rfl⟩; exact hg0 v v.2⟩

omit hg0 in
theorem bddAbove_range_Ioo : BddAbove (range fun v : Ioo (0 : ℝ) 1 => g v) :=
  ⟨1, by rintro _ ⟨v, rfl⟩; exact hg1 v v.2⟩

omit hg1 in
theorem iInf_le_apply {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : ⨅ v : Ioo (0 : ℝ) 1, g v ≤ g u :=
  ciInf_le (bddBelow_range_Ioo hg0) ⟨u, hu⟩

omit hg0 in
theorem apply_le_iSup {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : g u ≤ ⨆ v : Ioo (0 : ℝ) 1, g v :=
  le_ciSup (bddAbove_range_Ioo hg1) (⟨u, hu⟩ : Ioo (0 : ℝ) 1)

theorem endExt_mem_Icc (u : ℝ) : endExt g u ∈ Icc (0 : ℝ) 1 := by
  have hne : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  unfold endExt
  split_ifs with h0 h1
  · exact ⟨le_ciInf fun v => hg0 v v.2, (ciInf_le (bddBelow_range_Ioo hg0)
      (⟨1 / 2, by norm_num, by norm_num⟩ : Ioo (0 : ℝ) 1)).trans (hg1 _ ⟨by norm_num, by norm_num⟩)⟩
  · exact ⟨(hg0 _ ⟨by norm_num, by norm_num⟩ : 0 ≤ g (1 / 2)).trans
      (le_ciSup (bddAbove_range_Ioo hg1) (⟨1 / 2, by norm_num, by norm_num⟩ : Ioo (0 : ℝ) 1)),
      ciSup_le fun v => hg1 v v.2⟩
  · exact ⟨hg0 u ⟨not_le.mp h0, not_le.mp h1⟩, hg1 u ⟨not_le.mp h0, not_le.mp h1⟩⟩

include hg in
theorem monotone_endExt : Monotone (endExt g) := by
  have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hinf_sup : ⨅ v : Ioo (0 : ℝ) 1, g v ≤ ⨆ v : Ioo (0 : ℝ) 1, g v :=
    (iInf_le_apply hg0 hh).trans (apply_le_iSup hg1 hh)
  intro u v huv
  by_cases hu0 : u ≤ 0
  · rw [endExt, ite_eq_left hu0]
    by_cases hv0 : v ≤ 0
    · rw [endExt, ite_eq_left hv0]
    by_cases hv1 : 1 ≤ v
    · rw [endExt, ite_eq_right hv0, ite_eq_left hv1]; exact hinf_sup
    rw [endExt_of_mem ⟨not_le.mp hv0, not_le.mp hv1⟩]
    exact iInf_le_apply hg0 ⟨not_le.mp hv0, not_le.mp hv1⟩
  have hu0' : 0 < u := not_le.mp hu0
  have hv0 : ¬ v ≤ 0 := not_le.mpr (hu0'.trans_le huv)
  by_cases hu1 : 1 ≤ u
  · rw [endExt, ite_eq_right hu0, ite_eq_left hu1, endExt, ite_eq_right hv0, ite_eq_left (hu1.trans huv)]
  have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨hu0', not_le.mp hu1⟩
  rw [endExt_of_mem hu]
  by_cases hv1 : 1 ≤ v
  · rw [endExt, ite_eq_right hv0, ite_eq_left hv1]; exact apply_le_iSup hg1 hu
  rw [endExt_of_mem ⟨not_le.mp hv0, not_le.mp hv1⟩]
  exact hg hu ⟨not_le.mp hv0, not_le.mp hv1⟩ huv

include hg in
theorem measurable_endExt : Measurable (endExt g) := (monotone_endExt hg hg0 hg1).measurable

include hg in
theorem integrable_endExt : Integrable (endExt g) unifP := by
  refine Integrable.of_bound (measurable_endExt hg hg0 hg1).aestronglyMeasurable 1
    (Eventually.of_forall fun u => ?_)
  have h := endExt_mem_Icc hg0 hg1 u
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [h.1, h.2]

end EndExt

/-! ### The P–P curve and the P–P plot are monotone, with values in `[0, 1]` -/

theorem monotoneOn_empQuantile (y : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    MonotoneOn (empQuantile y n) (Ioo 0 1) :=
  (isCDF_empCdf y hn).monotoneOn_quantile

theorem monotoneOn_ppCurveFn (μX μY : Measure ℝ) [IsProbabilityMeasure μY] :
    MonotoneOn (fun u => cdf μX (quantile μY u)) (Ioo 0 1) :=
  fun _ hu _ hv huv => (cdf μX).mono ((isCDF_cdf μY).monotoneOn_quantile hu hv huv)

theorem monotoneOn_ppPlotFn (x y : ℕ → ℝ) (n : ℕ) :
    MonotoneOn (fun u => empCdf x n (empQuantile y n u)) (Ioo 0 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro u _ v _ _; simp [empCdf]
  · exact fun _ hu _ hv huv => monotone_empCdf x n (monotoneOn_empQuantile y hn hu hv huv)

variable (μX μY : Measure ℝ) [IsProbabilityMeasure μY] (x y : ℕ → ℝ) (n : ℕ)

theorem monotone_ppCurve : Monotone (ppCurve μX μY) :=
  monotone_endExt (monotoneOn_ppCurveFn μX μY) (fun _ _ => cdf_nonneg _ _)
    (fun _ _ => cdf_le_one _ _)

omit [IsProbabilityMeasure μY] in
theorem ppCurve_mem_Icc (u : ℝ) : ppCurve μX μY u ∈ Icc (0 : ℝ) 1 :=
  endExt_mem_Icc (fun _ _ => cdf_nonneg _ _) (fun _ _ => cdf_le_one _ _) u

theorem monotone_ppPlot : Monotone (ppPlot x y n) :=
  monotone_endExt (monotoneOn_ppPlotFn x y n) (fun _ _ => Core.empCdf_nonneg _ _ _)
    (fun _ _ => Core.empCdf_le_one _ _ _)

omit [IsProbabilityMeasure μY] in
theorem ppCurve_of_mem {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ppCurve μX μY u = cdf μX (quantile μY u) := endExt_of_mem hu

theorem ppPlot_of_mem {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ppPlot x y n u = empCdf x n (empQuantile y n u) := endExt_of_mem hu

theorem integrable_ppProcFn :
    Integrable (fun u => √(n : ℝ) * (ppPlot x y n u - ppCurve μX μY u)) unifP :=
  ((integrable_endExt (monotoneOn_ppPlotFn x y n) (fun _ _ => Core.empCdf_nonneg _ _ _)
    (fun _ _ => Core.empCdf_le_one _ _ _)).sub (integrable_endExt (monotoneOn_ppCurveFn μX μY)
    (fun _ _ => cdf_nonneg _ _) (fun _ _ => cdf_le_one _ _))).const_mul _

/-- The P–P process `√n (R_n - R)` as an element of `L¹(0, 1)`. -/
noncomputable def ppProcN : L1Unit :=
  (integrable_ppProcFn μX μY x y n).toL1 _

theorem coeFn_ppProcN :
    (ppProcN μX μY x y n : ℝ → ℝ) =ᵐ[unifP]
      fun u => √(n : ℝ) * (ppPlot x y n u - ppCurve μX μY u) :=
  Integrable.coeFn_toL1 _

end QuantileProcess.PPProcess
