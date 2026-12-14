/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.PPProcess.Sufficiency

/-!
# Section 4: the P–P process from two independent samples

Let `X₁, X₂, …` be i.i.d. with law `μX` and `Y₁, Y₂, …` i.i.d. with law `μY`, the two sequences
independent (`Core.TwoSample`). For sample sizes `m` and `n`, the P–P plot is
`R_{m,n} = F_m ∘ Q_n`, where `F_m` is the empirical cdf of `X₁, …, X_m` and `Q_n` the empirical
quantile function of `Y₁, …, Y_n` (`ppPlot2`), with the endpoint limits of `ppPlot`. The two-sample
P–P process is `√n (R_{m,n} - R)` in `L¹(0, 1)` (`ppProc2`). The paper's Section 4 takes
`m = m(n)`.
-/

namespace QuantileProcess.PPProcess

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

/-- The two-sample P–P plot `F_m ∘ Q_n`, with endpoint limits. -/
noncomputable def ppPlot2 (x y : ℕ → ℝ) (m n : ℕ) : ℝ → ℝ :=
  endExt fun u => empCdf x m (empQuantile y n u)

theorem empQuantile_zero_of_mem (y : ℕ → ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    empQuantile y 0 u = 0 := by
  have : {t : ℝ | u ≤ (0 : ℝ)} = ∅ := by
    ext t; simp [not_le.mpr hu.1]
  simp [empQuantile, quantileFn, empCdf, this]

theorem monotoneOn_ppPlot2Fn (x y : ℕ → ℝ) (m n : ℕ) :
    MonotoneOn (fun u => empCdf x m (empQuantile y n u)) (Ioo 0 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro u hu v hv _
    simp only [empQuantile_zero_of_mem y hu, empQuantile_zero_of_mem y hv, le_refl]
  · exact fun _ hu _ hv huv => monotone_empCdf x m (monotoneOn_empQuantile y hn hu hv huv)

theorem ppPlot2_of_mem (x y : ℕ → ℝ) (m n : ℕ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ppPlot2 x y m n u = empCdf x m (empQuantile y n u) := endExt_of_mem hu

variable (μX μY : Measure ℝ) [IsProbabilityMeasure μY]

theorem integrable_ppProc2Fn (x y : ℕ → ℝ) (m n : ℕ) :
    Integrable (fun u => √(n : ℝ) * (ppPlot2 x y m n u - ppCurve μX μY u)) unifP :=
  ((integrable_endExt (monotoneOn_ppPlot2Fn x y m n) (fun _ _ => Core.empCdf_nonneg _ _ _)
    (fun _ _ => Core.empCdf_le_one _ _ _)).sub (integrable_endExt (monotoneOn_ppCurveFn μX μY)
    (fun _ _ => cdf_nonneg _ _) (fun _ _ => cdf_le_one _ _))).const_mul _

/-- The two-sample P–P process `√n (F_m ∘ Q_n - R)` in `L¹(0, 1)`. -/
noncomputable def ppProc2 (x y : ℕ → ℝ) (m n : ℕ) : L1Unit :=
  (integrable_ppProc2Fn μX μY x y m n).toL1 _

theorem coeFn_ppProc2 (x y : ℕ → ℝ) (m n : ℕ) :
    (ppProc2 μX μY x y m n : ℝ → ℝ) =ᵐ[unifP]
      fun u => √(n : ℝ) * (ppPlot2 x y m n u - ppCurve μX μY u) :=
  Integrable.coeFn_toL1 _

/-- **The two-sample P–P process is measurable** in the sample. -/
theorem measurable_ppProc2 {Ω : Type*} [MeasurableSpace Ω] {X Y : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (m n : ℕ) :
    Measurable fun ω => ppProc2 μX μY (fun i => X i ω) (fun i => Y i ω) m n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : ∀ ω, ppProc2 μX μY (fun i => X i ω) (fun i => Y i ω) m 0 = 0 := fun ω => by
      apply Lp.ext
      filter_upwards [coeFn_ppProc2 μX μY (fun i => X i ω) (fun i => Y i ω) m 0,
        Lp.coeFn_zero ℝ 1 unifP] with u h1 h2
      rw [h1, h2]; simp
    simp_rw [this]; exact measurable_const
  refine measurable_of_measurable_dist fun e => ?_
  set k : Ω × ℝ → ℝ := fun p => √(n : ℝ) *
    (empCdf (fun i => X i p.1) m (empQuantileIoo Y n p) - ppCurve μX μY p.2) with hk
  have hkm : Measurable k := by
    refine Measurable.const_mul (Measurable.sub ?_ ((monotone_ppCurve μX μY).measurable.comp
      measurable_snd)) _
    unfold empCdf
    exact (Finset.measurable_sum _ fun i _ => Measurable.ite
      (measurableSet_le ((hX i).comp measurable_fst) (measurable_empQuantileIoo hY hn))
      measurable_const measurable_const).const_mul _
  have hdist : ∀ ω, dist (ppProc2 μX μY (fun i => X i ω) (fun i => Y i ω) m n) e =
      ∫ u, |k (ω, u) - (e : ℝ → ℝ) u| ∂unifP := by
    intro ω
    rw [dist_eq_norm, L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (ppProc2 μX μY (fun i => X i ω) (fun i => Y i ω) m n) e,
      coeFn_ppProc2 μX μY (fun i => X i ω) (fun i => Y i ω) m n,
      ae_restrict_mem measurableSet_Ioo] with u h1 h2 hu
    rw [h1, Pi.sub_apply, h2, Real.norm_eq_abs]
    simp only [hk, empQuantileIoo, ite_eq_left hu, ppPlot2_of_mem _ _ _ _ hu]
  simp_rw [hdist]
  exact (StronglyMeasurable.integral_prod_right' (f := fun p : Ω × ℝ => |k p - (e : ℝ → ℝ) p.2|)
    (continuous_abs.measurable.comp (hkm.sub ((Lp.stronglyMeasurable e).measurable.comp
      measurable_snd))).stronglyMeasurable).measurable

end QuantileProcess.PPProcess
