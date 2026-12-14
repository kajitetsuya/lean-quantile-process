/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.PPProcess.TwoRemainder
import QuantileProcess.PPProcess.LimitIdent

/-!
# The linearization with two sample sizes

The influence function splits as `ψ^a(x, y) = a ψ₁(x) + ψ₂(y)` (`psiA_eq`), with
`ψ₁(x)(u) = 1{x ≤ Q(u)} - R(u)` and `ψ₂(y)(u) = -r(u) (1{F(y) ≤ R(u)} - H(R(u)))`. Put
`A_m = m^{-1/2} ∑_{i<m} ψ₁(X_i)` (`linX`) and `B_n = n^{-1/2} ∑_{j<n} ψ₂(Y_j)` (`linY`).

`tendstoInMeasure_ppProc2_sub_lin2`: if `R` is absolutely continuous, `m(n) → ∞` and
`√(n/m(n))` is eventually bounded, then
`√n (F_{m(n)} ∘ Q_n - R) - (√(n/m(n)) A_{m(n)} + B_n) → 0` in probability in `L¹(0, 1)`.
The proof is the single-sample one (`tendstoInMeasure_ppProcN_sub_linN`), with the composition
remainder of `tendsto_measure_remainder2`.
-/

namespace QuantileProcess.PPProcess

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
  QuantileProcess.QuantileL1
open scoped ENNReal

/-! ### The two parts of the influence function -/

section Psi12

variable (μX μY : Measure ℝ) [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]

/-- `ψ₁(x)(u) = 1{x ≤ Q(u)} - R(u)`. -/
noncomputable def psi1 (x u : ℝ) : ℝ := (if x ≤ quantile μY u then 1 else 0) - ppCurve μX μY u

/-- `ψ₂(y)(u) = -r(u) (1{F(y) ≤ R(u)} - H(R(u)))`. -/
noncomputable def psi2 (y u : ℝ) : ℝ :=
  -(deriv (ppCurve μX μY) u * ((if cdf μX y ≤ ppCurve μX μY u then 1 else 0) -
    cdf (μY.map (cdf μX)) (ppCurve μX μY u)))

omit [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] in
theorem psiA_eq (a x y u : ℝ) : psiA μX μY a x y u = a * psi1 μX μY x u + psi2 μX μY y u := by
  simp only [psiA, psi1, psi2]; ring

omit [IsProbabilityMeasure μX] in
theorem measurable_psi1 : Measurable fun p : ℝ × ℝ => psi1 μX μY p.1 p.2 := by
  have hQ : Measurable (quantile μY) := (isCDF_cdf μY).measurable_quantileFn
  exact (Measurable.ite (measurableSet_le measurable_fst (hQ.comp measurable_snd))
    measurable_const measurable_const).sub ((monotone_ppCurve μX μY).measurable.comp measurable_snd)

omit [IsProbabilityMeasure μX] in
theorem measurable_psi2 : Measurable fun p : ℝ × ℝ => psi2 μX μY p.1 p.2 := by
  have hR : Measurable (ppCurve μX μY) := (monotone_ppCurve μX μY).measurable
  have hF : Measurable (cdf μX) := measurable_cdf_coe μX
  have hH : Measurable (cdf (μY.map (cdf μX))) := (cdf _).mono.measurable
  exact (((measurable_deriv _).comp measurable_snd).mul ((Measurable.ite
    (measurableSet_le (hF.comp measurable_fst) (hR.comp measurable_snd))
    measurable_const measurable_const).sub (hH.comp (hR.comp measurable_snd)))).neg

omit [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] in
theorem abs_psi1_le (x u : ℝ) : |psi1 μX μY x u| ≤ 1 := by
  have hRu := ppCurve_mem_Icc μX μY u
  unfold psi1
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith [hRu.1, hRu.2]

omit [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] in
theorem abs_psi2_le (y u : ℝ) : |psi2 μX μY y u| ≤ |deriv (ppCurve μX μY) u| := by
  have := cdf_nonneg (μY.map (cdf μX)) (ppCurve μX μY u)
  have := cdf_le_one (μY.map (cdf μX)) (ppCurve μX μY u)
  have h2 : |(if cdf μX y ≤ ppCurve μX μY u then (1 : ℝ) else 0) -
      cdf (μY.map (cdf μX)) (ppCurve μX μY u)| ≤ 1 := by
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  unfold psi2
  rw [abs_neg, abs_mul]
  calc _ ≤ |deriv (ppCurve μX μY) u| * 1 := by gcongr
    _ = _ := mul_one _

omit [IsProbabilityMeasure μX] in
theorem memLp_psi1 (x : ℝ) : MemLp (psi1 μX μY x) 1 unifP :=
  MemLp.of_bound ((measurable_psi1 μX μY).comp ((measurable_const : Measurable fun _ : ℝ => x)
    |>.prodMk measurable_id)).aestronglyMeasurable 1
    (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact abs_psi1_le μX μY x u)

variable {μX μY} (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1)

include hR in
omit [IsProbabilityMeasure μX] in
theorem memLp_psi2 (y : ℝ) : MemLp (psi2 μX μY y) 1 unifP :=
  memLp_one_iff_integrable.mpr (Integrable.mono' (integrableOn_deriv_ppCurve hR).abs
    ((measurable_psi2 μX μY).comp ((measurable_const : Measurable fun _ : ℝ => y).prodMk
      measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact abs_psi2_le μX μY y u))

variable (μX μY) in
/-- `ψ₁(x)` in `L¹(0, 1)`. -/
noncomputable def psi1L (x : ℝ) : L1Unit := (memLp_psi1 μX μY x).toLp _

/-- `ψ₂(y)` in `L¹(0, 1)`. -/
noncomputable def psi2L (y : ℝ) : L1Unit := (memLp_psi2 hR y).toLp _

theorem psiAL_eq (a : ℝ) (q : ℝ × ℝ) :
    psiAL hR a q = a • psi1L μX μY q.1 + psi2L hR q.2 := by
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp (memLp_psiA hR a q.1 q.2),
    Lp.coeFn_add (a • psi1L μX μY q.1) (psi2L hR q.2), Lp.coeFn_smul a (psi1L μX μY q.1),
    MemLp.coeFn_toLp (memLp_psi1 μX μY q.1), MemLp.coeFn_toLp (memLp_psi2 hR q.2)]
    with u e1 e2 e3 e4 e5
  rw [psiAL, e1, e2, Pi.add_apply, e3, Pi.smul_apply, psi1L, e4, psi2L, e5, smul_eq_mul,
    psiA_eq]

end Psi12

/-! ### The linear terms -/

section Lin

variable {μX μY : Measure ℝ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
  (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1)

variable (μX μY) in
/-- `A_m = m^{-1/2} ∑_{i<m} ψ₁(x_i)`. -/
noncomputable def linX (x : ℕ → ℝ) (m : ℕ) : L1Unit :=
  (√(m : ℝ))⁻¹ • ∑ i ∈ Finset.range m, psi1L μX μY (x i)

/-- `B_n = n^{-1/2} ∑_{j<n} ψ₂(y_j)`. -/
noncomputable def linY (y : ℕ → ℝ) (n : ℕ) : L1Unit :=
  (√(n : ℝ))⁻¹ • ∑ j ∈ Finset.range n, psi2L hR (y j)

/-- `√(n/m) A_m + B_n`. -/
noncomputable def lin2 (x y : ℕ → ℝ) (m n : ℕ) : L1Unit :=
  (√(n : ℝ) / √(m : ℝ)) • linX μX μY x m + linY hR y n

omit [IsProbabilityMeasure μX] in
theorem coeFn_linX (x : ℕ → ℝ) (m : ℕ) :
    (linX μX μY x m : ℝ → ℝ) =ᵐ[unifP]
      fun u => (√(m : ℝ))⁻¹ * ∑ i ∈ Finset.range m, psi1 μX μY (x i) u := by
  have hall : ∀ᵐ u ∂unifP, ∀ i ∈ Finset.range m,
      (psi1L μX μY (x i) : ℝ → ℝ) u = psi1 μX μY (x i) u :=
    (Filter.eventually_all_finset _).mpr fun i _ => MemLp.coeFn_toLp _
  filter_upwards [Lp.coeFn_smul (√(m : ℝ))⁻¹ (∑ i ∈ Finset.range m, psi1L μX μY (x i)),
    Lp.coeFn_finsetSum (μ := unifP) (p := 1) (Finset.range m) (fun i => psi1L μX μY (x i)),
    hall] with u h1 h2 h3
  rw [linX, h1, Pi.smul_apply, h2, Finset.sum_apply, Finset.sum_congr rfl h3, smul_eq_mul]

omit [IsProbabilityMeasure μX] in
theorem coeFn_linY (y : ℕ → ℝ) (n : ℕ) :
    (linY hR y n : ℝ → ℝ) =ᵐ[unifP]
      fun u => (√(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, psi2 μX μY (y j) u := by
  have hall : ∀ᵐ u ∂unifP, ∀ j ∈ Finset.range n,
      (psi2L hR (y j) : ℝ → ℝ) u = psi2 μX μY (y j) u :=
    (Filter.eventually_all_finset _).mpr fun j _ => MemLp.coeFn_toLp _
  filter_upwards [Lp.coeFn_smul (√(n : ℝ))⁻¹ (∑ j ∈ Finset.range n, psi2L hR (y j)),
    Lp.coeFn_finsetSum (μ := unifP) (p := 1) (Finset.range n) (fun j => psi2L hR (y j)),
    hall] with u h1 h2 h3
  rw [linY, h1, Pi.smul_apply, h2, Finset.sum_apply, Finset.sum_congr rfl h3, smul_eq_mul]

omit [IsProbabilityMeasure μX] in
/-- The pointwise form of `√(n/m) A_m + B_n` on `(0, 1)`. -/
theorem lin2_apply_eq (x y : ℕ → ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    √(n : ℝ) / √(m : ℝ) * ((√(m : ℝ))⁻¹ * ∑ i ∈ Finset.range m, psi1 μX μY (x i) u) +
        (√(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, psi2 μX μY (y j) u =
      √(n : ℝ) * (empCdf x m (quantile μY u) - cdf μX (quantile μY u)) -
        deriv (ppCurve μX μY) u * (√(n : ℝ) *
          (empCdf (fun i => cdf μX (y i)) n (ppCurve μX μY u) -
            cdf (μY.map (cdf μX)) (ppCurve μX μY u))) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsm : 0 < √(m : ℝ) := Real.sqrt_pos.mpr hmR
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnR
  have key : √(n : ℝ) / √(m : ℝ) * ((√(m : ℝ))⁻¹ * ∑ i ∈ Finset.range m, psi1 μX μY (x i) u) +
      (√(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, psi2 μX μY (y j) u =
      √(n : ℝ) / √(m : ℝ) * ((√(m : ℝ))⁻¹ * m) *
          (empCdf x m (quantile μY u) - cdf μX (quantile μY u)) -
        deriv (ppCurve μX μY) u * ((√(n : ℝ))⁻¹ * n) *
          (empCdf (fun i => cdf μX (y i)) n (cdf μX (quantile μY u)) -
            cdf (μY.map (cdf μX)) (cdf μX (quantile μY u))) := by
    simp only [psi1, psi2, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [sum_ind_eq x hm, sum_ind_eq (fun i => cdf μX (y i)) hn, ppCurve_of_mem μX μY hu]
    ring
  rw [key, DKS.inv_sqrt_mul m, DKS.inv_sqrt_mul n, div_mul_cancel₀ _ hsm.ne',
    ppCurve_of_mem μX μY hu]
  ring

end Lin

/-! ### The linearization in probability -/

/-- **Linear representation with two sample sizes**: if `R` is absolutely continuous,
`m(n) → ∞` and eventually `√n ≤ K √m(n)`, then
`‖√n (F_{m(n)} ∘ Q_n - R) - (√(n/m(n)) A_{m(n)} + B_n)‖_{L¹(0,1)} → 0` in probability. -/
theorem tendstoInMeasure_ppProc2_sub_lin2 {μX μY : Measure ℝ} [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ} (hX : IIDSample μX P X) (hY : IIDSample μY P Y)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : ℝ → Ω' → ℝ} (hB : IsBrownianBridge B P')
    (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) {K : ℝ} (hK : ∀ᶠ n : ℕ in atTop, √(n : ℝ) ≤ K * √(m n : ℝ)) :
    TendstoInMeasure P (fun n ω => ppProc2 μX μY (fun i => X i ω) (fun i => Y i ω) (m n) n -
      lin2 hR (fun i => X i ω) (fun i => Y i ω) (m n) n) atTop (fun _ => 0) := by
  set ν := μY.map (cdf μX) with hνdef
  have hH := isCDF_cdf ν
  have hW := hY.comp_measurable (measurable_cdf_coe μX)
  have hPQ := propertyQ_map hR
  have hq := isQuantileDensity_map hR
  set W : ℕ → Ω → ℝ := fun i ω => cdf μX (Y i ω) with hWdef
  set Cerr : ℕ → Ω → L1Unit := fun n ω =>
    quantProcL1 hH hPQ.lintegral_lt_top (fun i => W i ω) n -
      derivMap hH hPQ.1 hq (empProcL1 hH hPQ.lintegral_lt_top (fun i => W i ω) n) with hCerr
  have hC : TendstoInMeasure P Cerr atTop (fun _ => 0) :=
    tendstoInMeasure_quantProcL1_sub_bridge hPQ hW hB hq
  have hgood := ae_goodSample hW
  set K' := max K 1 with hK'
  have hK'0 : 0 < K' := lt_of_lt_of_le one_pos (le_max_right _ _)
  rw [tendstoInMeasure_iff_norm] at hC ⊢
  intro ε hε
  have h1 := hC (ε / 2) (half_pos hε)
  have h2 := tendsto_measure_remainder2 hX hY hR hm (ε := ε / 2 / K') (by positivity)
  set Bad : Set Ω := {ω | ¬ ∀ n, 0 < n → GoodSample (cdf ν) (fun i => W i ω) n}
  have hBad : P Bad = 0 := ae_iff.1 hgood
  have hup := (h1.add h2).add (tendsto_const_nhds (x := P Bad))
  rw [hBad, add_zero, add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop 0, hm.eventually (eventually_gt_atTop 0), hK]
    with n hn hmn hKn
  set A := {ω | ε / 2 ≤ ‖Cerr n ω - 0‖}
  set Rem := {ω | ∃ u ∈ Ioo (0 : ℝ) 1, ε / 2 / K' < √(m n : ℝ) *
      |(empCdf (fun i => X i ω) (m n) (empQuantile (fun i => Y i ω) n u) -
          cdf μX (empQuantile (fun i => Y i ω) n u)) -
        (empCdf (fun i => X i ω) (m n) (quantile μY u) - cdf μX (quantile μY u))|}
  refine (measure_mono (t := A ∪ Rem ∪ Bad) ?_).trans ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) hBad.le))
  intro ω hω
  by_contra hnot
  simp only [mem_union, not_or] at hnot
  obtain ⟨⟨hCω0, hBω0⟩, hgω⟩ := hnot
  have hg : GoodSample (cdf ν) (fun i => W i ω) n := (not_not.mp hgω) n hn
  have hCω : ‖Cerr n ω‖ < ε / 2 := by
    have h : ¬ (ε / 2 ≤ ‖Cerr n ω - 0‖) := hCω0
    rwa [sub_zero, not_le] at h
  have hKn' : √(n : ℝ) ≤ K' * √(m n : ℝ) :=
    hKn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  have hBω : ∀ u ∈ Ioo (0 : ℝ) 1, √(n : ℝ) *
      |(empCdf (fun i => X i ω) (m n) (empQuantile (fun i => Y i ω) n u) -
          cdf μX (empQuantile (fun i => Y i ω) n u)) -
        (empCdf (fun i => X i ω) (m n) (quantile μY u) - cdf μX (quantile μY u))| ≤ ε / 2 := by
    intro u hu
    have h := not_lt.mp fun h => hBω0 ⟨u, hu, h⟩
    set D := |(empCdf (fun i => X i ω) (m n) (empQuantile (fun i => Y i ω) n u) -
          cdf μX (empQuantile (fun i => Y i ω) n u)) -
        (empCdf (fun i => X i ω) (m n) (quantile μY u) - cdf μX (quantile μY u))|
    have hD : 0 ≤ D := abs_nonneg _
    calc √(n : ℝ) * D ≤ K' * √(m n : ℝ) * D := mul_le_mul_of_nonneg_right hKn' hD
      _ = K' * (√(m n : ℝ) * D) := by ring
      _ ≤ K' * (ε / 2 / K') := mul_le_mul_of_nonneg_left h hK'0.le
      _ = ε / 2 := by field_simp
  have hω' : ε ≤ ‖ppProc2 μX μY (fun i => X i ω) (fun i => Y i ω) (m n) n -
      lin2 hR (fun i => X i ω) (fun i => Y i ω) (m n) n - 0‖ := hω
  rw [sub_zero] at hω'
  set x : ℕ → ℝ := fun i => X i ω
  set y : ℕ → ℝ := fun i => Y i ω
  set w : ℕ → ℝ := fun i => W i ω
  have hpt : ∀ᵐ u ∂unifP,
      ‖((ppProc2 μX μY x y (m n) n - lin2 hR x y (m n) n : L1Unit) : ℝ → ℝ) u‖ₑ ≤
        ‖(Cerr n ω : ℝ → ℝ) u‖ₑ + ENNReal.ofReal (ε / 2) := by
    have hz := comp_mul_ae_eq hH hPQ.1 hq (Lp.stronglyMeasurable
      (empProcL1 hH hPQ.lintegral_lt_top w n)).measurable
      (((monotone_empCdf w n).measurable.sub hH.measurable).const_mul (√(n : ℝ)))
      (coeFn_empProcL1 hH hPQ.lintegral_lt_top w hn)
    filter_upwards [Lp.coeFn_sub (ppProc2 μX μY x y (m n) n) (lin2 hR x y (m n) n),
      coeFn_ppProc2 μX μY x y (m n) n,
      Lp.coeFn_add ((√(n : ℝ) / √(m n : ℝ)) • linX μX μY x (m n)) (linY hR y n),
      Lp.coeFn_smul (√(n : ℝ) / √(m n : ℝ)) (linX μX μY x (m n)),
      coeFn_linX (μX := μX) (μY := μY) x (m n), coeFn_linY hR y n,
      Lp.coeFn_sub (quantProcL1 hH hPQ.lintegral_lt_top w n)
        (derivMap hH hPQ.1 hq (empProcL1 hH hPQ.lintegral_lt_top w n)),
      coeFn_quantProcL1 hH hPQ.lintegral_lt_top w hg,
      Integrable.coeFn_toL1 (integrable_derivFun hH hPQ.1 hq
        (empProcL1 hH hPQ.lintegral_lt_top w n)), hz, ae_restrict_mem measurableSet_Ioo]
      with u e1 e2 e3 e3' e3x e3y e4 e5 e6 e7 hu
    have eC : (Cerr n ω : ℝ → ℝ) u = √(n : ℝ) * (cdf μX (empQuantile y n u) -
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
    have eL : ((ppProc2 μX μY x y (m n) n - lin2 hR x y (m n) n : L1Unit) : ℝ → ℝ) u =
        √(n : ℝ) * ((empCdf x (m n) (empQuantile y n u) - cdf μX (empQuantile y n u)) -
          (empCdf x (m n) (quantile μY u) - cdf μX (quantile μY u))) + (Cerr n ω : ℝ → ℝ) u := by
      have e3'' : ((lin2 hR x y (m n) n : L1Unit) : ℝ → ℝ) u =
          √(n : ℝ) / √(m n : ℝ) * ((√(m n : ℝ))⁻¹ *
            ∑ i ∈ Finset.range (m n), psi1 μX μY (x i) u) +
          (√(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, psi2 μX μY (y j) u := by
        rw [lin2, e3, Pi.add_apply, e3', Pi.smul_apply, e3x, e3y, smul_eq_mul]
      rw [e1, Pi.sub_apply, e2, e3'', lin2_apply_eq x y hmn hn hu, eC, ppPlot2_of_mem x y _ n hu,
        ppCurve_of_mem μX μY hu]
      ring
    rw [eL, add_comm]
    refine (enorm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [← ofReal_norm, Real.norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    have := hBω u hu
    rwa [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hlt : ENNReal.ofReal ‖(ppProc2 μX μY x y (m n) n - lin2 hR x y (m n) n : L1Unit)‖ <
      ENNReal.ofReal ε := by
    rw [ofReal_norm_L1Unit]
    calc ∫⁻ u, ‖((ppProc2 μX μY x y (m n) n - lin2 hR x y (m n) n : L1Unit) : ℝ → ℝ) u‖ₑ ∂unifP
        ≤ ∫⁻ u, (‖(Cerr n ω : ℝ → ℝ) u‖ₑ + ENNReal.ofReal (ε / 2)) ∂unifP := lintegral_mono_ae hpt
      _ = ENNReal.ofReal ‖Cerr n ω‖ + ENNReal.ofReal (ε / 2) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, Measure.restrict_apply_univ,
            Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one, ofReal_norm_L1Unit]
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
          ENNReal.add_lt_add_right ENNReal.ofReal_ne_top
            (ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨hCω, half_pos hε⟩)
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  exact absurd hω' (not_le.mpr ((ENNReal.ofReal_lt_ofReal_iff hε).mp hlt))

end QuantileProcess.PPProcess
