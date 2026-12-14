/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.PPProcess.Remainder
import QuantileProcess.QuantileL1.QuantileTheorem

/-!
# Linear representation of the P–P process (Theorem 2, first step)

Let `R` be absolutely continuous on `[0, 1]` with derivative `r = R'`. Let `H` be the cdf of
`F(Y_i)`, so that `H⁻¹ = R` on `(0, 1)` (Lemma 2). Define the influence function

  `ψ(x, y)(u) = (1{x ≤ Q(u)} - R(u)) - r(u) (1{F(y) ≤ R(u)} - H(R(u)))`

(`psi`) and `L_n = n^{-1/2} ∑_{i<n} ψ(X_i, Y_i) ∈ L¹(0, 1)` (`linN`). Then
`‖√n (R_n - R) - L_n‖_{L¹(0,1)} → 0` in probability (`tendstoInMeasure_ppProcN_sub_linN`).

On `(0, 1)`, `√n (R_n - R) - L_n = B_n + C_n`, where
* `B_n = √n [D_n(Q_n) - D_n(Q)]`, `D_n = F_n - F`, is negligible (`tendsto_measure_remainder`);
* `C_n = √n (H_n⁻¹ - H⁻¹) + r √n (H_n - H) ∘ R` is the remainder of the Bahadur-type
  linearization of the quantile process of the sample `F(Y_i)`. It tends to `0` in probability by
  Theorem 3.1, second assertion, of the Bernoulli paper (`tendstoInMeasure_quantProcL1_sub_bridge`).
  Its hypotheses hold: Property Q for the law of `F(Y_i)` (`propertyQ_map`), with quantile
  density `r` (`isQuantileDensity_map`).

A Brownian bridge is taken as given, as in the Bernoulli paper.
-/

namespace QuantileProcess.PPProcess

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
  QuantileProcess.QuantileL1
open scoped ENNReal

variable {μX μY : Measure ℝ} [IsProbabilityMeasure μY]

/-! ### Property Q for the law of `F(Y_i)` -/

section PropertyQ

variable (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1)
include hR

omit [IsProbabilityMeasure μY] in
theorem continuousOn_ppCurve_of_ac : ContinuousOn (ppCurve μX μY) (Icc 0 1) := by
  have := hR.continuousOn; rwa [uIcc_of_le zero_le_one] at this

theorem quantile_map_eq_ppCurve_of_ac {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    quantile (μY.map (cdf μX)) u = ppCurve μX μY u :=
  quantile_map_eq_ppCurve μX μY ((continuousOn_ppCurve_of_ac hR).mono Ioo_subset_Icc_self) hu

omit [IsProbabilityMeasure μY] in
theorem acOn_sub {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    AbsolutelyContinuousOnInterval (ppCurve μX μY) a b :=
  hR.mono (by rw [uIcc_of_le hab, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha.le hb.le)

theorem eqOn_quantile_map {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    EqOn (ppCurve μX μY) (quantile (μY.map (cdf μX))) (uIcc a b) := fun u hu => by
  rw [uIcc_of_le hab] at hu
  exact (quantile_map_eq_ppCurve_of_ac hR ⟨ha.trans_le hu.1, hu.2.trans_lt hb⟩).symm

/-- Property Q holds for the law of `F(Y_i)` when `R` is absolutely continuous. -/
theorem propertyQ_map : PropertyQ (μY.map (cdf μX)) := by
  refine ⟨fun a b ha hab hb => (acOn_sub hR ha hab hb).congr (eqOn_quantile_map hR ha hab hb), ?_⟩
  rw [lintegral_sqrt_lsMeasure (isCDF_cdf _)]
  exact lintegral_sqrt_cdf_map_lt_top μX μY

/-- `r = R'` is a quantile density for the law of `F(Y_i)`. -/
theorem isQuantileDensity_map :
    IsQuantileDensity (quantile (μY.map (cdf μX))) (deriv (ppCurve μX μY)) := by
  intro a b ha hab hb
  refine ⟨(acOn_sub hR ha hab hb).intervalIntegrable_deriv, ?_⟩
  rw [(acOn_sub hR ha hab hb).integral_deriv_eq_sub,
    ← eqOn_quantile_map hR ha hab hb right_mem_uIcc,
    ← eqOn_quantile_map hR ha hab hb left_mem_uIcc]

omit [IsProbabilityMeasure μY] in
theorem integrableOn_deriv_ppCurve : Integrable (deriv (ppCurve μX μY)) unifP := by
  have h := hR.intervalIntegrable_deriv
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h
  exact h.mono_set Ioo_subset_Ioc_self

end PropertyQ

/-! ### The influence function -/

section Psi

variable (μX μY)

/-- The influence function `ψ(x, y)(u)` of the P–P process. -/
noncomputable def psi (x y u : ℝ) : ℝ :=
  ((if x ≤ quantile μY u then 1 else 0) - ppCurve μX μY u) -
    deriv (ppCurve μX μY) u *
      ((if cdf μX y ≤ ppCurve μX μY u then 1 else 0) -
        cdf (μY.map (cdf μX)) (ppCurve μX μY u))

theorem measurable_psi :
    Measurable fun p : (ℝ × ℝ) × ℝ => psi μX μY p.1.1 p.1.2 p.2 := by
  have hR : Measurable (ppCurve μX μY) := (monotone_ppCurve μX μY).measurable
  have hQ : Measurable (quantile μY) := (isCDF_cdf μY).measurable_quantileFn
  have hF : Measurable (cdf μX) := measurable_cdf_coe μX
  have hH : Measurable (cdf (μY.map (cdf μX))) := (cdf _).mono.measurable
  unfold psi
  refine ((Measurable.ite (measurableSet_le measurable_fst.fst (hQ.comp measurable_snd))
    measurable_const measurable_const).sub (hR.comp measurable_snd)).sub
    (((measurable_deriv _).comp measurable_snd).mul ((Measurable.ite
      (measurableSet_le (hF.comp measurable_fst.snd) (hR.comp measurable_snd))
      measurable_const measurable_const).sub (hH.comp (hR.comp measurable_snd))))

omit [IsProbabilityMeasure μY] in
theorem abs_psi_le (x y u : ℝ) : |psi μX μY x y u| ≤ 1 + |deriv (ppCurve μX μY) u| := by
  have hRu := ppCurve_mem_Icc μX μY u
  have h1 : |(if x ≤ quantile μY u then (1 : ℝ) else 0) - ppCurve μX μY u| ≤ 1 := by
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith [hRu.1, hRu.2]
  have h2 : |(if cdf μX y ≤ ppCurve μX μY u then (1 : ℝ) else 0) -
      cdf (μY.map (cdf μX)) (ppCurve μX μY u)| ≤ 1 := by
    have := cdf_nonneg (μY.map (cdf μX)) (ppCurve μX μY u)
    have := cdf_le_one (μY.map (cdf μX)) (ppCurve μX μY u)
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  unfold psi
  calc _ ≤ |(if x ≤ quantile μY u then (1 : ℝ) else 0) - ppCurve μX μY u| +
        |deriv (ppCurve μX μY) u * ((if cdf μX y ≤ ppCurve μX μY u then 1 else 0) -
          cdf (μY.map (cdf μX)) (ppCurve μX μY u))| := abs_sub _ _
    _ ≤ 1 + |deriv (ppCurve μX μY) u| * 1 := by
        rw [abs_mul]; gcongr
    _ = _ := by ring

variable {μX μY}

theorem memLp_psi (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1) (x y : ℝ) :
    MemLp (psi μX μY x y) 1 unifP := by
  refine memLp_one_iff_integrable.mpr (Integrable.mono'
    ((integrable_const (1 : ℝ)).add (integrableOn_deriv_ppCurve hR).abs) ?_
    (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact abs_psi_le μX μY x y u))
  exact ((measurable_psi μX μY).comp ((measurable_const : Measurable fun _ : ℝ => (x, y)).prodMk
    measurable_id)).aestronglyMeasurable

/-- `L_n = n^{-1/2} ∑_{i<n} ψ(x_i, y_i)` in `L¹(0, 1)`. -/
noncomputable def linN (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1) (x y : ℕ → ℝ)
    (n : ℕ) : L1Unit :=
  (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, (memLp_psi hR (x i) (y i)).toLp (psi μX μY (x i) (y i))

theorem coeFn_linN (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1) (x y : ℕ → ℝ)
    (n : ℕ) :
    (linN hR x y n : ℝ → ℝ) =ᵐ[unifP]
      fun u => (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, psi μX μY (x i) (y i) u := by
  have hsum := Lp.coeFn_finsetSum (μ := unifP) (p := 1) (Finset.range n)
    (fun i => (memLp_psi hR (x i) (y i)).toLp (psi μX μY (x i) (y i)))
  have hall : ∀ᵐ u ∂unifP, ∀ i ∈ Finset.range n,
      ((memLp_psi hR (x i) (y i)).toLp (psi μX μY (x i) (y i)) : ℝ → ℝ) u =
        psi μX μY (x i) (y i) u :=
    (Filter.eventually_all_finset _).mpr fun i _ => MemLp.coeFn_toLp _
  filter_upwards [Lp.coeFn_smul (√(n : ℝ))⁻¹ (∑ i ∈ Finset.range n,
    (memLp_psi hR (x i) (y i)).toLp (psi μX μY (x i) (y i))), hsum, hall] with u h1 h2 h3
  rw [linN, h1, Pi.smul_apply, h2, Finset.sum_apply, Finset.sum_congr rfl h3, smul_eq_mul]

/-- `∑_{i<n} 1{x_i ≤ t} = n F_n(t)`. -/
theorem sum_ind_eq (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (t : ℝ) :
    ∑ i ∈ Finset.range n, (if x i ≤ t then (1 : ℝ) else 0) = n * empCdf x n t := by
  unfold empCdf
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

omit [IsProbabilityMeasure μY] in
/-- The pointwise form of `L_n` on `(0, 1)`. -/
theorem linN_apply_eq (x y : ℕ → ℝ) {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, psi μX μY (x i) (y i) u =
      √(n : ℝ) * (empCdf x n (quantile μY u) - cdf μX (quantile μY u)) -
        deriv (ppCurve μX μY) u * (√(n : ℝ) *
          (empCdf (fun i => cdf μX (y i)) n (ppCurve μX μY u) -
            cdf (μY.map (cdf μX)) (ppCurve μX μY u))) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnR
  have hsq : (n : ℝ) = √(n : ℝ) * √(n : ℝ) := (Real.mul_self_sqrt hnR.le).symm
  simp only [psi, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  rw [sum_ind_eq x hn, sum_ind_eq (fun i => cdf μX (y i)) hn, ppCurve_of_mem μX μY hu]
  have e : (√(n : ℝ))⁻¹ * n = √(n : ℝ) := DKS.inv_sqrt_mul n
  linear_combination (empCdf x n (quantile μY u) - cdf μX (quantile μY u) -
    deriv (ppCurve μX μY) u * empCdf (fun i => cdf μX (y i)) n (cdf μX (quantile μY u)) +
    deriv (ppCurve μX μY) u * cdf (μY.map (cdf μX)) (cdf μX (quantile μY u))) * e

end Psi

/-! ### The linearization in probability -/

theorem ofReal_norm_L1Unit (f : L1Unit) :
    ENNReal.ofReal ‖f‖ = ∫⁻ u, ‖(f : ℝ → ℝ) u‖ₑ ∂unifP := by
  rw [L1.norm_eq_integral_norm, ofReal_integral_eq_lintegral_ofReal (L1.integrable_coeFn f).norm
    (ae_of_all _ fun _ => norm_nonneg _)]
  simp_rw [ofReal_norm]

/-- **Linear representation**: `‖√n (R_n - R) - n^{-1/2} ∑ ψ(X_i, Y_i)‖_{L¹(0,1)} → 0` in
probability when `R` is absolutely continuous. -/
theorem tendstoInMeasure_ppProcN_sub_linN [IsProbabilityMeasure μX] {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ}
    (hX : IIDSample μX P X) (hY : IIDSample μY P Y) {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {B : ℝ → Ω' → ℝ} (hB : IsBrownianBridge B P')
    (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1) :
    TendstoInMeasure P (fun n ω => ppProcN μX μY (fun i => X i ω) (fun i => Y i ω) n -
      linN hR (fun i => X i ω) (fun i => Y i ω) n) atTop (fun _ => 0) := by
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
  rw [tendstoInMeasure_iff_norm] at hC ⊢
  intro ε hε
  have h1 := hC (ε / 2) (half_pos hε)
  have h2 := tendsto_measure_remainder hX hY hR (half_pos hε)
  set Bad : Set Ω := {ω | ¬ ∀ n, 0 < n → GoodSample (cdf ν) (fun i => W i ω) n}
  have hBad : P Bad = 0 := ae_iff.1 hgood
  have hup := (h1.add h2).add (tendsto_const_nhds (x := P Bad))
  rw [hBad, add_zero, add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  set A := {ω | ε / 2 ≤ ‖Cerr n ω - 0‖}
  set Rem := {ω | ∃ u ∈ Ioo (0 : ℝ) 1, ε / 2 < √(n : ℝ) *
      |(empCdf (fun i => X i ω) n (empQuantile (fun i => Y i ω) n u) -
          cdf μX (empQuantile (fun i => Y i ω) n u)) -
        (empCdf (fun i => X i ω) n (quantile μY u) - cdf μX (quantile μY u))|}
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
  have hBω : ∀ u ∈ Ioo (0 : ℝ) 1, √(n : ℝ) *
      |(empCdf (fun i => X i ω) n (empQuantile (fun i => Y i ω) n u) -
          cdf μX (empQuantile (fun i => Y i ω) n u)) -
        (empCdf (fun i => X i ω) n (quantile μY u) - cdf μX (quantile μY u))| ≤ ε / 2 :=
    fun u hu => not_lt.mp fun h => hBω0 ⟨u, hu, h⟩
  have hω' : ε ≤ ‖ppProcN μX μY (fun i => X i ω) (fun i => Y i ω) n -
      linN hR (fun i => X i ω) (fun i => Y i ω) n - 0‖ := hω
  rw [sub_zero] at hω'
  -- the pointwise identity
  set x : ℕ → ℝ := fun i => X i ω
  set y : ℕ → ℝ := fun i => Y i ω
  set w : ℕ → ℝ := fun i => W i ω
  have hpt : ∀ᵐ u ∂unifP,
      ‖((ppProcN μX μY x y n - linN hR x y n : L1Unit) : ℝ → ℝ) u‖ₑ ≤
        ‖(Cerr n ω : ℝ → ℝ) u‖ₑ + ENNReal.ofReal (ε / 2) := by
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
    have eL : ((ppProcN μX μY x y n - linN hR x y n : L1Unit) : ℝ → ℝ) u =
        √(n : ℝ) * ((empCdf x n (empQuantile y n u) - cdf μX (empQuantile y n u)) -
          (empCdf x n (quantile μY u) - cdf μX (quantile μY u))) + (Cerr n ω : ℝ → ℝ) u := by
      rw [e1, Pi.sub_apply, e2, e3, linN_apply_eq x y hn hu, eC, ppPlot_of_mem x y n hu,
        ppCurve_of_mem μX μY hu]
      ring
    rw [eL, add_comm]
    refine (enorm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [← ofReal_norm, Real.norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    have := hBω u hu
    rwa [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hlt : ENNReal.ofReal ‖(ppProcN μX μY x y n - linN hR x y n : L1Unit)‖ <
      ENNReal.ofReal ε := by
    rw [ofReal_norm_L1Unit]
    calc ∫⁻ u, ‖((ppProcN μX μY x y n - linN hR x y n : L1Unit) : ℝ → ℝ) u‖ₑ ∂unifP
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
