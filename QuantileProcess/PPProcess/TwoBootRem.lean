/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.PPProcess.TwoBootLin
import QuantileProcess.PPProcess.Bootstrap

/-!
# The two-sample bootstrap remainder

* `norm_ppProc2_sub_lin2_le`: for any samples with good transformed `y`, if the composition
  remainder satisfies `√n |D_m(Q_n(u)) - D_m(Q(u))| ≤ s` on `(0, 1)`, then
  `‖√n (F_m ∘ Q_n - R) - (√(n/m) A_m + B_n)‖ ≤ ‖C_n‖ + s`.
* `remainder_le_of_good2`: the composition remainder of `(x, y)` at sizes `(m, n)` is at most `a`
  (in the `√m` scale) when `x` avoids the modulus bad set at size `m` and the empirical cdf of
  `F(y_i)` is uniformly close to `H`.
* `tendsto_integral_avg_remBoot2`: `E E*[2 ∧ ‖rem^*‖] → 0` for the resample with independent
  index maps `(I, J)`.
-/

namespace QuantileProcess.PPProcess

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
  QuantileProcess.QuantileL1
open scoped ENNReal

variable {μX μY : Measure ℝ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]

/-- `‖√n (F_m ∘ Q_n - R) - (√(n/m) A_m + B_n)‖ ≤ ‖C_n‖ + s` when the composition remainder is at
most `s`. -/
theorem norm_ppProc2_sub_lin2_le (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1)
    (x y : ℕ → ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hg : GoodSample (cdf (μY.map (cdf μX))) (fun i => cdf μX (y i)) n) {s : ℝ}
    (hs : ∀ u ∈ Ioo (0 : ℝ) 1, √(n : ℝ) *
      |(empCdf x m (empQuantile y n u) - cdf μX (empQuantile y n u)) -
        (empCdf x m (quantile μY u) - cdf μX (quantile μY u))| ≤ s) :
    ‖ppProc2 μX μY x y m n - lin2 hR x y m n‖ ≤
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
      ‖((ppProc2 μX μY x y m n - lin2 hR x y m n : L1Unit) : ℝ → ℝ) u‖ₑ ≤
        ‖(Cerr : ℝ → ℝ) u‖ₑ + ENNReal.ofReal s := by
    have hz := comp_mul_ae_eq hH hPQ.1 hq (Lp.stronglyMeasurable
      (empProcL1 hH hPQ.lintegral_lt_top w n)).measurable
      (((monotone_empCdf w n).measurable.sub hH.measurable).const_mul (√(n : ℝ)))
      (coeFn_empProcL1 hH hPQ.lintegral_lt_top w hn)
    filter_upwards [Lp.coeFn_sub (ppProc2 μX μY x y m n) (lin2 hR x y m n),
      coeFn_ppProc2 μX μY x y m n,
      Lp.coeFn_add ((√(n : ℝ) / √(m : ℝ)) • linX μX μY x m) (linY hR y n),
      Lp.coeFn_smul (√(n : ℝ) / √(m : ℝ)) (linX μX μY x m),
      coeFn_linX (μX := μX) (μY := μY) x m, coeFn_linY hR y n,
      Lp.coeFn_sub (quantProcL1 hH hPQ.lintegral_lt_top w n)
        (derivMap hH hPQ.1 hq (empProcL1 hH hPQ.lintegral_lt_top w n)),
      coeFn_quantProcL1 hH hPQ.lintegral_lt_top w hg,
      Integrable.coeFn_toL1 (integrable_derivFun hH hPQ.1 hq
        (empProcL1 hH hPQ.lintegral_lt_top w n)), hz, ae_restrict_mem measurableSet_Ioo]
      with u e1 e2 e3 e3' e3x e3y e4 e5 e6 e7 hu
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
    have eL : ((ppProc2 μX μY x y m n - lin2 hR x y m n : L1Unit) : ℝ → ℝ) u =
        √(n : ℝ) * ((empCdf x m (empQuantile y n u) - cdf μX (empQuantile y n u)) -
          (empCdf x m (quantile μY u) - cdf μX (quantile μY u))) + (Cerr : ℝ → ℝ) u := by
      have e3'' : ((lin2 hR x y m n : L1Unit) : ℝ → ℝ) u =
          √(n : ℝ) / √(m : ℝ) * ((√(m : ℝ))⁻¹ * ∑ i ∈ Finset.range m, psi1 μX μY (x i) u) +
          (√(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, psi2 μX μY (y j) u := by
        rw [lin2, e3, Pi.add_apply, e3', Pi.smul_apply, e3x, e3y, smul_eq_mul]
      rw [e1, Pi.sub_apply, e2, e3'', lin2_apply_eq x y hm hn hu, eC, ppPlot2_of_mem x y m n hu,
        ppCurve_of_mem μX μY hu]
      ring
    rw [eL, add_comm]
    refine (enorm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [← ofReal_norm, Real.norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    have := hs u hu
    rwa [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h : ENNReal.ofReal ‖(ppProc2 μX μY x y m n - lin2 hR x y m n : L1Unit)‖ ≤
      ENNReal.ofReal (‖Cerr‖ + s) := by
    rw [ofReal_norm_L1Unit, ENNReal.ofReal_add (norm_nonneg _) hs0]
    calc ∫⁻ u, ‖((ppProc2 μX μY x y m n - lin2 hR x y m n : L1Unit) : ℝ → ℝ) u‖ₑ ∂unifP
        ≤ ∫⁻ u, (‖(Cerr : ℝ → ℝ) u‖ₑ + ENNReal.ofReal s) ∂unifP := lintegral_mono_ae hpt
      _ = ENNReal.ofReal ‖Cerr‖ + ENNReal.ofReal s := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, Measure.restrict_apply_univ,
            Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one, ofReal_norm_L1Unit]
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (norm_nonneg _) hs0)).mp h

/-- The composition remainder at sizes `(m, n)` is at most `a` in the `√m` scale when `x` avoids
the modulus bad set at size `m` and `F(y_i)` has a uniformly close empirical cdf. -/
theorem remainder_le_of_good2 (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1)
    (x y : ℕ → ℝ) {m n : ℕ} (hn : 0 < n)
    (hgood : ∀ i < n, cdf μX (y i) ∈ Icc (ppCurve μX μY 0) (ppCurve μX μY 1))
    {η θ : ℝ} (hηθ : 3 * η = θ) {M : ℕ}
    (hθR : ∀ v ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1, dist v w < θ →
      dist (ppCurve μX μY v) (ppCurve μX μY w) < 1 / 2 ^ M) (hη : 0 < η)
    (hsup : ∀ t, |empCdf (fun i => cdf μX (y i)) n t - cdf (μY.map (cdf μX)) t| ≤ η) {a : ℝ}
    (hmod : (fun j : Fin m => x j) ∉ DKS.modBad (cdf μX) m (1 / 2 ^ M) a) :
    ∀ u ∈ Ioo (0 : ℝ) 1, √(m : ℝ) *
      |(empCdf x m (empQuantile y n u) - cdf μX (empQuantile y n u)) -
        (empCdf x m (quantile μY u) - cdf μX (quantile μY u))| ≤ a := by
  intro u hu
  set R := ppCurve μX μY
  have hRc : ContinuousOn R (Ioo 0 1) := (continuousOn_ppCurve_of_ac hR).mono Ioo_subset_Icc_self
  obtain ⟨hlo, hhi⟩ := ppCurve_sandwich μX μY hRc hn hgood hsup hu
  set lo := max (u - η) 0
  set hi := min (u + η) 1
  have hlo_u : lo ≤ u := max_le (by linarith) hu.1.le
  have hu_hi : u ≤ hi := le_min (by linarith) hu.2.le
  have hloI : lo ∈ Icc (0 : ℝ) 1 := ⟨le_max_right _ _, hlo_u.trans hu.2.le⟩
  have hhiI : hi ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le.trans hu_hi, min_le_right _ _⟩
  have hdist : dist hi lo < θ := by
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    have : hi ≤ u + η := min_le_left _ _
    have : u - η ≤ lo := le_max_left _ _
    linarith
  have hRlohi := hθR hi hhiI lo hloI hdist
  rw [Real.dist_eq] at hRlohi
  have hRu_lo := monotone_ppCurve μX μY hlo_u
  have hRu_hi := monotone_ppCurve μX μY hu_hi
  have hRu : R u = cdf μX (quantile μY u) := ppCurve_of_mem μX μY hu
  have hclose : |cdf μX (quantile μY u) - cdf μX (empQuantile y n u)| < 1 / 2 ^ M := by
    rw [← hRu, abs_lt]
    rw [abs_lt] at hRlohi
    constructor <;> linarith
  have hmain := abs_sub_le_of_notMem_modBad hmod hclose
  simpa only [empCdf_finSeq_restrict x] using hmain

/-! ### Averages over pairs of index maps -/

theorem avg_prod_fst {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂] [Nonempty W₂] (g : W₁ → ℝ) :
    (Fintype.card (W₁ × W₂) : ℝ)⁻¹ * ∑ w : W₁ × W₂, g w.1 =
      (Fintype.card W₁ : ℝ)⁻¹ * ∑ i, g i := by
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, mul_inv]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  have hc2 : (Fintype.card W₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

theorem avg_prod_snd {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂] [Nonempty W₁] (g : W₂ → ℝ) :
    (Fintype.card (W₁ × W₂) : ℝ)⁻¹ * ∑ w : W₁ × W₂, g w.2 =
      (Fintype.card W₂ : ℝ)⁻¹ * ∑ j, g j := by
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, mul_inv]
  rw [Finset.sum_comm]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  have hc1 : (Fintype.card W₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

/-! ### The averaged bootstrap remainder -/

section Avg

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y : ℕ → Ω → ℝ}

/-- The remainder of the linear representation for the resample with index maps `(I, J)`. -/
noncomputable def remBoot2 (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1)
    (x y : ℕ → ℝ) (m n : ℕ) (w : (Fin m → Fin m) × (Fin n → Fin n)) : ℝ :=
  ‖ppProc2 μX μY (resample x m w.1) (resample y n w.2) m n -
    lin2 hR (resample x m w.1) (resample y n w.2) m n‖

theorem measurable_lin2 (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1)
    {Ω' : Type*} [MeasurableSpace Ω'] {X' Y' : ℕ → Ω' → ℝ} (hX : ∀ i, Measurable (X' i))
    (hY : ∀ i, Measurable (Y' i)) (m n : ℕ) :
    Measurable fun ω => lin2 hR (fun i => X' i ω) (fun i => Y' i ω) m n := by
  have h1 : Measurable fun ω => linX μX μY (fun i => X' i ω) m :=
    (measurable_linX_seq m).comp (measurable_pi_iff.mpr hX)
  have h2 : Measurable fun ω => linY hR (fun i => Y' i ω) n :=
    (measurable_linY_seq hR n).comp (measurable_pi_iff.mpr hY)
  show Measurable fun ω => (√(n : ℝ) / √(m : ℝ)) • linX μX μY (fun i => X' i ω) m +
    linY hR (fun i => Y' i ω) n
  exact (h1.const_smul (√(n : ℝ) / √(m : ℝ))).add h2

theorem measurable_remBoot2 (h : Core.TwoSample μX μY P X Y)
    (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1) (m n : ℕ)
    (w : (Fin m → Fin m) × (Fin n → Fin n)) :
    Measurable fun ω => remBoot2 hR (fun i => X i ω) (fun i => Y i ω) m n w := by
  have hXr := measurable_resample h.fst m w.1
  have hYr := measurable_resample h.snd n w.2
  exact ((measurable_ppProc2 μX μY hXr hYr m n).sub (measurable_lin2 hR hXr hYr m n)).norm

/-- `E E*[2 ∧ ‖rem^*‖] → 0` for the two-sample bootstrap. -/
theorem tendsto_integral_avg_remBoot2 (h : Core.TwoSample μX μY P X Y)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : ℝ → Ω' → ℝ} (hB : IsBrownianBridge B P')
    (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ᶠ n : ℕ in atTop, √(n : ℝ) ≤ K * √(m n : ℝ)) :
    Tendsto (fun n => ∫ ω, (Fintype.card ((Fin (m n) → Fin (m n)) × (Fin n → Fin n)) : ℝ)⁻¹ *
      ∑ w, min 2 (remBoot2 hR (fun i => X i ω) (fun i => Y i ω) (m n) n w) ∂P) atTop (𝓝 0) := by
  set ν := μY.map (cdf μX) with hνdef
  have hH := isCDF_cdf ν
  have hPQ := propertyQ_map hR
  have hq := isQuantileDensity_map hR
  have hX := h.fst
  have hY := h.snd
  have hW := hY.comp_measurable (measurable_cdf_coe μX)
  set W : ℕ → Ω → ℝ := fun i ω => cdf μX (Y i ω) with hWdef
  set R := ppCurve μX μY
  have hRcI := continuousOn_ppCurve_of_ac hR
  have hRu := isCompact_Icc.uniformContinuousOn_of_continuous hRcI
  rw [Metric.uniformContinuousOn_iff] at hRu
  have hg1 : ∀ᵐ ω ∂P, ∀ i, cdf μX (Y i ω) ∈ Icc (R 0) (R 1) := by
    refine ae_all_iff.2 fun i => ?_
    have h' := ae_mem_Icc_ppCurve μX μY
    rw [← hW.map_eq_of i] at h'
    exact ae_of_ae_map (hW.measurable i).aemeasurable h'
  have hg2 := ae_goodSample hW
  have hbr := tendsto_integral_avg_bootRem hPQ hW hB hq
  set Gb : ℕ → Ω → ℝ := fun n ω => (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ *
    ∑ J, min 2 (bootRem hH hPQ.lintegral_lt_top hPQ.1 hq (fun i => W i ω) n J) with hGb
  have hcard : ∀ (T : Type) [Fintype T] [Nonempty T], (0 : ℝ) < Fintype.card T := fun T _ _ =>
    Nat.cast_pos.mpr Fintype.card_pos
  set K' := K + 1 with hK'
  have hK'0 : 0 < K' := by rw [hK']; linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hc4 : Tendsto (fun c : ℝ => 5632 / c ^ 4) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  obtain ⟨c, hc1, hcε⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (hc4.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4)))).exists
  have hc0 : 0 < c := by linarith
  have hgeo : Tendsto (fun M : ℕ => 25 * c * (9 / 10 : ℝ) ^ M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 9 / 10)
      (by norm_num)).const_mul (25 * c)
  obtain ⟨M, hM⟩ := (hgeo.eventually (gt_mem_nhds
    (by positivity : (0 : ℝ) < ε / (8 * K')))).exists
  obtain ⟨θ, hθ, hθR⟩ := hRu (1 / 2 ^ M) (by positivity)
  set η := θ / 3 with hηdef
  have hη : 0 < η := by positivity
  have hsq : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have e2 : ∀ᶠ n : ℕ in atTop, 2 / √(m n : ℝ) < ε / (8 * K') :=
    hm.eventually ((tendsto_const_nhds.div_atTop hsq).eventually (gt_mem_nhds (by positivity)))
  have e3 : ∀ᶠ n : ℕ in atTop, 10 * c + 1 ≤ √(n : ℝ) * η :=
    (hsq.atTop_mul_const hη).eventually (eventually_ge_atTop _)
  have e4 : ∀ᶠ n : ℕ in atTop, ∫ ω, Gb n ω ∂P < ε / 4 :=
    hbr.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N, hN⟩ := ((hm.eventually (eventually_ge_atTop (max 1 (2 ^ M)))).and
    ((eventually_ge_atTop 1).and (e2.and (e3.and (e4.and hK))))).exists_forall_of_atTop
  refine ⟨N, fun n hnN => ?_⟩
  obtain ⟨hmn1, hn1, h2n, h3n, h4n, hKn⟩ := hN n hnN
  have hn : 0 < n := hn1
  have hm0 : 0 < m n := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hmn1)
  have : Nonempty (Fin (m n)) := ⟨⟨0, hm0⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hmlev : M ≤ DKS.level (m n) :=
    (Nat.le_log_of_pow_le (by norm_num) ((le_max_right _ _).trans hmn1)).trans (Nat.le_succ _)
  have hsqn : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  set a := 25 * c * (9 / 10 : ℝ) ^ M + 2 / √(m n : ℝ) with ha
  have ha0 : 0 ≤ a := by positivity
  have hKa : K' * a < ε / 4 := by
    have h8 : a < ε / (8 * K') + ε / (8 * K') := by rw [ha]; linarith
    calc K' * a < K' * (ε / (8 * K') + ε / (8 * K')) := mul_lt_mul_of_pos_left h8 hK'0
      _ = ε / 4 := by field_simp; ring
  have hKn' : √(n : ℝ) ≤ K' * √(m n : ℝ) :=
    hKn.trans (mul_le_mul_of_nonneg_right (by rw [hK']; linarith) (Real.sqrt_nonneg _))
  -- the exceptional events
  have hΨX : Measurable fun p : Ω × (Fin (m n) → Fin (m n)) => fun j => X (p.2 j) p.1 :=
    measurable_pi_iff.mpr fun j => measurable_from_prod_countable_left fun I =>
      hX.measurable (I j)
  have hΨW : Measurable fun p : Ω × (Fin n → Fin n) => fun j => W (p.2 j) p.1 :=
    measurable_pi_iff.mpr fun j => measurable_from_prod_countable_left fun J =>
      hW.measurable (J j)
  set A : Set (Ω × (Fin (m n) → Fin (m n))) :=
    {p | (fun j => X (p.2 j) p.1) ∈ DKS.modBad (cdf μX) (m n) (1 / 2 ^ M) a} with hAdef
  set Kb : Set (Ω × (Fin n → Fin n)) :=
    {p | (fun j => W (p.2 j) p.1) ∈ DKS.ksBad (cdf ν) n (10 * c + 1)} with hKdef
  have hAm : MeasurableSet A := hΨX (DKS.measurableSet_modBad _ _ _ _)
  have hKm : MeasurableSet Kb := hΨW (DKS.measurableSet_ksBad _ _ _)
  have hA := DKS.iid_boot_modBad_le μX hX hm0 hc0 hmlev
  have hKb := DKS.iid_boot_ksBad_le ν hW hn hc0
  set avgA : Ω → ℝ := fun ω => (Fintype.card (Fin (m n) → Fin (m n)) : ℝ)⁻¹ *
    ∑ I, A.indicator (fun _ => (1 : ℝ)) (ω, I)
  set avgK : Ω → ℝ := fun ω => (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ *
    ∑ J, Kb.indicator (fun _ => (1 : ℝ)) (ω, J)
  set Wn := (Fin (m n) → Fin (m n)) × (Fin n → Fin n)
  -- the pointwise bound
  have hpt : ∀ᵐ ω ∂P, (Fintype.card Wn : ℝ)⁻¹ *
      ∑ w, min 2 (remBoot2 hR (fun i => X i ω) (fun i => Y i ω) (m n) n w) ≤
      Gb n ω + K' * a + 2 * avgA ω + 2 * avgK ω := by
    filter_upwards [hg1, hg2] with ω hω1 hω2
    have hterm : ∀ w : Wn, min 2 (remBoot2 hR (fun i => X i ω) (fun i => Y i ω) (m n) n w) ≤
        min 2 (bootRem hH hPQ.lintegral_lt_top hPQ.1 hq (fun i => W i ω) n w.2) + K' * a +
          2 * A.indicator (fun _ => (1 : ℝ)) (ω, w.1) +
          2 * Kb.indicator (fun _ => (1 : ℝ)) (ω, w.2) := by
      rintro ⟨I, J⟩
      have hb0 : 0 ≤ min 2 (bootRem hH hPQ.lintegral_lt_top hPQ.1 hq (fun i => W i ω) n J) :=
        le_min zero_le_two (bootRem_nonneg _ _ _ _ _ _ _)
      have hiA : 0 ≤ A.indicator (fun _ => (1 : ℝ)) (ω, I) :=
        indicator_nonneg (fun _ _ => zero_le_one) _
      have hiK : 0 ≤ Kb.indicator (fun _ => (1 : ℝ)) (ω, J) :=
        indicator_nonneg (fun _ _ => zero_le_one) _
      have hKa0 : 0 ≤ K' * a := mul_nonneg hK'0.le ha0
      by_cases hAω : (ω, I) ∈ A
      · rw [indicator_of_mem hAω]
        linarith [min_le_left 2 (remBoot2 hR (fun i => X i ω) (fun i => Y i ω) (m n) n (I, J))]
      by_cases hKω : (ω, J) ∈ Kb
      · rw [indicator_of_mem hKω]
        linarith [min_le_left 2 (remBoot2 hR (fun i => X i ω) (fun i => Y i ω) (m n) n (I, J))]
      rw [indicator_of_notMem hAω, indicator_of_notMem hKω]
      simp only [mul_zero, add_zero]
      set x : ℕ → ℝ := fun i => X i ω
      set y : ℕ → ℝ := fun i => Y i ω
      have hgood' : ∀ i < n, cdf μX (resample y n J i) ∈ Icc (R 0) (R 1) := fun i hi => by
        simp only [resample, dite_eq_left hi]; exact hω1 _
      have hGS : GoodSample (cdf ν) (fun i => cdf μX (resample y n J i)) n :=
        (goodSample_congr fun i hi => by simp [resample, hi, hWdef, y]).mp
          (goodSample_resample (hω2 n hn) J)
      have hsup : ∀ t, |empCdf (fun i => cdf μX (resample y n J i)) n t - cdf ν t| ≤ η := by
        intro t
        have h1 := ks_le_of_notMem_ksBad hn hKω t
        have e : empCdf (finSeq fun j : Fin n => W (J j) ω) n =
            empCdf (fun i => cdf μX (resample y n J i)) n :=
          Core.empCdf_congr fun i hi => by simp [finSeq, resample, hi, hWdef, y]
        rw [e] at h1
        rw [← mul_le_mul_iff_of_pos_left hsqn]
        linarith
      have hmod : (fun j : Fin (m n) => resample x (m n) I j) ∉
          DKS.modBad (cdf μX) (m n) (1 / 2 ^ M) a := by
        have e : (fun j : Fin (m n) => resample x (m n) I j) = fun j => X (I j) ω := by
          funext j; simp [resample, x]
        rw [e]; exact hAω
      have hrem := remainder_le_of_good2 hR (resample x (m n) I) (resample y n J) hn hgood'
        (by rw [hηdef]; ring) hθR hη hsup hmod
      have hrem' : ∀ u ∈ Ioo (0 : ℝ) 1, √(n : ℝ) *
          |(empCdf (resample x (m n) I) (m n) (empQuantile (resample y n J) n u) -
              cdf μX (empQuantile (resample y n J) n u)) -
            (empCdf (resample x (m n) I) (m n) (quantile μY u) - cdf μX (quantile μY u))| ≤
          K' * a := by
        intro u hu
        set D := |(empCdf (resample x (m n) I) (m n) (empQuantile (resample y n J) n u) -
              cdf μX (empQuantile (resample y n J) n u)) -
            (empCdf (resample x (m n) I) (m n) (quantile μY u) - cdf μX (quantile μY u))|
        calc √(n : ℝ) * D ≤ K' * √(m n : ℝ) * D :=
              mul_le_mul_of_nonneg_right hKn' (abs_nonneg _)
          _ = K' * (√(m n : ℝ) * D) := by ring
          _ ≤ K' * a := mul_le_mul_of_nonneg_left (hrem u hu) hK'0.le
      have hnorm := norm_ppProc2_sub_lin2_le hR (resample x (m n) I) (resample y n J) hm0 hn
        hGS hrem'
      rw [norm_Cerr_resample_eq_bootRem hR y (hω2 n hn) J] at hnorm
      calc min 2 (remBoot2 hR x y (m n) n (I, J))
          ≤ min 2 (bootRem hH hPQ.lintegral_lt_top hPQ.1 hq (fun i => W i ω) n J + K' * a) :=
            min_le_min_left _ hnorm
        _ ≤ _ := min_two_add_le hKa0
    have hsum := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => hterm w
    have hc := (hcard Wn).le
    calc (Fintype.card Wn : ℝ)⁻¹ *
          ∑ w, min 2 (remBoot2 hR (fun i => X i ω) (fun i => Y i ω) (m n) n w)
        ≤ (Fintype.card Wn : ℝ)⁻¹ * ∑ w : Wn,
            (min 2 (bootRem hH hPQ.lintegral_lt_top hPQ.1 hq (fun i => W i ω) n w.2) + K' * a +
              2 * A.indicator (fun _ => (1 : ℝ)) (ω, w.1) +
              2 * Kb.indicator (fun _ => (1 : ℝ)) (ω, w.2)) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hc)
      _ = Gb n ω + K' * a + 2 * avgA ω + 2 * avgK ω := by
          simp only [Finset.sum_add_distrib, mul_add]
          rw [avg_prod_snd (W₁ := Fin (m n) → Fin (m n))
              (fun J => min 2 (bootRem hH hPQ.lintegral_lt_top hPQ.1 hq (fun i => W i ω) n J)),
            avg_prod_fst (W₂ := Fin n → Fin n)
              (fun I => 2 * A.indicator (fun _ => (1 : ℝ)) (ω, I)),
            avg_prod_snd (W₁ := Fin (m n) → Fin (m n))
              (fun J => 2 * Kb.indicator (fun _ => (1 : ℝ)) (ω, J))]
          have hconst : (Fintype.card Wn : ℝ)⁻¹ * ∑ _w : Wn, K' * a = K' * a := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ (hcard Wn).ne', one_mul]
          rw [hconst, ← Finset.mul_sum, ← Finset.mul_sum]
          simp only [hGb, avgA, avgK]
          ring
  -- integrate
  have hGbI : Integrable (Gb n) P := integrable_avg (W := fun n => Fin n → Fin n)
    (fun ω J => min 2 (bootRem hH hPQ.lintegral_lt_top hPQ.1 hq (fun i => W i ω) n J))
    (fun J => measurable_const.min (measurable_bootRem hPQ hW hq n J))
    (C := 2) fun ω J => (abs_of_nonneg (le_min zero_le_two (bootRem_nonneg _ _ _ _ _ _ _))).trans_le
      (min_le_left _ _)
  have hAI : Integrable avgA P := integrable_avg (W := fun n => Fin n → Fin n)
    (fun ω I => A.indicator (fun _ => (1 : ℝ)) (ω, I))
    (fun I => (measurable_const.indicator hAm).comp (measurable_id.prodMk measurable_const))
    (C := 1) fun ω I => by
      rw [abs_of_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)]
      by_cases hp : (ω, I) ∈ A <;> simp [hp]
  have hKI : Integrable avgK P := integrable_avg (W := fun n => Fin n → Fin n)
    (fun ω J => Kb.indicator (fun _ => (1 : ℝ)) (ω, J))
    (fun J => (measurable_const.indicator hKm).comp (measurable_id.prodMk measurable_const))
    (C := 1) fun ω J => by
      rw [abs_of_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)]
      by_cases hp : (ω, J) ∈ Kb <;> simp [hp]
  have hLI : Integrable (fun ω => (Fintype.card Wn : ℝ)⁻¹ *
      ∑ w, min 2 (remBoot2 hR (fun i => X i ω) (fun i => Y i ω) (m n) n w)) P := by
    refine (integrable_finsetSum _ fun w _ => ?_).const_mul _
    exact Integrable.of_bound (measurable_const.min (measurable_remBoot2 h hR (m n) n w)).aestronglyMeasurable 2
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_two
          (by unfold remBoot2; exact norm_nonneg _))]
        exact min_le_left _ _)
  have hint0 : 0 ≤ ∫ ω, (Fintype.card Wn : ℝ)⁻¹ *
      ∑ w, min 2 (remBoot2 hR (fun i => X i ω) (fun i => Y i ω) (m n) n w) ∂P :=
    integral_nonneg fun ω => mul_nonneg (inv_nonneg.mpr (hcard Wn).le)
      (Finset.sum_nonneg fun w _ => le_min zero_le_two (norm_nonneg _))
  have hAr : (P.prod (bootPi (m n))).real A ≤ 1408 / c ^ 4 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hA
  have hKr : (P.prod (bootPi n)).real Kb ≤ 1408 / c ^ 4 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hKb
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hint0]
  calc ∫ ω, (Fintype.card Wn : ℝ)⁻¹ *
        ∑ w, min 2 (remBoot2 hR (fun i => X i ω) (fun i => Y i ω) (m n) n w) ∂P
      ≤ ∫ ω, (Gb n ω + K' * a + 2 * avgA ω + 2 * avgK ω) ∂P :=
        integral_mono_ae hLI (((hGbI.add (integrable_const _)).add (hAI.const_mul 2)).add
          (hKI.const_mul 2)) hpt
    _ = ∫ ω, Gb n ω ∂P + K' * a + 2 * (P.prod (bootPi (m n))).real A +
          2 * (P.prod (bootPi n)).real Kb := by
        have i1 : Integrable (fun ω => Gb n ω + K' * a) P := hGbI.add (integrable_const _)
        have i4 : Integrable (fun ω => 2 * avgA ω) P := hAI.const_mul 2
        have i2 : Integrable (fun ω => Gb n ω + K' * a + 2 * avgA ω) P := i1.add i4
        have i3 : Integrable (fun ω => 2 * avgK ω) P := hKI.const_mul 2
        rw [integral_add i2 i3, integral_add i1 i4,
          integral_add hGbI (integrable_const _), integral_const, probReal_univ, one_smul,
          integral_const_mul (2 : ℝ) avgA, integral_const_mul (2 : ℝ) avgK,
          integral_avg_indicator hm0 hAm, integral_avg_indicator hn hKm]
    _ < ε := by
        have h5632 : (5632 : ℝ) / c ^ 4 = 4 * (1408 / c ^ 4) := by ring
        have hAK : 2 * (P.prod (bootPi (m n))).real A + 2 * (P.prod (bootPi n)).real Kb <
            ε / 4 := by linarith
        linarith

end Avg

end QuantileProcess.PPProcess
