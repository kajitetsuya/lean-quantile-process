/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.PPProcess.BootstrapRem

/-!
# Bootstrap consistency (Theorem 2, second assertion)

For Efron's bootstrap with uniform index maps `I : Fin n → Fin n`, the bootstrap P–P process is
`√n (R_n^* - R_n)`, where `R_n^*` is the P–P plot of the resample `(x_{I_j}, y_{I_j})`
(`ppBoot`). If `R` is absolutely continuous, then

  `d_BL(𝓛*(√n (R_n^* - R_n)), ν) → 0` in probability (`tendstoInMeasure_dBL_ppBoot`),

where `𝓛*` is the conditional law given the data and `ν` is the Gaussian limit of Theorem 2.

The proof is not the paper's. `√n (R_n^* - R_n) = L_n^* + (rem_n^* - rem_n)`, where `L_n^*` is the
bootstrap of the linear term and `rem` is the remainder of the linear representation. The
coupling bound for `d_BL` gives
`d_BL(𝓛*(√n (R_n^* - R_n)), ν) ≤ E*[2 ∧ ‖rem_n^*‖] + 2 ∧ ‖rem_n‖ + d_BL(𝓛*(L_n^*), ν)`.

* The last term tends to `0` almost surely (`ae_tendsto_dBL_linBoot`).
* The middle term tends to `0` in probability (`tendstoInMeasure_ppProcN_sub_linN`).
* For the first, `‖rem_n^*‖ ≤ bootRem + a` off an event of small probability under the joint law
  of the data and `I`. Here `bootRem` is the Bernoulli bootstrap quantile remainder, with
  `E E*[2 ∧ bootRem] → 0`. The exceptional event is controlled by Core's bootstrap modulus and
  Kolmogorov–Smirnov bounds (`DKS.iid_boot_modBad_le`, `DKS.iid_boot_ksBad_le`).
-/

namespace QuantileProcess.PPProcess

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
  QuantileProcess.QuantileL1
open scoped ENNReal

/-! ### Averages over the index map -/

theorem integral_bootPi {n : ℕ} (hn : 0 < n) (f : (Fin n → Fin n) → ℝ) :
    ∫ I, f I ∂bootPi n = (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ * ∑ I, f I := by
  have := isProbabilityMeasure_unifFin hn
  have : IsProbabilityMeasure (bootPi n) := by unfold bootPi; infer_instance
  rw [integral_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hs : (bootPi n).real {I} = (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ := by
    have h1 : bootPi n {I} = ((n : ℝ≥0∞)⁻¹) ^ n := by
      rw [bootPi, Measure.pi_singleton]
      simp [unifFin]
    rw [measureReal_def, h1, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, inv_pow]
  rw [hs, smul_eq_mul]
  exact Integrable.of_finite

theorem integral_avg_indicator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {S : Set (Ω × (Fin n → Fin n))}
    (hS : MeasurableSet S) :
    ∫ ω, (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ * ∑ I, S.indicator (fun _ => (1 : ℝ)) (ω, I) ∂P =
      (P.prod (bootPi n)).real S := by
  have := isProbabilityMeasure_unifFin hn
  have : IsProbabilityMeasure (bootPi n) := by unfold bootPi; infer_instance
  have e : ∀ ω, (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ * ∑ I, S.indicator (fun _ => (1 : ℝ)) (ω, I) =
      ∫ I, S.indicator (fun _ => (1 : ℝ)) (ω, I) ∂bootPi n := fun ω =>
    (integral_bootPi hn _).symm
  simp_rw [e]
  rw [← integral_prod (fun p => S.indicator (fun _ => (1 : ℝ)) p)
    ((integrable_const (1 : ℝ)).indicator hS), integral_indicator_const _ hS, smul_eq_mul, mul_one]

/-! ### The remainder of a resample -/

section Remainder

variable {μX μY : Measure ℝ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]

theorem ks_le_of_notMem_ksBad {R : Measure ℝ} [IsProbabilityMeasure R] {n : ℕ} (hn : 0 < n)
    {M : ℝ} {v : Fin n → ℝ} (hv : v ∉ DKS.ksBad (cdf R) n M) (t : ℝ) :
    √(n : ℝ) * |empCdf (finSeq v) n t - cdf R t| ≤ M := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hq : ∀ q : ℚ, |empCdf (finSeq v) n q - cdf R q| ≤ M / √(n : ℝ) := fun q => by
    rw [le_div_iff₀ hs, mul_comm]
    exact not_lt.mp fun h => hv (mem_iUnion.2 ⟨q, h⟩)
  have hsup : ⨆ t, |empCdf (finSeq v) n t - cdf R t| ≤ M / √(n : ℝ) := by
    rw [iSup_abs_empCdf_sub_eq_rat]
    exact ciSup_le hq
  have := (le_ciSup (bddAbove_abs_empCdf_sub (finSeq v) n R) t).trans hsup
  rw [le_div_iff₀ hs] at this
  linarith

/-- The composition remainder of a sample is at most `a` when the transformed sample is good, the
empirical cdf of `F(y_i)` is uniformly within `η` of `H`, and the `x` sample avoids the modulus
bad set at level `m`. -/
theorem remainder_le_of_good (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1)
    (x y : ℕ → ℝ) {n : ℕ} (hn : 0 < n)
    (hgood : ∀ i < n, cdf μX (y i) ∈ Icc (ppCurve μX μY 0) (ppCurve μX μY 1))
    {η θ : ℝ} (hηθ : 3 * η = θ) {m : ℕ}
    (hθR : ∀ v ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1, dist v w < θ →
      dist (ppCurve μX μY v) (ppCurve μX μY w) < 1 / 2 ^ m) (hη : 0 < η)
    (hsup : ∀ t, |empCdf (fun i => cdf μX (y i)) n t - cdf (μY.map (cdf μX)) t| ≤ η) {a : ℝ}
    (hmod : (fun j : Fin n => x j) ∉ DKS.modBad (cdf μX) n (1 / 2 ^ m) a) :
    ∀ u ∈ Ioo (0 : ℝ) 1, √(n : ℝ) *
      |(empCdf x n (empQuantile y n u) - cdf μX (empQuantile y n u)) -
        (empCdf x n (quantile μY u) - cdf μX (quantile μY u))| ≤ a := by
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
  have hclose : |cdf μX (quantile μY u) - cdf μX (empQuantile y n u)| < 1 / 2 ^ m := by
    rw [← hRu, abs_lt]
    rw [abs_lt] at hRlohi
    constructor <;> linarith
  have hmain := abs_sub_le_of_notMem_modBad hmod hclose
  simpa only [empCdf_finSeq_restrict x] using hmain

end Remainder

/-! ### Theorem 2, second assertion -/

/-- The bootstrap P–P process `√n (R_n^* - R_n)` for the index map `I`. -/
noncomputable def ppBoot (μX μY : Measure ℝ) [IsProbabilityMeasure μY] (x y : ℕ → ℝ) (n : ℕ)
    (I : Fin n → Fin n) : L1Unit :=
  ppProcN μX μY (resample x n I) (resample y n I) n - ppProcN μX μY x y n

theorem min_two_add_le_min_add_min {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min 2 (a + b) ≤ min 2 a + min 2 b := by
  rcases le_total a 2 with h1 | h1 <;> rcases le_total b 2 with h2 | h2
  · rw [min_eq_right h1, min_eq_right h2]; exact min_le_right _ _
  · rw [min_eq_right h1, min_eq_left h2]; linarith [min_le_left 2 (a + b)]
  · rw [min_eq_left h1, min_eq_right h2]; linarith [min_le_left 2 (a + b)]
  · rw [min_eq_left h1, min_eq_left h2]; linarith [min_le_left 2 (a + b)]

/-! ### The bootstrap remainder in expectation -/

section Main

variable {μX μY : Measure ℝ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ}

/-- The norm of the remainder of the linear representation for the resample. -/
noncomputable def remBoot (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1)
    (x y : ℕ → ℝ) (n : ℕ) (I : Fin n → Fin n) : ℝ :=
  ‖ppProcN μX μY (resample x n I) (resample y n I) n -
    linN hR (resample x n I) (resample y n I) n‖

theorem measurable_remBoot (h : IIDPairSample μX μY P X Y)
    (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1) (n : ℕ) (I : Fin n → Fin n) :
    Measurable fun ω => remBoot hR (fun i => X i ω) (fun i => Y i ω) n I := by
  have hXr := measurable_resample h.fst n I
  have hYr := measurable_resample h.snd n I
  exact ((measurable_ppProcN μX μY hXr hYr n).sub (measurable_linN hR hXr hYr n)).norm

/-- `E E*[2 ∧ ‖rem_n^*‖] → 0`. -/
theorem tendsto_integral_avg_remBoot (h : IIDPairSample μX μY P X Y)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : ℝ → Ω' → ℝ} (hB : IsBrownianBridge B P')
    (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1) :
    Tendsto (fun n => ∫ ω, (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ *
      ∑ I, min 2 (remBoot hR (fun i => X i ω) (fun i => Y i ω) n I) ∂P) atTop (𝓝 0) := by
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
    ∑ I, min 2 (bootRem hH hPQ.lintegral_lt_top hPQ.1 hq (fun i => W i ω) n I) with hGb
  have hcard : ∀ n, (0 : ℝ) < Fintype.card (Fin n → Fin n) := fun n =>
    Nat.cast_pos.mpr Fintype.card_pos
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- the constants
  have hc4 : Tendsto (fun c : ℝ => 5632 / c ^ 4) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  obtain ⟨c, hc1, hcε⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (hc4.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4)))).exists
  have hc0 : 0 < c := by linarith
  have hgeo : Tendsto (fun m : ℕ => 25 * c * (9 / 10 : ℝ) ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 9 / 10)
      (by norm_num)).const_mul (25 * c)
  obtain ⟨m, hm⟩ := (hgeo.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 8))).exists
  obtain ⟨θ, hθ, hθR⟩ := hRu (1 / 2 ^ m) (by positivity)
  set η := θ / 3 with hηdef
  have hη : 0 < η := by positivity
  have hsq : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have e2 : ∀ᶠ n : ℕ in atTop, 2 / √(n : ℝ) < ε / 8 :=
    (tendsto_const_nhds.div_atTop hsq).eventually (gt_mem_nhds (by positivity))
  have e3 : ∀ᶠ n : ℕ in atTop, 10 * c + 1 ≤ √(n : ℝ) * η :=
    (hsq.atTop_mul_const hη).eventually (eventually_ge_atTop _)
  have e4 : ∀ᶠ n : ℕ in atTop, ∫ ω, Gb n ω ∂P < ε / 4 :=
    hbr.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N, hN⟩ := ((eventually_ge_atTop (max 1 (2 ^ m))).and (e2.and (e3.and e4))).exists_forall_of_atTop
  refine ⟨N, fun n hnN => ?_⟩
  obtain ⟨hn1, h2n, h3n, h4n⟩ := hN n hnN
  have hn : 0 < n := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hn1)
  have hmlev : m ≤ DKS.level n :=
    (Nat.le_log_of_pow_le (by norm_num) ((le_max_right _ _).trans hn1)).trans (Nat.le_succ _)
  have hsqn : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  set a := 25 * c * (9 / 10 : ℝ) ^ m + 2 / √(n : ℝ) with ha
  have ha0 : 0 ≤ a := by positivity
  -- the exceptional events
  have hΨX : Measurable fun p : Ω × (Fin n → Fin n) => fun j => X (p.2 j) p.1 :=
    measurable_pi_iff.mpr fun j => measurable_from_prod_countable_left fun I => hX.measurable (I j)
  have hΨW : Measurable fun p : Ω × (Fin n → Fin n) => fun j => W (p.2 j) p.1 :=
    measurable_pi_iff.mpr fun j => measurable_from_prod_countable_left fun I => hW.measurable (I j)
  set A : Set (Ω × (Fin n → Fin n)) :=
    {p | (fun j => X (p.2 j) p.1) ∈ DKS.modBad (cdf μX) n (1 / 2 ^ m) a} with hAdef
  set K : Set (Ω × (Fin n → Fin n)) :=
    {p | (fun j => W (p.2 j) p.1) ∈ DKS.ksBad (cdf ν) n (10 * c + 1)} with hKdef
  have hAm : MeasurableSet A := hΨX (DKS.measurableSet_modBad _ _ _ _)
  have hKm : MeasurableSet K := hΨW (DKS.measurableSet_ksBad _ _ _)
  have hA := DKS.iid_boot_modBad_le μX hX hn hc0 hmlev
  have hK := DKS.iid_boot_ksBad_le ν hW hn hc0
  set avgA : Ω → ℝ := fun ω => (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ *
    ∑ I, A.indicator (fun _ => (1 : ℝ)) (ω, I)
  set avgK : Ω → ℝ := fun ω => (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ *
    ∑ I, K.indicator (fun _ => (1 : ℝ)) (ω, I)
  -- the pointwise bound
  have hpt : ∀ᵐ ω ∂P, (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ *
      ∑ I, min 2 (remBoot hR (fun i => X i ω) (fun i => Y i ω) n I) ≤
      Gb n ω + a + 2 * avgA ω + 2 * avgK ω := by
    filter_upwards [hg1, hg2] with ω hω1 hω2
    have hterm : ∀ I, min 2 (remBoot hR (fun i => X i ω) (fun i => Y i ω) n I) ≤
        min 2 (bootRem hH hPQ.lintegral_lt_top hPQ.1 hq (fun i => W i ω) n I) + a +
          2 * A.indicator (fun _ => (1 : ℝ)) (ω, I) + 2 * K.indicator (fun _ => (1 : ℝ)) (ω, I) := by
      intro I
      have hb0 : 0 ≤ min 2 (bootRem hH hPQ.lintegral_lt_top hPQ.1 hq (fun i => W i ω) n I) :=
        le_min zero_le_two (bootRem_nonneg _ _ _ _ _ _ _)
      have hiA : 0 ≤ A.indicator (fun _ => (1 : ℝ)) (ω, I) := indicator_nonneg (fun _ _ => zero_le_one) _
      have hiK : 0 ≤ K.indicator (fun _ => (1 : ℝ)) (ω, I) := indicator_nonneg (fun _ _ => zero_le_one) _
      by_cases hAω : (ω, I) ∈ A
      · rw [indicator_of_mem hAω]; linarith [min_le_left 2 (remBoot hR (fun i => X i ω)
          (fun i => Y i ω) n I)]
      by_cases hKω : (ω, I) ∈ K
      · rw [indicator_of_mem hKω]; linarith [min_le_left 2 (remBoot hR (fun i => X i ω)
          (fun i => Y i ω) n I)]
      rw [indicator_of_notMem hAω, indicator_of_notMem hKω]
      simp only [mul_zero, add_zero]
      set x : ℕ → ℝ := fun i => X i ω
      set y : ℕ → ℝ := fun i => Y i ω
      have hgood' : ∀ i < n, cdf μX (resample y n I i) ∈ Icc (R 0) (R 1) := fun i hi => by
        simp only [resample, dite_eq_left hi]; exact hω1 _
      have hGS : GoodSample (cdf ν) (fun i => cdf μX (resample y n I i)) n :=
        (goodSample_congr fun i hi => by simp [resample, hi, hWdef, y]).mp
          (goodSample_resample (hω2 n hn) I)
      have hsup : ∀ t, |empCdf (fun i => cdf μX (resample y n I i)) n t - cdf ν t| ≤ η := by
        intro t
        have h1 := ks_le_of_notMem_ksBad hn hKω t
        have e : empCdf (finSeq fun j : Fin n => W (I j) ω) n =
            empCdf (fun i => cdf μX (resample y n I i)) n :=
          Core.empCdf_congr fun i hi => by simp [finSeq, resample, hi, hWdef, y]
        rw [e] at h1
        rw [← mul_le_mul_iff_of_pos_left hsqn]
        linarith
      have hmod : (fun j : Fin n => resample x n I j) ∉ DKS.modBad (cdf μX) n (1 / 2 ^ m) a := by
        have e : (fun j : Fin n => resample x n I j) = fun j => X (I j) ω := by
          funext j; simp [resample, x]
        rw [e]; exact hAω
      have hrem := remainder_le_of_good hR (resample x n I) (resample y n I) hn hgood'
        (by rw [hηdef]; ring) hθR hη hsup hmod
      have hnorm := norm_ppProcN_sub_linN_le hR (resample x n I) (resample y n I) hn hGS hrem
      rw [norm_Cerr_resample_eq_bootRem hR y (hω2 n hn) I] at hnorm
      calc min 2 (remBoot hR x y n I)
          ≤ min 2 (bootRem hH hPQ.lintegral_lt_top hPQ.1 hq (fun i => W i ω) n I + a) :=
            min_le_min_left _ hnorm
        _ ≤ _ := min_two_add_le ha0
    have hsum := Finset.sum_le_sum fun I (_ : I ∈ Finset.univ) => hterm I
    have hc := (hcard n).le
    calc (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ *
          ∑ I, min 2 (remBoot hR (fun i => X i ω) (fun i => Y i ω) n I)
        ≤ (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ * ∑ I, (min 2 (bootRem hH hPQ.lintegral_lt_top
            hPQ.1 hq (fun i => W i ω) n I) + a + 2 * A.indicator (fun _ => (1 : ℝ)) (ω, I) +
              2 * K.indicator (fun _ => (1 : ℝ)) (ω, I)) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hc)
      _ = Gb n ω + a + 2 * avgA ω + 2 * avgK ω := by
          simp only [hGb, avgA, avgK, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]
          field_simp
  -- integrate
  have hGbI : Integrable (Gb n) P := integrable_avg (W := fun n => Fin n → Fin n)
    (fun ω I => min 2 (bootRem hH hPQ.lintegral_lt_top hPQ.1 hq (fun i => W i ω) n I))
    (fun I => measurable_const.min (measurable_bootRem hPQ hW hq n I))
    (C := 2) fun ω I => (abs_of_nonneg (le_min zero_le_two (bootRem_nonneg _ _ _ _ _ _ _))).trans_le
      (min_le_left _ _)
  have hAI : Integrable avgA P := integrable_avg (W := fun n => Fin n → Fin n)
    (fun ω I => A.indicator (fun _ => (1 : ℝ)) (ω, I))
    (fun I => (measurable_const.indicator hAm).comp (measurable_id.prodMk measurable_const))
    (C := 1) fun ω I => by
      rw [abs_of_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)]
      by_cases hp : (ω, I) ∈ A <;> simp [hp]
  have hKI : Integrable avgK P := integrable_avg (W := fun n => Fin n → Fin n)
    (fun ω I => K.indicator (fun _ => (1 : ℝ)) (ω, I))
    (fun I => (measurable_const.indicator hKm).comp (measurable_id.prodMk measurable_const))
    (C := 1) fun ω I => by
      rw [abs_of_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)]
      by_cases hp : (ω, I) ∈ K <;> simp [hp]
  have hLI : Integrable (fun ω => (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ *
      ∑ I, min 2 (remBoot hR (fun i => X i ω) (fun i => Y i ω) n I)) P :=
    integrable_avg (W := fun n => Fin n → Fin n)
      (fun ω I => min 2 (remBoot hR (fun i => X i ω) (fun i => Y i ω) n I))
      (fun I => measurable_const.min (measurable_remBoot h hR n I))
      (C := 2) fun ω I => (abs_of_nonneg (le_min zero_le_two (norm_nonneg _))).trans_le
        (min_le_left _ _)
  have hint0 : 0 ≤ ∫ ω, (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ *
      ∑ I, min 2 (remBoot hR (fun i => X i ω) (fun i => Y i ω) n I) ∂P :=
    integral_nonneg fun ω => mul_nonneg (inv_nonneg.mpr (hcard n).le)
      (Finset.sum_nonneg fun I _ => le_min zero_le_two (norm_nonneg _))
  have hAr : (P.prod (bootPi n)).real A ≤ 1408 / c ^ 4 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hA
  have hKr : (P.prod (bootPi n)).real K ≤ 1408 / c ^ 4 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hK
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hint0]
  calc ∫ ω, (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ *
        ∑ I, min 2 (remBoot hR (fun i => X i ω) (fun i => Y i ω) n I) ∂P
      ≤ ∫ ω, (Gb n ω + a + 2 * avgA ω + 2 * avgK ω) ∂P :=
        integral_mono_ae hLI (((hGbI.add (integrable_const a)).add (hAI.const_mul 2)).add
          (hKI.const_mul 2)) hpt
    _ = ∫ ω, Gb n ω ∂P + a + 2 * (P.prod (bootPi n)).real A + 2 * (P.prod (bootPi n)).real K := by
        have i1 : Integrable (fun ω => Gb n ω + a) P := hGbI.add (integrable_const a)
        have i4 : Integrable (fun ω => 2 * avgA ω) P := hAI.const_mul 2
        have i2 : Integrable (fun ω => Gb n ω + a + 2 * avgA ω) P := i1.add i4
        have i3 : Integrable (fun ω => 2 * avgK ω) P := hKI.const_mul 2
        rw [integral_add i2 i3, integral_add i1 i4,
          integral_add hGbI (integrable_const a), integral_const, probReal_univ, one_smul,
          integral_const_mul (2 : ℝ) avgA, integral_const_mul (2 : ℝ) avgK,
          integral_avg_indicator hn hAm,
          integral_avg_indicator hn hKm]
    _ < ε := by
        have : a < ε / 4 := by rw [ha]; linarith
        have h5632 : (5632 : ℝ) / c ^ 4 = 4 * (1408 / c ^ 4) := by ring
        have hAK : 2 * (P.prod (bootPi n)).real A + 2 * (P.prod (bootPi n)).real K < ε / 4 := by
          linarith
        linarith

end Main

/-! ### Theorem 2 -/

section Final

variable {μX μY : Measure ℝ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ}

/-- **Theorem 2**, second assertion (bootstrap consistency): if `R` is absolutely continuous and
`ν` is the limit of the linear term (equivalently, of the P–P process), then
`d_BL(𝓛*(√n (R_n^* - R_n)), ν) → 0` in probability. -/
theorem tendstoInMeasure_dBL_ppBoot (h : IIDPairSample μX μY P X Y)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : ℝ → Ω' → ℝ} (hB : IsBrownianBridge B P')
    (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1) {ν : Measure L1Unit}
    [IsProbabilityMeasure ν]
    (hlin : TendstoInDistribution (fun n ω => linN hR (fun i => X i ω) (fun i => Y i ω) n)
      atTop id (fun _ => P) ν) :
    TendstoInMeasure P (fun n ω => dBL (bootLaw n fun I =>
      ppBoot μX μY (fun i => X i ω) (fun i => Y i ω) n I) ν) atTop (fun _ => 0) := by
  have hcard : ∀ n, (0 : ℝ) < Fintype.card (Fin n → Fin n) := fun n =>
    Nat.cast_pos.mpr Fintype.card_pos
  set rem : ℕ → Ω → ℝ := fun n ω => ‖ppProcN μX μY (fun i => X i ω) (fun i => Y i ω) n -
    linN hR (fun i => X i ω) (fun i => Y i ω) n‖ with hremdef
  set avgB : ℕ → Ω → ℝ := fun n ω => (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ *
    ∑ I, min 2 (remBoot hR (fun i => X i ω) (fun i => Y i ω) n I) with havgB
  set dL : ℕ → Ω → ℝ := fun n ω => dBL (bootLaw n fun I =>
    linBoot hR (fun i => X i ω) (fun i => Y i ω) n I) ν with hdL
  -- the deterministic bound
  have hbound : ∀ n ω, dBL (bootLaw n fun I => ppBoot μX μY (fun i => X i ω) (fun i => Y i ω) n I)
      ν ≤ (avgB n ω + min 2 (rem n ω)) + 1 * dL n ω := by
    intro n ω
    set x : ℕ → ℝ := fun i => X i ω
    set y : ℕ → ℝ := fun i => Y i ω
    have h1 := dBL_triangle (bootLaw n fun I => ppBoot μX μY x y n I)
      (bootLaw n fun I => linBoot hR x y n I) ν
    have h2 := dBL_unifLaw_le (fun I => ppBoot μX μY x y n I) (fun I => linBoot hR x y n I)
    have h3 : ∀ I, min 2 (dist (ppBoot μX μY x y n I) (linBoot hR x y n I)) ≤
        min 2 (remBoot hR x y n I) + min 2 (rem n ω) := by
      intro I
      have hd : dist (ppBoot μX μY x y n I) (linBoot hR x y n I) ≤
          remBoot hR x y n I + rem n ω := by
        rw [dist_eq_norm, ppBoot, linBoot_eq, remBoot]
        have : ppProcN μX μY (resample x n I) (resample y n I) n - ppProcN μX μY x y n -
            (linN hR (resample x n I) (resample y n I) n - linN hR x y n) =
            (ppProcN μX μY (resample x n I) (resample y n I) n -
              linN hR (resample x n I) (resample y n I) n) -
            (ppProcN μX μY x y n - linN hR x y n) := by abel
        rw [this]
        exact norm_sub_le _ _
      exact (min_le_min_left _ hd).trans (min_two_add_le_min_add_min (norm_nonneg _)
        (norm_nonneg _))
    have h4 : (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ *
        ∑ I, min 2 (dist (ppBoot μX μY x y n I) (linBoot hR x y n I)) ≤
        avgB n ω + min 2 (rem n ω) := by
      calc (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ *
            ∑ I, min 2 (dist (ppBoot μX μY x y n I) (linBoot hR x y n I))
          ≤ (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ *
              ∑ I, (min 2 (remBoot hR x y n I) + min 2 (rem n ω)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun I _ => h3 I)
              (inv_nonneg.mpr (hcard n).le)
        _ = avgB n ω + min 2 (rem n ω) := by
            simp only [havgB, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul]
            have := (hcard n).ne'
            field_simp
            rfl
    simp only [hdL, one_mul]
    linarith
  -- the three terms
  have hN : TendstoInMeasure P rem atTop (fun _ => 0) := by
    have hl := tendstoInMeasure_ppProcN_sub_linN h.fst h.snd hB hR
    rw [tendstoInMeasure_iff_norm] at hl ⊢
    intro ε hε
    simpa only [sub_zero, norm_norm, hremdef] using hl ε hε
  have hT2 : TendstoInMeasure P (fun n ω => min 2 (rem n ω)) atTop (fun _ => 0) :=
    TendstoInMeasure.of_abs_le_add (K := 0) le_rfl hN hN (Eventually.of_forall fun n =>
      ae_of_all _ fun ω => by
        rw [zero_mul, add_zero, abs_of_nonneg (le_min zero_le_two (norm_nonneg _))]
        exact min_le_right _ _)
  have hT1 : TendstoInMeasure P avgB atTop (fun _ => 0) :=
    tendstoInMeasure_of_tendsto_integral (fun n ω => mul_nonneg (inv_nonneg.mpr (hcard n).le)
      (Finset.sum_nonneg fun I _ => le_min zero_le_two (norm_nonneg _)))
      (fun n => integrable_avg (W := fun n => Fin n → Fin n)
        (fun ω I => min 2 (remBoot hR (fun i => X i ω) (fun i => Y i ω) n I))
        (fun I => measurable_const.min (measurable_remBoot h hR n I))
        (C := 2) fun ω I => (abs_of_nonneg (le_min zero_le_two (norm_nonneg _))).trans_le
          (min_le_left _ _))
      (tendsto_integral_avg_remBoot h hB hR)
  have hT3 : TendstoInMeasure P dL atTop (fun _ => 0) := by
    refine tendstoInMeasure_of_tendsto_ae (fun n => ?_) (ae_tendsto_dBL_linBoot h hR ν hlin)
    refine (measurable_dBL_unifLaw (fun I => ?_) ν).aestronglyMeasurable
    rw [show (fun ω => linBoot hR (fun i => X i ω) (fun i => Y i ω) n I) = fun ω =>
      linN hR (resample (fun i => X i ω) n I) (resample (fun i => Y i ω) n I) n -
        linN hR (fun i => X i ω) (fun i => Y i ω) n from funext fun ω => linBoot_eq hR _ _ n I]
    exact (measurable_linN hR (measurable_resample h.fst n I) (measurable_resample h.snd n I) n).sub
      (measurable_linN hR h.measurableX h.measurableY n)
  have hT12 : TendstoInMeasure P (fun n ω => avgB n ω + min 2 (rem n ω)) atTop (fun _ => 0) :=
    TendstoInMeasure.of_abs_le_add (K := 1) zero_le_one hT1 hT2 (Eventually.of_forall fun n =>
      ae_of_all _ fun ω => by
        have h0 : 0 ≤ avgB n ω := mul_nonneg (inv_nonneg.mpr (hcard n).le)
          (Finset.sum_nonneg fun I _ => le_min zero_le_two (norm_nonneg _))
        have h1 : 0 ≤ min 2 (rem n ω) := le_min zero_le_two (norm_nonneg _)
        rw [one_mul]
        exact le_of_eq (abs_of_nonneg (add_nonneg h0 h1)))
  exact TendstoInMeasure.of_abs_le_add zero_le_one hT12 hT3 (Eventually.of_forall fun n =>
    ae_of_all _ fun ω => by
      rw [abs_of_nonneg (dBL_nonneg _ _)]
      exact hbound n ω)

/-- **Theorem 2** (sufficiency): if the P–P curve `R` is absolutely continuous on `[0, 1]`, there
is a centered Gaussian measure `ν` on `L¹(0, 1)` such that
* `√n (R_n - R) → ν` in distribution in `L¹(0, 1)`;
* for bounded measurable `g`, `f ↦ ∫_0^1 f g` has law `N(0, Var ∫ ψ(X_1, Y_1) g)` under `ν`,
  where `ψ` is the influence function `psi`;
* the bootstrap is consistent: `d_BL(𝓛*(√n (R_n^* - R_n)), ν) → 0` in probability.

A Brownian bridge is taken as given. -/
theorem sufficiency {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : ℝ → Ω' → ℝ} (h : IIDPairSample μX μY P X Y) (hB : IsBrownianBridge B P')
    (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1) :
    ∃ ν : Measure L1Unit, ∃ _ : IsGaussian ν, (∀ L : StrongDual ℝ L1Unit, ∫ f, L f ∂ν = 0) ∧
      (∀ g : ℝ → ℝ, Measurable g → ∀ C : ℝ, (∀ u, |g u| ≤ C) →
        ν.map (integralMul g) =
          gaussianReal 0 (Var[fun ω => psiInt μX μY g (X 0 ω, Y 0 ω); P]).toNNReal) ∧
      TendstoInDistribution (fun n ω => ppProcN μX μY (fun i => X i ω) (fun i => Y i ω) n)
        atTop id (fun _ => P) ν ∧
      TendstoInMeasure P (fun n ω => dBL (bootLaw n fun I =>
        ppBoot μX μY (fun i => X i ω) (fun i => Y i ω) n I) ν) atTop (fun _ => 0) := by
  obtain ⟨ν, hνG, hν0, hlin, hconv⟩ := tendstoInDistribution_ppProcN h hB hR
  refine ⟨ν, hνG, hν0, fun g hg C hgC => map_integralMul_eq_gaussianReal h hR hlin hg hgC,
    hconv, tendstoInMeasure_dBL_ppBoot h hB hR hlin⟩

end Final

end QuantileProcess.PPProcess
