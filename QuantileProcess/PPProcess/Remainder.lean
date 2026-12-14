/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.PPProcess.Necessity
import QuantileProcess.Core.Empirical.Modulus

/-!
# The composition remainder `B_n` is negligible

Write `D_n = F_n - F` for the empirical process of the `X` sample. In the decomposition of the
P–P process used for Theorem 2,

  `B_n(u) = √n [D_n(Q_n(u)) - D_n(Q(u))]`, `u ∈ (0, 1)`.

`tendsto_measure_remainder`: if `R` is absolutely continuous on `[0, 1]`, then for every
`ε > 0`, `P(∃ u ∈ (0, 1), |B_n(u)| > ε) → 0`. The proof combines two facts.

* Asymptotic equicontinuity of `√n D_n` in the `F` scale (`DKS.iid_modBad_le`, transferred from
  rational to real arguments by right continuity: `abs_sub_le_of_notMem_modBad`).
* Uniform consistency of `F ∘ Q_n` for `R`. By Lemma 2, `F ∘ Q_n = H_n⁻¹` and `R = H⁻¹` on
  `(0, 1)`, where `H` is the cdf of `F(Y_i)`. `‖H_n - H‖_∞ ≤ η` gives
  `R(u - η) ≤ H_n⁻¹(u) ≤ R(u + η)`, clamped at the endpoints (`ppCurve_sandwich`), and `R` is
  uniformly continuous on `[0, 1]`. The endpoint clamps use that every `F(Y_i)` lies in
  `[R(0), R(1)]` almost surely (`ae_cdf_mem_Icc`).

Only the marginals of the sample enter.
-/

namespace QuantileProcess.PPProcess

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
  QuantileProcess.QuantileL1
open scoped ENNReal

/-! ### From rational to real arguments -/

theorem abs_sub_le_of_notMem_modBad {R : Measure ℝ} [IsProbabilityMeasure R] {n : ℕ}
    {δ a : ℝ} {x : Fin n → ℝ} (hx : x ∉ DKS.modBad (cdf R) n δ a) {s t : ℝ}
    (hst : |cdf R s - cdf R t| < δ) :
    √(n : ℝ) * |(empCdf (finSeq x) n t - cdf R t) - (empCdf (finSeq x) n s - cdf R s)| ≤ a := by
  by_contra hlt
  rw [not_le] at hlt
  set E := empCdf (finSeq x) n
  have hseq : ∀ y : ℝ, ∃ q : ℕ → ℚ, Tendsto (fun k => ((q k : ℚ) : ℝ)) atTop (𝓝[≥] y) := by
    intro y
    have hq : ∀ k : ℕ, ∃ q : ℚ, y < q ∧ (q : ℝ) < y + 1 / ((k : ℝ) + 1) := fun k =>
      exists_rat_btwn (lt_add_of_pos_right y (by positivity))
    choose q hq using hq
    refine ⟨q, tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => (hq k).1.le⟩⟩
    have hup : Tendsto (fun k : ℕ => y + 1 / ((k : ℝ) + 1)) atTop (𝓝 y) := by
      simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => y) atTop (𝓝 y)).add
        tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun k => (hq k).1.le) fun k => (hq k).2.le
  obtain ⟨q, hq⟩ := hseq s
  obtain ⟨r, hr⟩ := hseq t
  have hFq := ((cdf R).right_continuous s).tendsto.comp hq
  have hFr := ((cdf R).right_continuous t).tendsto.comp hr
  have hEq := (rightCts_empCdf (finSeq x) n s).tendsto.comp hq
  have hEr := (rightCts_empCdf (finSeq x) n t).tendsto.comp hr
  have h1 : Tendsto (fun k => |cdf R (q k) - cdf R (r k)|) atTop (𝓝 |cdf R s - cdf R t|) :=
    (hFq.sub hFr).abs
  have h2 : Tendsto (fun k => √(n : ℝ) * |(E (r k) - cdf R (r k)) - (E (q k) - cdf R (q k))|)
      atTop (𝓝 (√(n : ℝ) * |(E t - cdf R t) - (E s - cdf R s)|)) :=
    (((hEr.sub hFr).sub (hEq.sub hFq)).abs).const_mul _
  obtain ⟨k, hk1, hk2⟩ := ((h1.eventually (gt_mem_nhds hst)).and
    (h2.eventually (lt_mem_nhds hlt))).exists
  exact hx (mem_iUnion.2 ⟨q k, mem_iUnion.2 ⟨r k, hk1, hk2⟩⟩)

/-! ### The law of `F(Y_i)` at the endpoints of `R` -/

section Endpoints

variable (μX μY : Measure ℝ) [IsProbabilityMeasure μY]

theorem quantile_map_eq_ppCurve (hRc : ContinuousOn (ppCurve μX μY) (Ioo 0 1)) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) : quantile (μY.map (cdf μX)) u = ppCurve μX μY u := by
  rw [quantile_map_eq_leftLim μX μY hu]
  exact (monotone_ppCurve μX μY).continuousWithinAt_Iio_iff_leftLim_eq.1
    ((hRc.continuousAt (Ioo_mem_nhds hu.1 hu.2)).continuousWithinAt)

theorem cdf_map_ppCurve_one : cdf (μY.map (cdf μX)) (ppCurve μX μY 1) = 1 := by
  set ν := μY.map (cdf μX)
  refine le_antisymm (cdf_le_one _ _) (not_lt.mp fun hlt => ?_)
  set v := (cdf ν (ppCurve μX μY 1) + 1) / 2 with hv
  have h0 := cdf_nonneg ν (ppCurve μX μY 1)
  have hvI : v ∈ Ioo (0 : ℝ) 1 := ⟨by rw [hv]; linarith, by rw [hv]; linarith⟩
  have hq : quantile ν v ≤ ppCurve μX μY 1 :=
    (quantile_map_le_ppCurve μX μY hvI).trans (monotone_ppCurve μX μY hvI.2.le)
  have := ((isCDF_cdf ν).quantile_le_iff hvI).mp hq
  rw [hv] at this
  linarith

theorem cdf_map_eq_zero_of_lt {x : ℝ} (hx : x < ppCurve μX μY 0) :
    cdf (μY.map (cdf μX)) x = 0 := by
  set ν := μY.map (cdf μX)
  refine le_antisymm (not_lt.mp fun hlt => ?_) (cdf_nonneg _ _)
  set v := min (cdf ν x) (1 / 2) with hv
  have hvI : v ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min hlt (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  have hw : v / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hvI.1], by linarith [hvI.2]⟩
  have hxq : x < quantile ν v :=
    hx.trans_le ((monotone_ppCurve μX μY hw.1.le).trans
      (ppCurve_le_quantile_map μX μY hw hvI (by linarith [hvI.1])))
  have := (isCDF_cdf ν).apply_lt_of_lt_quantile hvI hxq
  linarith [min_le_left (cdf ν x) (1 / 2)]

/-- Almost every value of `F(Y_i)` lies in `[R(0), R(1)]`. -/
theorem ae_mem_Icc_ppCurve :
    ∀ᵐ z ∂(μY.map (cdf μX)), z ∈ Icc (ppCurve μX μY 0) (ppCurve μX μY 1) := by
  set ν := μY.map (cdf μX)
  have hlo : ν (Iio (ppCurve μX μY 0)) = 0 := by
    have : Iio (ppCurve μX μY 0) = ⋃ k : ℕ, Iic (ppCurve μX μY 0 - 1 / ((k : ℝ) + 1)) := by
      ext z
      simp only [mem_Iio, mem_iUnion, mem_Iic]
      constructor
      · intro hz
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hz)
        exact ⟨k, by linarith⟩
      · rintro ⟨k, hk⟩
        have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
    rw [this]
    refine measure_iUnion_null fun k => ?_
    rw [← ofReal_cdf, cdf_map_eq_zero_of_lt μX μY (by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith), ENNReal.ofReal_zero]
  have hhi : ν (Ioi (ppCurve μX μY 1)) = 0 := by
    rw [← compl_Iic, prob_compl_eq_zero_iff measurableSet_Iic, ← ofReal_cdf,
      cdf_map_ppCurve_one, ENNReal.ofReal_one]
  rw [ae_iff]
  refine measure_mono_null (fun z hz => ?_) (measure_union_null hlo hhi)
  simp only [mem_ofPred_eq, mem_Icc, not_and_or, not_le] at hz
  rcases hz with hz | hz
  · exact Or.inl hz
  · exact Or.inr hz

end Endpoints

/-! ### The quantile sandwich -/

section Sandwich

variable (μX μY : Measure ℝ) [IsProbabilityMeasure μY]

/-- If `‖H_n - H‖_∞ ≤ η` and all `F(y_i)` lie in `[R(0), R(1)]`, then
`R(max(u - η, 0)) ≤ F(Q_n(u)) ≤ R(min(u + η, 1))` on `(0, 1)`. -/
theorem ppCurve_sandwich (hRc : ContinuousOn (ppCurve μX μY) (Ioo 0 1)) {y : ℕ → ℝ} {n : ℕ}
    (hn : 0 < n)
    (hgood : ∀ i < n, cdf μX (y i) ∈ Icc (ppCurve μX μY 0) (ppCurve μX μY 1)) {η : ℝ}
    (hsup : ∀ x, |empCdf (fun i => cdf μX (y i)) n x - cdf (μY.map (cdf μX)) x| ≤ η)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ppCurve μX μY (max (u - η) 0) ≤ cdf μX (empQuantile y n u) ∧
      cdf μX (empQuantile y n u) ≤ ppCurve μX μY (min (u + η) 1) := by
  set ν := μY.map (cdf μX)
  set Hn := empCdf (fun i => cdf μX (y i)) n
  have hHn : IsCDF Hn := isCDF_empCdf _ hn
  rw [← empQuantile_comp (cdf μX).mono y hn hu]
  constructor
  · refine le_of_forall_lt fun x hx => lt_quantileFn_of_lt hHn hu ?_
    by_cases h : 0 < u - η
    · rw [max_eq_left h.le] at hx
      have hv : u - η ∈ Ioo (0 : ℝ) 1 := ⟨h, by linarith [hu.2, (abs_nonneg _).trans (hsup 0)]⟩
      rw [← quantile_map_eq_ppCurve μX μY hRc hv] at hx
      have h1 := (isCDF_cdf ν).apply_lt_of_lt_quantile hv hx
      have h2 := (abs_le.mp (hsup x)).2
      linarith
    · rw [max_eq_right (not_lt.mp h)] at hx
      rw [show Hn x = 0 from empCdf_eq_zero_of_lt fun i hi => hx.trans_le (hgood i hi).1]
      exact hu.1
  · rw [empQuantile, (hHn.quantile_le_iff hu)]
    by_cases h : u + η < 1
    · rw [min_eq_left h.le]
      have hv : u + η ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1, (abs_nonneg _).trans (hsup 0)], h⟩
      have h1 := (isCDF_cdf ν).le_apply_quantile hv
      have hq : quantileFn (cdf ν) (u + η) = ppCurve μX μY (u + η) :=
        quantile_map_eq_ppCurve μX μY hRc hv
      rw [hq] at h1
      have h2 := (abs_le.mp (hsup (ppCurve μX μY (u + η)))).1
      linarith
    · rw [min_eq_right (not_lt.mp h),
        show Hn (ppCurve μX μY 1) = 1 from empCdf_eq_one_of_le hn fun i hi => (hgood i hi).2]
      exact hu.2.le

end Sandwich

/-! ### The remainder -/

/-- **The composition remainder is negligible**: if `R` is absolutely continuous on `[0, 1]`,
then `P(∃ u ∈ (0, 1), √n |D_n(Q_n(u)) - D_n(Q(u))| > ε) → 0` for every `ε > 0`, where
`D_n = F_n - F`. -/
theorem tendsto_measure_remainder {μX μY : Measure ℝ} [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ} (hX : IIDSample μX P X) (hY : IIDSample μY P Y)
    (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => P {ω | ∃ u ∈ Ioo (0 : ℝ) 1, ε < √(n : ℝ) *
      |(empCdf (fun i => X i ω) n (empQuantile (fun i => Y i ω) n u) -
          cdf μX (empQuantile (fun i => Y i ω) n u)) -
        (empCdf (fun i => X i ω) n (quantile μY u) - cdf μX (quantile μY u))|})
      atTop (𝓝 0) := by
  set ν := μY.map (cdf μX)
  have hW := hY.comp_measurable (measurable_cdf_coe μX)
  set R := ppCurve μX μY
  have hRcI : ContinuousOn R (Icc 0 1) := by
    have := hR.continuousOn; rwa [uIcc_of_le zero_le_one] at this
  have hRc : ContinuousOn R (Ioo 0 1) := hRcI.mono Ioo_subset_Icc_self
  have hRu := isCompact_Icc.uniformContinuousOn_of_continuous hRcI
  rw [Metric.uniformContinuousOn_iff] at hRu
  -- good samples
  have hgood : ∀ᵐ ω ∂P, ∀ i, cdf μX (Y i ω) ∈ Icc (R 0) (R 1) := by
    refine ae_all_iff.2 fun i => ?_
    have h := ae_mem_Icc_ppCurve μX μY
    rw [← hW.map_eq_of i] at h
    exact ae_of_ae_map (hW.measurable i).aemeasurable h
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  by_cases hηtop : η = ⊤
  · exact Eventually.of_forall fun _ => hηtop ▸ le_top
  have hηr : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hηtop
  -- the constant `c`
  have hc4 : Tendsto (fun c : ℝ => 22 / c ^ 4) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  obtain ⟨c, hc1, hcη⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (hc4.eventually (gt_mem_nhds (half_pos hηr)))).exists
  have hc0 : 0 < c := by linarith
  -- the level `m`
  have hgeo : Tendsto (fun m : ℕ => 25 * c * (9 / 10 : ℝ) ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 9 / 10)
      (by norm_num)).const_mul (25 * c)
  obtain ⟨m, hm⟩ := (hgeo.eventually (gt_mem_nhds (half_pos hε))).exists
  -- the modulus of `R`
  obtain ⟨θ, hθ, hθR⟩ := hRu (1 / 2 ^ m) (by positivity)
  set η0 := θ / 3 with hη0
  have hη0p : 0 < η0 := by positivity
  -- large `n`
  have hsq : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h2 : ∀ᶠ n : ℕ in atTop, 2 / √(n : ℝ) < ε / 2 :=
    (tendsto_const_nhds.div_atTop hsq).eventually (gt_mem_nhds (half_pos hε))
  have h3 : ∀ᶠ n : ℕ in atTop, 10 * c + 1 ≤ √(n : ℝ) * η0 :=
    (hsq.atTop_mul_const hη0p).eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop (max 1 (2 ^ m)), h2, h3] with n hn h2n h3n
  have hn0 : 0 < n := lt_of_lt_of_le one_pos (le_max_left _ _ |>.trans hn)
  have hmlev : m ≤ DKS.level n :=
    (Nat.le_log_of_pow_le (by norm_num) ((le_max_right _ _).trans hn)).trans (Nat.le_succ _)
  have hsqn : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn0)
  set a := 25 * c * (9 / 10 : ℝ) ^ m + 2 / √(n : ℝ) with ha
  set A := {ω | (fun i : Fin n => X i ω) ∈ DKS.modBad (cdf μX) n (1 / 2 ^ m) a}
  set B := {ω | 10 * c + 1 < √(n : ℝ) *
    ⨆ t, |empCdf (fun i => cdf μX (Y i ω)) n t - cdf ν t|}
  set C := {ω | ¬ ∀ i, cdf μX (Y i ω) ∈ Icc (R 0) (R 1)}
  have hC : P C = 0 := ae_iff.1 hgood
  have hsub : {ω | ∃ u ∈ Ioo (0 : ℝ) 1, ε < √(n : ℝ) *
      |(empCdf (fun i => X i ω) n (empQuantile (fun i => Y i ω) n u) -
          cdf μX (empQuantile (fun i => Y i ω) n u)) -
        (empCdf (fun i => X i ω) n (quantile μY u) - cdf μX (quantile μY u))|} ⊆ A ∪ B ∪ C := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, not_or] at hnot
    obtain ⟨⟨hA, hB⟩, hC'⟩ := hnot
    have hgω : ∀ i, cdf μX (Y i ω) ∈ Icc (R 0) (R 1) := not_not.mp hC'
    have hBω : √(n : ℝ) * ⨆ t, |empCdf (fun i => cdf μX (Y i ω)) n t - cdf ν t| ≤
        √(n : ℝ) * η0 := (not_lt.mp hB).trans h3n
    have hsupη : ∀ x, |empCdf (fun i => cdf μX (Y i ω)) n x - cdf ν x| ≤ η0 := fun x =>
      (le_ciSup (bddAbove_abs_empCdf_sub _ n ν) x).trans (le_of_mul_le_mul_left hBω hsqn)
    obtain ⟨u, hu, hlt⟩ := hω
    obtain ⟨hlo, hhi⟩ := ppCurve_sandwich μX μY hRc hn0 (fun i _ => hgω i) hsupη hu
    set lo := max (u - η0) 0
    set hi := min (u + η0) 1
    have hlo_u : lo ≤ u := max_le (by linarith) hu.1.le
    have hu_hi : u ≤ hi := le_min (by linarith) hu.2.le
    have hloI : lo ∈ Icc (0 : ℝ) 1 := ⟨le_max_right _ _, hlo_u.trans hu.2.le⟩
    have hhiI : hi ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le.trans hu_hi, min_le_right _ _⟩
    have hdist : dist hi lo < θ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      have : hi ≤ u + η0 := min_le_left _ _
      have : u - η0 ≤ lo := le_max_left _ _
      rw [hη0] at *; linarith
    have hRlohi := hθR hi hhiI lo hloI hdist
    rw [Real.dist_eq] at hRlohi
    have hRu_lo := monotone_ppCurve μX μY hlo_u
    have hRu_hi := monotone_ppCurve μX μY hu_hi
    have hRu : R u = cdf μX (quantile μY u) := ppCurve_of_mem μX μY hu
    have hclose : |cdf μX (quantile μY u) - cdf μX (empQuantile (fun i => Y i ω) n u)| <
        1 / 2 ^ m := by
      rw [← hRu, abs_lt]
      rw [abs_lt] at hRlohi
      constructor <;> linarith
    have hmain := abs_sub_le_of_notMem_modBad hA hclose
    simp only [empCdf_finSeq_restrict (fun i => X i ω)] at hmain
    linarith
  calc P {ω | ∃ u ∈ Ioo (0 : ℝ) 1, ε < √(n : ℝ) *
        |(empCdf (fun i => X i ω) n (empQuantile (fun i => Y i ω) n u) -
            cdf μX (empQuantile (fun i => Y i ω) n u)) -
          (empCdf (fun i => X i ω) n (quantile μY u) - cdf μX (quantile μY u))|}
      ≤ P A + P B + P C :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add (measure_union_le _ _) le_rfl))
    _ ≤ ENNReal.ofReal (22 / c ^ 4) + ENNReal.ofReal (22 / c ^ 4) + 0 := by
        rw [hC]
        gcongr
        · exact DKS.iid_modBad_le hX hn0 hc0 hmlev
        · exact iid_sqrt_sup_gt_le hW hc1 n
    _ ≤ η := by
        rw [add_zero, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        calc ENNReal.ofReal (22 / c ^ 4 + 22 / c ^ 4) ≤ ENNReal.ofReal η.toReal :=
              ENNReal.ofReal_le_ofReal (by linarith)
          _ = η := ENNReal.ofReal_toReal hηtop

end QuantileProcess.PPProcess
