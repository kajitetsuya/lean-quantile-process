/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.PPProcess.TwoSample
import QuantileProcess.PPProcess.Remainder

/-!
# The composition remainder with two sample sizes

`tendsto_measure_remainder2`: as `tendsto_measure_remainder`, with the `X` sample of size `m(n)`,
`m(n) → ∞`, and the `Y` sample of size `n`: for every `ε > 0`,

  `P(∃ u ∈ (0, 1), √m |(F_m - F)(Q_n(u)) - (F_m - F)(Q(u))| > ε) → 0`.

The proof is the single-sample one, with the modulus of the `X` empirical process at size `m(n)`
and the uniform consistency of `F ∘ Q_n` at size `n`. Only the marginals enter.
-/

namespace QuantileProcess.PPProcess

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
  QuantileProcess.QuantileL1
open scoped ENNReal

theorem tendsto_measure_remainder2 {μX μY : Measure ℝ} [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ} (hX : IIDSample μX P X) (hY : IIDSample μY P Y)
    (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => P {ω | ∃ u ∈ Ioo (0 : ℝ) 1, ε < √(m n : ℝ) *
      |(empCdf (fun i => X i ω) (m n) (empQuantile (fun i => Y i ω) n u) -
          cdf μX (empQuantile (fun i => Y i ω) n u)) -
        (empCdf (fun i => X i ω) (m n) (quantile μY u) - cdf μX (quantile μY u))|})
      atTop (𝓝 0) := by
  set ν := μY.map (cdf μX)
  have hW := hY.comp_measurable (measurable_cdf_coe μX)
  set R := ppCurve μX μY
  have hRcI : ContinuousOn R (Icc 0 1) := by
    have := hR.continuousOn; rwa [uIcc_of_le zero_le_one] at this
  have hRc : ContinuousOn R (Ioo 0 1) := hRcI.mono Ioo_subset_Icc_self
  have hRu := isCompact_Icc.uniformContinuousOn_of_continuous hRcI
  rw [Metric.uniformContinuousOn_iff] at hRu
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
  have hc4 : Tendsto (fun c : ℝ => 22 / c ^ 4) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  obtain ⟨c, hc1, hcη⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (hc4.eventually (gt_mem_nhds (half_pos hηr)))).exists
  have hc0 : 0 < c := by linarith
  have hgeo : Tendsto (fun M : ℕ => 25 * c * (9 / 10 : ℝ) ^ M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 9 / 10)
      (by norm_num)).const_mul (25 * c)
  obtain ⟨M, hM⟩ := (hgeo.eventually (gt_mem_nhds (half_pos hε))).exists
  obtain ⟨θ, hθ, hθR⟩ := hRu (1 / 2 ^ M) (by positivity)
  set η0 := θ / 3 with hη0
  have hη0p : 0 < η0 := by positivity
  have hsq : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h2 : ∀ᶠ n : ℕ in atTop, 2 / √(m n : ℝ) < ε / 2 :=
    hm.eventually ((tendsto_const_nhds.div_atTop hsq).eventually (gt_mem_nhds (half_pos hε)))
  have h3 : ∀ᶠ n : ℕ in atTop, 10 * c + 1 ≤ √(n : ℝ) * η0 :=
    (hsq.atTop_mul_const hη0p).eventually (eventually_ge_atTop _)
  filter_upwards [hm.eventually (eventually_ge_atTop (max 1 (2 ^ M))), eventually_ge_atTop 1,
    h2, h3] with n hmn hn1 h2n h3n
  have hm0 : 0 < m n := lt_of_lt_of_le one_pos (le_max_left _ _ |>.trans hmn)
  have hn0 : 0 < n := hn1
  have hmlev : M ≤ DKS.level (m n) :=
    (Nat.le_log_of_pow_le (by norm_num) ((le_max_right _ _).trans hmn)).trans (Nat.le_succ _)
  have hsqn : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn0)
  set a := 25 * c * (9 / 10 : ℝ) ^ M + 2 / √(m n : ℝ) with ha
  set A := {ω | (fun i : Fin (m n) => X i ω) ∈ DKS.modBad (cdf μX) (m n) (1 / 2 ^ M) a}
  set B := {ω | 10 * c + 1 < √(n : ℝ) *
    ⨆ t, |empCdf (fun i => cdf μX (Y i ω)) n t - cdf ν t|}
  set C := {ω | ¬ ∀ i, cdf μX (Y i ω) ∈ Icc (R 0) (R 1)}
  have hC : P C = 0 := ae_iff.1 hgood
  have hsub : {ω | ∃ u ∈ Ioo (0 : ℝ) 1, ε < √(m n : ℝ) *
      |(empCdf (fun i => X i ω) (m n) (empQuantile (fun i => Y i ω) n u) -
          cdf μX (empQuantile (fun i => Y i ω) n u)) -
        (empCdf (fun i => X i ω) (m n) (quantile μY u) - cdf μX (quantile μY u))|} ⊆
      A ∪ B ∪ C := by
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
        1 / 2 ^ M := by
      rw [← hRu, abs_lt]
      rw [abs_lt] at hRlohi
      constructor <;> linarith
    have hmain := abs_sub_le_of_notMem_modBad hA hclose
    simp only [empCdf_finSeq_restrict (fun i => X i ω)] at hmain
    linarith
  calc P {ω | ∃ u ∈ Ioo (0 : ℝ) 1, ε < √(m n : ℝ) *
        |(empCdf (fun i => X i ω) (m n) (empQuantile (fun i => Y i ω) n u) -
            cdf μX (empQuantile (fun i => Y i ω) n u)) -
          (empCdf (fun i => X i ω) (m n) (quantile μY u) - cdf μX (quantile μY u))|}
      ≤ P A + P B + P C :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add (measure_union_le _ _) le_rfl))
    _ ≤ ENNReal.ofReal (22 / c ^ 4) + ENNReal.ofReal (22 / c ^ 4) + 0 := by
        rw [hC]
        gcongr
        · exact DKS.iid_modBad_le hX hm0 hc0 hmlev
        · exact iid_sqrt_sup_gt_le hW hc1 n
    _ ≤ η := by
        rw [add_zero, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        calc ENNReal.ofReal (22 / c ^ 4 + 22 / c ^ 4) ≤ ENNReal.ofReal η.toReal :=
              ENNReal.ofReal_le_ofReal (by linarith)
          _ = η := ENNReal.ofReal_toReal hηtop

end QuantileProcess.PPProcess
