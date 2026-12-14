/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.Core.Delta.ConditionalDelta

/-!
# Extended continuous mapping for mixtures of finite uniform laws

`tendsto_integral_avg_min_two`: let `h_n(ω, w)` and errors `e_n(ω, w) ≥ 0` be indexed by a
probability space `(Ω, P)` and finite sets `W_n`. Suppose that the mixtures
`E_P[(#W_n)⁻¹ ∑_w δ_{h_n(ω, w)}]` converge to `ν` against every bounded Lipschitz function, that
`ν` puts no mass on measurable sets disjoint from `D₀`, and that `e_{m_k}(ω_k, w_k) → 0` whenever `m_k → ∞` and
`h_{m_k}(ω_k, w_k) → x ∈ D₀`. Then `E_P[(#W_n)⁻¹ ∑_w 2 ∧ e_n(ω, w)] → 0`.

This is the in-probability counterpart of `tendsto_avg_min_two_of_dBL`, with the hypothesis on
the errors needed only at limits in `D₀` (tangential differentiability). The proof uses the same
bounded Lipschitz functions `x ↦ max(r - dist(x, U), 0)`.
-/

namespace QuantileProcess.Core

open Set Filter Topology MeasureTheory ProbabilityTheory Metric

variable {𝔻 : Type*} [PseudoMetricSpace 𝔻] [MeasurableSpace 𝔻] [OpensMeasurableSpace 𝔻]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℕ → Type*} [∀ n, Fintype (W n)] [∀ n, Nonempty (W n)]
omit [PseudoMetricSpace 𝔻] [MeasurableSpace 𝔻] [OpensMeasurableSpace 𝔻] [∀ n, Nonempty (W n)] in
/-- An average of bounded measurable functions is integrable. -/
theorem integrable_avg {n : ℕ} (g : Ω → W n → ℝ) (hg : ∀ w, Measurable fun ω => g ω w)
    {C : ℝ} (hC : ∀ ω w, |g ω w| ≤ C) :
    Integrable (fun ω => (Fintype.card (W n) : ℝ)⁻¹ * ∑ w, g ω w) P := by
  refine (integrable_finsetSum _ fun w _ => ?_).const_mul _
  exact Integrable.of_bound (hg w).aestronglyMeasurable C
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hC ω w)

/-- **Extended continuous mapping for mixtures.** -/
theorem tendsto_integral_avg_min_two (h : ∀ n, Ω → W n → 𝔻) (e : ∀ n, Ω → W n → ℝ)
    (hhm : ∀ n w, Measurable fun ω => h n ω w) (hem : ∀ n w, Measurable fun ω => e n ω w)
    (he0 : ∀ n ω w, 0 ≤ e n ω w) (ν : Measure 𝔻) [IsProbabilityMeasure ν] (D₀ : Set 𝔻)
    (hD : ∀ M : Set 𝔻, MeasurableSet M → (∀ x ∈ M, x ∉ D₀) → ν M = 0)
    (hconv : ∀ f ∈ BL1 𝔻, Tendsto (fun n => ∫ ω, (Fintype.card (W n) : ℝ)⁻¹ *
      ∑ w, f (h n ω w) ∂P) atTop (𝓝 (∫ x, f x ∂ν)))
    (he : ∀ (m : ℕ → ℕ) (ω : ℕ → Ω) (w : ∀ k, W (m k)) (x : 𝔻), x ∈ D₀ → (∀ k, 0 < m k) →
      Tendsto m atTop atTop → Tendsto (fun k => h (m k) (ω k) (w k)) atTop (𝓝 x) →
      Tendsto (fun k => e (m k) (ω k) (w k)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, (Fintype.card (W n) : ℝ)⁻¹ * ∑ w, min 2 (e n ω w) ∂P) atTop
      (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  set ε := η / 6 with hε_def
  have hε : 0 < ε := by positivity
  set D : ℕ → Set 𝔻 := fun m => {x | ∃ ω w, h m ω w = x ∧ ε ≤ e m ω w} with hD_def
  set U : ℕ → Set 𝔻 := fun k => ⋃ m ≥ k, D m with hU_def
  set G : ℕ → Set 𝔻 := fun k => thickening (1 / ((k : ℝ) + 1)) (U k) with hG_def
  have hGanti : Antitone G := by
    intro k k' hkk'
    refine (thickening_mono ?_ _).trans (thickening_subset_of_subset _ ?_)
    · have : (k : ℝ) ≤ k' := Nat.cast_le.mpr hkk'
      gcongr
    · exact biUnion_mono (fun m hm => le_trans hkk' hm) fun _ _ => Subset.rfl
  have hGD : ∀ x ∈ ⋂ k, G k, x ∉ D₀ := by
    intro x hx hxD
    rw [mem_iInter] at hx
    have hpt : ∀ k : ℕ, ∃ m, k + 1 ≤ m ∧ ∃ ω, ∃ w : W m,
        dist x (h m ω w) < 1 / ((k : ℝ) + 1) ∧ ε ≤ e m ω w := by
      intro k
      obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.1 (hx (k + 1))
      simp only [hU_def, hD_def, mem_iUnion, mem_ofPred_eq] at hz
      obtain ⟨m, hm, ω, w, rfl, hw⟩ := hz
      refine ⟨m, hm, ω, w, lt_of_lt_of_le hxz ?_, hw⟩
      push_cast
      gcongr
      linarith
    choose m hm ω w hw hbad using hpt
    have hm_lim : Tendsto m atTop atTop :=
      tendsto_atTop_mono (fun k => (Nat.le_succ k).trans (hm k)) tendsto_id
    have hx_lim : Tendsto (fun k => h (m k) (ω k) (w k)) atTop (𝓝 x) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      rw [dist_comm]
      exact (hw k).le
    have hlim := he m ω w x hxD (fun k => lt_of_lt_of_le (Nat.succ_pos k) (hm k)) hm_lim hx_lim
    obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
    exact absurd (hbad k) (not_le.2 hk)
  -- `ν(G_k) → 0`
  have hνG : Tendsto (fun k => ν (G k)) atTop (𝓝 0) := by
    have h0 : ν (⋂ k, G k) = 0 :=
      hD _ (MeasurableSet.iInter fun k => isOpen_thickening.measurableSet) hGD
    rw [← h0]
    exact tendsto_measure_iInter_atTop (fun k => isOpen_thickening.measurableSet.nullMeasurableSet)
      hGanti ⟨0, measure_ne_top ν _⟩
  obtain ⟨k, hk⟩ := (hνG.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
  have hνk : ν.real (G k) < ε := by
    rw [measureReal_def]
    exact (ENNReal.toReal_lt_toReal (measure_ne_top ν _) ENNReal.ofReal_ne_top).mpr hk |>.trans_eq
      (ENNReal.toReal_ofReal hε.le)
  set r : ℝ := 1 / ((k : ℝ) + 1) with hr_def
  have hr : 0 < r := by positivity
  have hr1 : r ≤ 1 := by
    rw [hr_def, div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  -- integrability of averages
  have havg : ∀ n (g : Ω → W n → ℝ), (∀ w, Measurable fun ω => g ω w) → ∀ C : ℝ,
      (∀ ω w, |g ω w| ≤ C) → Integrable (fun ω => (Fintype.card (W n) : ℝ)⁻¹ * ∑ w, g ω w) P :=
    fun n g hg C hC => integrable_avg g hg hC
  have hmin : ∀ n w, Measurable fun ω => min 2 (e n ω w) := fun n w =>
    measurable_const.min (hem n w)
  have hmin_bd : ∀ n ω w, |min 2 (e n ω w)| ≤ 2 := fun n ω w => by
    rw [abs_of_nonneg (le_min zero_le_two (he0 n ω w))]; exact min_le_left _ _
  have hcard : ∀ n, (0 : ℝ) < Fintype.card (W n) := fun n => Nat.cast_pos.mpr Fintype.card_pos
  have havg_nonneg : ∀ n, 0 ≤ ∫ ω, (Fintype.card (W n) : ℝ)⁻¹ * ∑ w, min 2 (e n ω w) ∂P :=
    fun n => integral_nonneg fun ω => mul_nonneg (inv_nonneg.mpr (hcard n).le)
      (Finset.sum_nonneg fun w _ => le_min zero_le_two (he0 n ω w))
  by_cases hUk : (U k).Nonempty
  · set f : 𝔻 → ℝ := fun x => max (r - infDist x (U k)) 0 with hf_def
    have hf0 : ∀ x, 0 ≤ f x := fun x => le_max_right _ _
    have hfr : ∀ x, f x ≤ r := fun x =>
      max_le (by linarith [infDist_nonneg (x := x) (s := U k)]) hr.le
    have hfL : LipschitzWith 1 f := by
      have h1 : LipschitzWith 1 fun x => r - infDist x (U k) :=
        LipschitzWith.of_dist_le_mul fun x y => by
          have := (lipschitz_infDist_pt (U k)).dist_le_mul x y
          rw [Real.dist_eq] at this ⊢
          rw [show r - infDist x (U k) - (r - infDist y (U k)) =
            -(infDist x (U k) - infDist y (U k)) by ring, abs_neg]
          exact this
      simpa [hf_def] using h1.max_const 0
    have hfBL : f ∈ BL1 𝔻 := ⟨fun x => by
      rw [abs_of_nonneg (hf0 x)]; exact (hfr x).trans hr1, hfL⟩
    have hfc : Continuous f := hfL.continuous
    have hfG : ∀ x, f x ≤ r * (G k).indicator 1 x := by
      intro x
      by_cases hx : x ∈ G k
      · rw [indicator_of_mem hx, Pi.one_apply, mul_one]; exact hfr x
      · rw [indicator_of_notMem hx, mul_zero]
        refine max_le ?_ le_rfl
        have : r ≤ infDist x (U k) := by
          by_contra hlt
          exact hx ((mem_thickening_iff_infDist_lt hUk).mpr (not_le.mp hlt))
        linarith
    have hfi : Integrable f ν := by
      refine Integrable.of_bound (C := 1) hfc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]
      exact (hfr x).trans hr1
    have hfν : ∫ x, f x ∂ν ≤ r * ν.real (G k) := by
      calc ∫ x, f x ∂ν ≤ ∫ x, r * (G k).indicator 1 x ∂ν :=
            integral_mono hfi
              ((integrable_const (1 : ℝ)).indicator isOpen_thickening.measurableSet |>.const_mul r)
              hfG
        _ = r * ν.real (G k) := by
            rw [integral_const_mul, integral_indicator_one isOpen_thickening.measurableSet]
    -- pointwise bound for `n ≥ k`
    have hpt : ∀ n, k ≤ n → ∀ ω w, min 2 (e n ω w) ≤ ε + 2 / r * f (h n ω w) := by
      intro n hn ω w
      by_cases hew : ε ≤ e n ω w
      · have hU : h n ω w ∈ U k := mem_biUnion hn ⟨ω, w, rfl, hew⟩
        have : f (h n ω w) = r := by
          show max (r - infDist (h n ω w) (U k)) 0 = r
          rw [infDist_zero_of_mem hU, sub_zero, max_eq_left hr.le]
        rw [this, div_mul_cancel₀ _ hr.ne']
        linarith [min_le_left 2 (e n ω w)]
      · have := min_le_right 2 (e n ω w)
        have := mul_nonneg (div_nonneg zero_le_two hr.le) (hf0 (h n ω w))
        linarith [not_le.mp hew]
    have hlim := hconv f hfBL
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (r * ε) (by positivity)
    refine ⟨max N k, fun n hn => ?_⟩
    have hnk : k ≤ n := le_of_max_le_right hn
    have hfn := hN n (le_of_max_le_left hn)
    rw [Real.dist_eq, abs_lt] at hfn
    have hfm : ∀ w, Measurable fun ω => f (h n ω w) := fun w => hfc.measurable.comp (hhm n w)
    have hbound : ∫ ω, (Fintype.card (W n) : ℝ)⁻¹ * ∑ w, min 2 (e n ω w) ∂P ≤
        ε + 2 / r * ∫ ω, (Fintype.card (W n) : ℝ)⁻¹ * ∑ w, f (h n ω w) ∂P := by
      have hi2 := havg n (fun ω w => f (h n ω w)) hfm 1 fun ω w => by
        rw [abs_of_nonneg (hf0 _)]; exact (hfr _).trans hr1
      calc ∫ ω, (Fintype.card (W n) : ℝ)⁻¹ * ∑ w, min 2 (e n ω w) ∂P
          ≤ ∫ ω, (ε + 2 / r * ((Fintype.card (W n) : ℝ)⁻¹ * ∑ w, f (h n ω w))) ∂P := by
            refine integral_mono (havg n _ (hmin n) 2 (hmin_bd n))
              ((integrable_const ε).add (hi2.const_mul _)) fun ω => ?_
            have hsum : ∑ w, min 2 (e n ω w) ≤ ∑ w, (ε + 2 / r * f (h n ω w)) :=
              Finset.sum_le_sum fun w _ => hpt n hnk ω w
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← Finset.mul_sum] at hsum
            have hc := hcard n
            calc (Fintype.card (W n) : ℝ)⁻¹ * ∑ w, min 2 (e n ω w)
                ≤ (Fintype.card (W n) : ℝ)⁻¹ * ((Fintype.card (W n) : ℝ) * ε +
                    2 / r * ∑ w, f (h n ω w)) :=
                  mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hc.le)
              _ = _ := by field_simp
        _ = ε + 2 / r * ∫ ω, (Fintype.card (W n) : ℝ)⁻¹ * ∑ w, f (h n ω w) ∂P := by
            rw [integral_add (integrable_const ε) (hi2.const_mul _), integral_const_mul,
              integral_const, probReal_univ, one_smul]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (havg_nonneg n)]
    have h2r : 0 < 2 / r := by positivity
    have : 2 / r * ∫ ω, (Fintype.card (W n) : ℝ)⁻¹ * ∑ w, f (h n ω w) ∂P ≤
        2 / r * (r * ν.real (G k) + r * ε) :=
      mul_le_mul_of_nonneg_left (by linarith [hfn.2]) h2r.le
    have e2 : 2 / r * (r * ν.real (G k) + r * ε) = 2 * ν.real (G k) + 2 * ε := by
      field_simp
    linarith
  · -- `U k` empty: all errors are below `ε` from `k` on
    refine ⟨k, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (havg_nonneg n)]
    have hpt : ∀ ω w, min 2 (e n ω w) ≤ ε := by
      intro ω w
      by_contra hlt
      exact hUk ⟨h n ω w, mem_biUnion hn ⟨ω, w, rfl, (min_le_right _ _).trans' (not_le.mp hlt).le⟩⟩
    have : ∫ ω, (Fintype.card (W n) : ℝ)⁻¹ * ∑ w, min 2 (e n ω w) ∂P ≤ ε := by
      calc ∫ ω, (Fintype.card (W n) : ℝ)⁻¹ * ∑ w, min 2 (e n ω w) ∂P
          ≤ ∫ _ω, ε ∂P := by
            refine integral_mono (havg n _ (hmin n) 2 (hmin_bd n)) (integrable_const ε)
              fun ω => ?_
            have hc := hcard n
            have hsum : ∑ w, min 2 (e n ω w) ≤ (Fintype.card (W n) : ℝ) * ε := by
              have := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => hpt ω w
              simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using this
            calc (Fintype.card (W n) : ℝ)⁻¹ * ∑ w, min 2 (e n ω w)
                ≤ (Fintype.card (W n) : ℝ)⁻¹ * ((Fintype.card (W n) : ℝ) * ε) :=
                  mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hc.le)
              _ = ε := by field_simp
        _ = ε := by simp
    linarith

end QuantileProcess.Core
