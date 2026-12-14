/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.Core.Delta.Defs
import EmpiricalProcess.Statistics.DeltaMethod

/-!
# Proof of the conditional delta method almost surely

* `condDeltaMethodAS`: a proof of `CondDeltaMethodAS`, the conditional delta method almost surely
  (van der Vaart and Wellner 2023, *Weak Convergence and Empirical Processes*, 2nd ed.,
  Thm 3.10.13, p. 524) tangentially to the whole space.
* `dBL_unifLaw_clm_le`: `d_BL(𝓛*(L h), ν ∘ L⁻¹) ≤ (‖L‖ + 1) d_BL(𝓛*(h), ν)` for a continuous
  linear map `L`.
* `tendsto_avg_min_two_of_dBL`: an extended continuous mapping theorem for finite mixtures: if
  `𝓛*(h_n) → ν` in `d_BL` and errors `e_n(w)` vanish along every convergent diagonal sequence
  `h_{m_k}(w_k)`, then `E*[2 ∧ e_n] → 0`. It uses bounded Lipschitz functions only (no
  portmanteau theorem, tightness, completeness or separability).

The proof of `condDeltaMethodAS` comes from the separate empirical-process package
`EmpiricalProcess`:
`EmpiricalProcess.UniformHadamardDirDiff.conditionalDeltaMethod_ae_of_continuous` is
Thm 3.10.13 for a map on a domain `D_φ ⊆ 𝔻` satisfying (3.10.12) tangentially to a set `D₀`, with
a general rate `r_n → ∞` and a limit law concentrated on compacts inside `D₀`. The bridging
steps are:

* `φ` on `S` becomes the map `x ↦ φ(ι⁻¹ x)` on `D_φ = range ι` (`ι` injective), and
  `UniformHadamardDiffAt ι φ s₀ φ'` is `EmpiricalProcess.UniformHadamardDirDiff` of that map at
  `ι s₀` tangentially to `D₀ = 𝔻`;
* `r_n = √n`, and `ν` is concentrated on compacts because a Borel probability measure on the
  Polish space `𝔻` is tight (Mathlib's `isTightMeasureSet_singleton`);
* the two packages' `unifLaw` and `dBL` agree.

`dBL_unifLaw_clm_le` is `EmpiricalProcess.dBL_map_le_of_lipschitzWith` for the `‖L‖`-Lipschitz map
`L`, since `𝓛*(L h) = 𝓛*(h) ∘ L⁻¹`.
-/

namespace QuantileProcess.Core

open Set Filter Topology MeasureTheory ProbabilityTheory Metric

section

variable {𝔻 𝔼 : Type*} [NormedAddCommGroup 𝔻] [NormedSpace ℝ 𝔻] [MeasurableSpace 𝔻]
  [BorelSpace 𝔻] [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼] [MeasurableSpace 𝔼] [BorelSpace 𝔼]

/-- `d_BL(𝓛*(L h), ν ∘ L⁻¹) ≤ (‖L‖ + 1) d_BL(𝓛*(h), ν)` for a continuous linear map `L`, from
`EmpiricalProcess.dBL_map_le_of_lipschitzWith`. -/
theorem dBL_unifLaw_clm_le {W : Type*} [Fintype W] [Nonempty W] (L : 𝔻 →L[ℝ] 𝔼) (h : W → 𝔻)
    (ν : Measure 𝔻) [IsProbabilityMeasure ν] :
    dBL (unifLaw fun w => L (h w)) (ν.map L) ≤ (‖L‖ + 1) * dBL (unifLaw h) ν := by
  have hLm : Measurable L := L.continuous.measurable
  have e : unifLaw (fun w => L (h w)) = (unifLaw h).map L := by
    rw [unifLaw, unifLaw, Measure.map_smul, Measure.map_finset_sum hLm.aemeasurable]
    · simp only [Measure.map_dirac' hLm]
    · exact hLm.aemeasurable
  rw [e]
  refine (EmpiricalProcess.dBL_map_le_of_lipschitzWith L.lipschitzWith hLm).trans
    (mul_le_mul_of_nonneg_right ?_ (dBL_nonneg _ _))
  exact max_le (by simp) (by simp)

omit [NormedSpace ℝ 𝔻] in
/-- **Extended continuous mapping for finite mixtures.** If `𝓛*(h_n) → ν` in `d_BL` and the
errors `e_n ≥ 0` satisfy `e_{m_k}(w_k) → 0` whenever `m_k → ∞` and `h_{m_k}(w_k)` converges,
then `E*[2 ∧ e_n] → 0`. -/
theorem tendsto_avg_min_two_of_dBL {W : ℕ → Type*} [∀ n, Fintype (W n)] [∀ n, Nonempty (W n)]
    (h : ∀ n, W n → 𝔻) (e : ∀ n, W n → ℝ) (ν : Measure 𝔻) [IsProbabilityMeasure ν]
    (he0 : ∀ n w, 0 ≤ e n w)
    (hd : Tendsto (fun n => dBL (unifLaw (h n)) ν) atTop (𝓝 0))
    (he : ∀ (m : ℕ → ℕ) (w : ∀ k, W (m k)) (x : 𝔻), (∀ k, 0 < m k) → Tendsto m atTop atTop →
      Tendsto (fun k => h (m k) (w k)) atTop (𝓝 x) →
      Tendsto (fun k => e (m k) (w k)) atTop (𝓝 0)) :
    Tendsto (fun n => (Fintype.card (W n) : ℝ)⁻¹ * ∑ w, min 2 (e n w)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  set ε := η / 5 with hε_def
  have hε : 0 < ε := by positivity
  set D : ℕ → Set 𝔻 := fun m => {x | ∃ w, h m w = x ∧ ε ≤ e m w} with hD_def
  set U : ℕ → Set 𝔻 := fun k => ⋃ m ≥ k, D m with hU_def
  set G : ℕ → Set 𝔻 := fun k => thickening (1 / ((k : ℝ) + 1)) (U k) with hG_def
  have hGanti : Antitone G := by
    intro k k' hkk'
    refine (thickening_mono ?_ _).trans (thickening_subset_of_subset _ ?_)
    · have : (k : ℝ) ≤ k' := Nat.cast_le.mpr hkk'
      gcongr
    · exact biUnion_mono (fun m hm => le_trans hkk' hm) fun _ _ => Subset.rfl
  have hGempty : ⋂ k, G k = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
    rw [mem_iInter] at hx
    have hpt : ∀ k : ℕ, ∃ m, k + 1 ≤ m ∧ ∃ w : W m,
        dist x (h m w) < 1 / ((k : ℝ) + 1) ∧ ε ≤ e m w := by
      intro k
      obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.1 (hx (k + 1))
      simp only [hU_def, hD_def, mem_iUnion, mem_ofPred_eq] at hz
      obtain ⟨m, hm, w, rfl, hw⟩ := hz
      refine ⟨m, hm, w, lt_of_lt_of_le hxz ?_, hw⟩
      push_cast
      gcongr
      linarith
    choose m hm w hw hbad using hpt
    have hm_lim : Tendsto m atTop atTop :=
      tendsto_atTop_mono (fun k => (Nat.le_succ k).trans (hm k)) tendsto_id
    have hx_lim : Tendsto (fun k => h (m k) (w k)) atTop (𝓝 x) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      rw [dist_comm]
      exact (hw k).le
    have hlim := he m w x (fun k => lt_of_lt_of_le (Nat.succ_pos k) (hm k)) hm_lim hx_lim
    obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
    exact absurd (hbad k) (not_le.2 hk)
  have hGmeas : ∀ k, MeasurableSet (G k) := fun k => isOpen_thickening.measurableSet
  have hGlim : Tendsto (fun k => ν (G k)) atTop (𝓝 0) := by
    have := tendsto_measure_iInter_atTop (μ := ν) (fun k => (hGmeas k).nullMeasurableSet)
      hGanti ⟨0, measure_ne_top _ _⟩
    rwa [hGempty, measure_empty] at this
  obtain ⟨k, hk⟩ : ∃ k, ν.real (G k) < ε := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hGlim
    rw [ENNReal.toReal_zero] at this
    exact (this.eventually (gt_mem_nhds hε)).exists
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hd (ε / ((k : ℝ) + 1)) (by positivity)
  have hbound : ∀ n, k ≤ n → (Fintype.card (W n) : ℝ)⁻¹ * ∑ w, min 2 (e n w) ≤
      ε + 2 * ν.real (G k) + 2 * ((k : ℝ) + 1) * dBL (unifLaw (h n)) ν := by
    intro n hn
    have hc : (0 : ℝ) < Fintype.card (W n) := Nat.cast_pos.2 Fintype.card_pos
    have hsum_eps : (Fintype.card (W n) : ℝ)⁻¹ * ∑ _w : W n, ε = ε := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hc.ne', one_mul]
    have hG0 : 0 ≤ ν.real (G k) := measureReal_nonneg
    have hd0 : 0 ≤ dBL (unifLaw (h n)) ν := dBL_nonneg _ _
    have hmemU : ∀ w, ε ≤ e n w → h n w ∈ U k := fun w hw =>
      mem_biUnion (x := n) hn ⟨w, rfl, hw⟩
    by_cases hU : (U k).Nonempty
    swap
    · have hgood : ∀ w, min 2 (e n w) ≤ ε := by
        intro w
        by_contra hw
        push Not at hw
        exact hU ⟨h n w, hmemU w (hw.le.trans (min_le_right _ _))⟩
      calc (Fintype.card (W n) : ℝ)⁻¹ * ∑ w, min 2 (e n w)
          ≤ (Fintype.card (W n) : ℝ)⁻¹ * ∑ _w : W n, ε := by
            gcongr with w
            exact hgood w
        _ = ε := hsum_eps
        _ ≤ _ := by nlinarith
    · set δ : ℝ := 1 / ((k : ℝ) + 1) with hδ_def
      have hδ : 0 < δ := by positivity
      have hkδ : ((k : ℝ) + 1) * δ = 1 := by rw [hδ_def]; field_simp
      have hδ1 : δ ≤ 1 := by
        rw [hδ_def, div_le_one hk1]
        linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
      set g : 𝔻 → ℝ := fun x => max (δ - infDist x (U k)) 0 with hg_def
      have hgl : LipschitzWith 1 g := by
        refine LipschitzWith.max_const (LipschitzWith.of_dist_le_mul fun x y => ?_) 0
        have := (lipschitz_infDist_pt (U k)).dist_le_mul x y
        rw [Real.dist_eq] at this ⊢
        rw [show δ - infDist x (U k) - (δ - infDist y (U k)) =
          -(infDist x (U k) - infDist y (U k)) by ring, abs_neg]
        exact this
      have hgc : Continuous g := hgl.continuous
      have hg0 : ∀ x, 0 ≤ g x := fun x => le_max_right _ _
      have hgδ : ∀ x, g x ≤ δ := fun x =>
        max_le (by linarith [infDist_nonneg (x := x) (s := U k)]) hδ.le
      have hgBL : g ∈ BL1 𝔻 :=
        ⟨fun x => by rw [abs_of_nonneg (hg0 x)]; exact (hgδ x).trans hδ1, hgl⟩
      have hgw : ∀ w, min 2 (e n w) ≤ ε + 2 * ((k : ℝ) + 1) * g (h n w) := by
        intro w
        by_cases hw : ε ≤ e n w
        · have hgval : g (h n w) = δ := by
            simp only [hg_def, infDist_zero_of_mem (hmemU w hw), sub_zero]
            exact max_eq_left hδ.le
          rw [hgval, mul_assoc, hkδ]
          linarith [min_le_left 2 (e n w)]
        · push Not at hw
          have := hg0 (h n w)
          nlinarith [min_le_right 2 (e n w)]
      have hint_mu : ∫ x, g x ∂(unifLaw (h n)) =
          (Fintype.card (W n) : ℝ)⁻¹ * ∑ w, g (h n w) := integral_unifLaw _ hgc
      have hdiff := abs_integral_sub_le_dBL (μ := unifLaw (h n)) (ν := ν) hgBL
      have hint_nu : ∫ x, g x ∂ν ≤ δ * ν.real (G k) := by
        have hle : ∀ x, g x ≤ (G k).indicator (fun _ => δ) x := by
          intro x
          by_cases hx : x ∈ G k
          · rw [indicator_of_mem hx]
            exact hgδ x
          · rw [indicator_of_notMem hx]
            have hge : δ ≤ infDist x (U k) := by
              by_contra hlt
              push Not at hlt
              exact hx ((mem_thickening_iff_infDist_lt hU).2 hlt)
            exact max_le (by linarith) le_rfl
        have hgi : Integrable g ν :=
          Integrable.of_bound hgc.aestronglyMeasurable 1
            (ae_of_all _ fun x => by
              rw [Real.norm_eq_abs, abs_of_nonneg (hg0 x)]
              exact (hgδ x).trans hδ1)
        calc ∫ x, g x ∂ν ≤ ∫ x, (G k).indicator (fun _ => δ) x ∂ν :=
              integral_mono hgi ((integrable_const δ).indicator (hGmeas k)) hle
          _ = ν.real (G k) * δ := by
              rw [integral_indicator_const _ (hGmeas k), smul_eq_mul]
          _ = δ * ν.real (G k) := mul_comm _ _
      have hsum : (Fintype.card (W n) : ℝ)⁻¹ * ∑ w, min 2 (e n w) ≤
          ε + 2 * ((k : ℝ) + 1) * ∫ x, g x ∂(unifLaw (h n)) := by
        rw [hint_mu]
        calc (Fintype.card (W n) : ℝ)⁻¹ * ∑ w, min 2 (e n w)
            ≤ (Fintype.card (W n) : ℝ)⁻¹ * ∑ w, (ε + 2 * ((k : ℝ) + 1) * g (h n w)) := by
              gcongr with w
              exact hgw w
          _ = ε + 2 * ((k : ℝ) + 1) * ((Fintype.card (W n) : ℝ)⁻¹ * ∑ w, g (h n w)) := by
              rw [Finset.sum_add_distrib, mul_add, hsum_eps, ← Finset.mul_sum]
              ring
      have hmu_le : ∫ x, g x ∂(unifLaw (h n)) ≤ δ * ν.real (G k) + dBL (unifLaw (h n)) ν := by
        have := (le_abs_self _).trans hdiff
        linarith
      have hfin : 2 * ((k : ℝ) + 1) * (δ * ν.real (G k)) = 2 * ν.real (G k) := by
        rw [← mul_assoc, mul_assoc 2, hkδ, mul_one]
      calc (Fintype.card (W n) : ℝ)⁻¹ * ∑ w, min 2 (e n w)
          ≤ ε + 2 * ((k : ℝ) + 1) * ∫ x, g x ∂(unifLaw (h n)) := hsum
        _ ≤ ε + 2 * ((k : ℝ) + 1) * (δ * ν.real (G k) + dBL (unifLaw (h n)) ν) := by
            gcongr
        _ = ε + 2 * ν.real (G k) + 2 * ((k : ℝ) + 1) * dBL (unifLaw (h n)) ν := by
            rw [mul_add, hfin]
            ring
  refine ⟨max N k, fun n hn => ?_⟩
  have hnN : N ≤ n := le_of_max_le_left hn
  have hnk : k ≤ n := le_of_max_le_right hn
  have ha0 : 0 ≤ (Fintype.card (W n) : ℝ)⁻¹ * ∑ w, min 2 (e n w) :=
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun w _ => le_min (by norm_num) (he0 n w))
  have hdn := hN n hnN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (dBL_nonneg _ _), lt_div_iff₀ hk1] at hdn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ha0]
  have := hbound n hnk
  nlinarith

end

/-- **Conditional delta method almost surely** (van der Vaart and Wellner 2023, Thm 3.10.13,
p. 524), from `EmpiricalProcess.UniformHadamardDirDiff.conditionalDeltaMethod_ae_of_continuous`
with `r_n = √n`, `D_φ = range ι` and `D₀ = 𝔻`. -/
theorem condDeltaMethodAS : CondDeltaMethodAS := by
  intro S 𝔻 𝔼 _ _ _ _ _ _ _ _ _ _ _ ι φ s₀ φ' hι hφ Ω _ P _ W _ _ T Tb _ _ _ _ ν _ _ hT hTb
  classical
  have : Nonempty S := ⟨s₀⟩
  set φt : 𝔻 → 𝔼 := fun x => φ (Function.invFun ι x) with hφt_def
  have hφt : ∀ s, φt (ι s) = φ s := fun s => congrArg φ (Function.leftInverse_invFun hι s)
  have hU : EmpiricalProcess.UniformHadamardDirDiff φt (range ι) (ι s₀) univ φ' := by
    intro t Q h h₀ _ ht0 ht hQ hh hQd hd
    choose b hb using hQd
    choose s hs using hd
    have hb' : Tendsto (fun n => ι (b n)) atTop (𝓝 (ι s₀)) := by
      simpa only [hb] using hQ
    refine (hφ t h h₀ b s ht0 ht hb' hh fun n => by rw [hs n, hb n]).congr fun n => ?_
    rw [← hs n, ← hb n, hφt, hφt]
  have hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ univ ∧ ν Kᶜ ≤ ENNReal.ofReal η := by
    intro η hη
    obtain ⟨K, hK, hKν⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
      (isTightMeasureSet_singleton (μ := ν)) (ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hη)
    exact ⟨K, hK, subset_univ _, hKν ν rfl⟩
  have h := hU.conditionalDeltaMethod_ae_of_continuous φ'.continuous
    (r := fun n : ℕ => √(n : ℝ)) (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    (μ := P) (Pn := fun n ω => ι (T n ω)) (Ph := fun n ω w => ι (Tb n ω w))
    (Eventually.of_forall fun n ω => mem_range_self _)
    (Eventually.of_forall fun n ω w => mem_range_self _) hcpt hT hTb
  simp only [hφt] at h
  exact h

end QuantileProcess.Core
