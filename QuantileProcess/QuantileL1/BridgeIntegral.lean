/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.QuantileL1.Necessity

/-!
# Integrability of `|B| dQ` (Lemma 3.1)

`ae_lintegral_bridge_lt_top_iff` (**Lemma 3.1**): for a Brownian bridge `B` and a cdf `F` with
quantile function `Q`, `∫_0^1 |B(u)| dQ(u) < ∞` almost surely if and only if
`∫_0^1 √(u(1-u)) dQ(u) < ∞`, condition (1).

The paper obtains this from Csörgő, Horváth and Shao (1993), Theorem 2.1. Here both directions
are proved directly.

* Sufficiency: `E|B(u)| ≤ (E B(u)²)^{1/2} = √(u(1-u))` and Tonelli give
  `E ∫ |B| dQ ≤ ∫ √(u(1-u)) dQ`.
* Necessity is the argument of Csörgő, Horváth and Shao's Lemma 2.1, specialized.
  - `B(u) ∼ N(0, u(1-u))`, so `P(|B(u)| ≥ √(u(1-u))) = α := P(|N(0,1)| ≥ 1) > 0` for every
    `u ∈ (0, 1)` (`le_measure_abs_bridge_ge`).
  - On an event `A = {∫ |B| dQ ≤ M}` of probability at least `1 - α/2`,
    `(α/2) ∫ √(u(1-u)) dQ ≤ E[1_A ∫ |B| dQ] ≤ M`.
-/

namespace QuantileProcess.QuantileL1

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal NNReal

/-- `E|X| ≤ (E X²)^{1/2}` on a probability space. -/
theorem integral_abs_le_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) :
    ∫ ω, |X ω| ∂P ≤ √(∫ ω, X ω ^ 2 ∂P) := by
  have hA : MemLp (fun ω => |X ω|) 2 P := hX.abs
  have hv := variance_nonneg (fun ω => |X ω|) P
  rw [variance_eq_sub hA] at hv
  have e : ∫ ω, ((fun ω => |X ω|) ^ 2) ω ∂P = ∫ ω, X ω ^ 2 ∂P :=
    integral_congr_ae (ae_of_all _ fun ω => by simp [sq_abs])
  rw [e] at hv
  exact Real.le_sqrt_of_sq_le (by linarith)

variable {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {B : ℝ → Ω' → ℝ} {F : ℝ → ℝ}

/-- `E|B(u)| ≤ √(u(1-u))`. -/
theorem bridgeAbsMean_le (hB : IsBrownianBridge B P') {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    bridgeAbsMean B P' u ≤ ENNReal.ofReal √(u * (1 - u)) := by
  rw [bridgeAbsMean_of_mem hu]
  have h2 := hB.memLp_two hu
  have e : ∫⁻ ω, ‖B u ω‖ₑ ∂P' = ENNReal.ofReal (∫ ω, |B u ω| ∂P') := by
    rw [ofReal_integral_eq_lintegral_ofReal (h2.integrable one_le_two).abs
      (ae_of_all _ fun _ => abs_nonneg _)]
    simp_rw [Real.enorm_eq_ofReal_abs]
  rw [e]
  refine ENNReal.ofReal_le_ofReal ((integral_abs_le_sqrt h2).trans_eq ?_)
  rw [hB.integral_sq hu]

/-- `α = P(|N(0, 1)| ≥ 1)`. -/
noncomputable def gaussTail : ℝ≥0∞ := gaussianReal 0 1 {y | 1 ≤ |y|}

theorem gaussTail_pos : 0 < gaussTail := by
  refine pos_iff_ne_zero.mpr fun h0 => ?_
  have h := gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0) h0
  have : volume (Ici (1 : ℝ)) = 0 :=
    measure_mono_null (fun y (hy : 1 ≤ y) => by
      show 1 ≤ |y|; exact hy.trans (le_abs_self y)) h
  simp at this

/-- `P(|B(u)| ≥ √(u(1-u))) = P(|N(0,1)| ≥ 1)` for `u ∈ (0, 1)`. -/
theorem measure_abs_bridge_ge (hB : IsBrownianBridge B P') {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    P' {ω | √(u * (1 - u)) ≤ |B u ω|} = gaussTail := by
  have hu' := Ioo_subset_Icc_self hu
  have hG : HasGaussianLaw (B u) P' := hB.gaussian.hasGaussianLaw_eval (t := ⟨u, hu'⟩)
  have hmean : ∫ ω, B u ω ∂P' = 0 := hB.integral_eq_zero u hu'
  have hvar : Var[B u; P'] = u * (1 - u) := by
    rw [variance_of_integral_eq_zero hG.aemeasurable hmean, hB.integral_sq hu']
  have hv0 : 0 < u * (1 - u) := mul_pos hu.1 (by linarith [hu.2])
  set s := √(u * (1 - u)) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hv0
  have hmap : P'.map (B u) = (gaussianReal 0 1).map (s * ·) := by
    rw [hG.map_eq_gaussianReal, hmean, hvar, gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp [hs, Real.sq_sqrt hv0.le, Real.coe_toNNReal _ hv0.le]
  have hset : MeasurableSet {x : ℝ | s ≤ |x|} := measurableSet_le measurable_const continuous_abs.measurable
  calc P' {ω | s ≤ |B u ω|} = P'.map (B u) {x | s ≤ |x|} :=
        (Measure.map_apply_of_aemeasurable hG.aemeasurable hset).symm
    _ = gaussianReal 0 1 ((s * ·) ⁻¹' {x | s ≤ |x|}) := by
        rw [hmap, Measure.map_apply (measurable_const_mul s) hset]
    _ = gaussTail := by
        rw [gaussTail]
        congr 1
        ext y
        simp only [mem_preimage, mem_ofPred_eq, abs_mul, abs_of_pos hs0]
        constructor
        · intro h; nlinarith
        · intro h; nlinarith

/-- `∫ |B| dQ` in `x`-form. -/
theorem lintegral_bridge_lsMeasure (hB : IsBrownianBridge B P') (hF : IsCDF F) (ω : Ω') :
    ∫⁻ u, ‖B u ω‖ₑ ∂(lsMeasure F) = ∫⁻ x in supportSet F, ‖B (F x) ω‖ₑ := by
  have hc0 : Continuous fun u => B (projIcc (0 : ℝ) 1 zero_le_one u) ω :=
    (hB.continuousOn ω).comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun t => Subtype.mem _
  have hc : Continuous fun u => ‖B (projIcc (0 : ℝ) 1 zero_le_one u) ω‖ₑ := continuous_enorm.comp hc0
  rw [lintegral_congr_ae (hF.ae_lsMeasure_mem_Ioo.mono fun u hu => by
      simp [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hu)] :
      (fun u => ‖B u ω‖ₑ) =ᵐ[lsMeasure F] fun u => ‖B (projIcc (0 : ℝ) 1 zero_le_one u) ω‖ₑ),
    hF.lintegral_lsMeasure hc.measurable]
  refine lintegral_congr fun x => ?_
  simp [projIcc_of_mem zero_le_one ⟨hF.nonneg x, hF.le_one x⟩]

/-- **Lemma 3.1**: `∫_0^1 |B| dQ < ∞` almost surely if and only if `∫_0^1 √(u(1-u)) dQ < ∞`. -/
theorem ae_lintegral_bridge_lt_top_iff (hB : IsBrownianBridge B P') (hF : IsCDF F) :
    (∀ᵐ ω ∂P', ∫⁻ u, ‖B u ω‖ₑ ∂(lsMeasure F) < ∞) ↔
      ∫⁻ u, ENNReal.ofReal √(u * (1 - u)) ∂(lsMeasure F) < ∞ := by
  set S := supportSet F with hSdef
  have hSm : MeasurableSet S :=
    (measurableSet_lt measurable_const hF.measurable).inter
      (measurableSet_lt hF.measurable measurable_const)
  set G : Ω' → ℝ≥0∞ := fun ω => ∫⁻ x in S, ‖B (F x) ω‖ₑ with hGdef
  have hJ : Measurable (Function.uncurry fun ω x => ‖B (F x) ω‖ₑ) :=
    (hB.measurable_comp hF).enorm
  have hGm : Measurable G := (hJ.comp measurable_swap).lintegral_prod_left'
  have hσm : Measurable fun u : ℝ => ENNReal.ofReal √(u * (1 - u)) :=
    (Real.continuous_sqrt.comp (continuous_id.mul (continuous_const.sub continuous_id))).measurable.ennreal_ofReal
  have hσ : ∫⁻ u, ENNReal.ofReal √(u * (1 - u)) ∂(lsMeasure F) =
      ∫⁻ x in S, ENNReal.ofReal √(F x * (1 - F x)) := hF.lintegral_lsMeasure hσm
  simp_rw [lintegral_bridge_lsMeasure hB hF]
  rw [hσ]
  constructor
  · -- necessity
    intro hfin
    have hα := gaussTail_pos
    have hα1 : gaussTail ≤ 1 := prob_le_one
    have hα2 : 0 < gaussTail / 2 := ENNReal.half_pos hα.ne'
    -- an event `A = {G ≤ M}` of probability at least `1 - α/2`
    have hlim : Tendsto (fun M : ℕ => P' {ω | (M : ℝ≥0∞) < G ω}) atTop (𝓝 0) := by
      have e : (⋂ M : ℕ, {ω | (M : ℝ≥0∞) < G ω}) = {ω | G ω = ∞} := by
        ext ω
        simp only [mem_iInter, mem_ofPred_eq]
        constructor
        · intro h
          by_contra hne
          obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt hne
          exact absurd (h M) (not_lt.mpr hM.le)
        · intro h M; rw [h]; exact ENNReal.natCast_lt_top M
      have h0 : P' {ω | G ω = ∞} = 0 := by
        refine measure_mono_null (fun ω hω => ?_) (ae_iff.mp hfin)
        simp only [mem_ofPred_eq] at hω ⊢
        show ¬ (G ω < ∞)
        rw [hω]
        exact lt_irrefl _
      rw [← h0, ← e]
      exact tendsto_measure_iInter_atTop
        (fun M => (measurableSet_lt measurable_const hGm).nullMeasurableSet)
        (fun M N hMN ω (hω : (N : ℝ≥0∞) < G ω) => lt_of_le_of_lt (by exact_mod_cast hMN) hω)
        ⟨0, measure_ne_top _ _⟩
    obtain ⟨M, hM⟩ := (hlim.eventually (gt_mem_nhds hα2)).exists
    set A := {ω | G ω ≤ (M : ℝ≥0∞)} with hAdef
    have hAm : MeasurableSet A := measurableSet_le hGm measurable_const
    have hAc : P' Aᶜ < gaussTail / 2 := by
      have : Aᶜ = {ω | (M : ℝ≥0∞) < G ω} := by ext ω; simp [hAdef]
      rw [this]; exact hM
    -- `P(E_x ∩ A) ≥ α/2`
    have hEA : ∀ x ∈ S, gaussTail / 2 ≤
        P' ({ω | √(F x * (1 - F x)) ≤ |B (F x) ω|} ∩ A) := by
      intro x hx
      have hE := measure_abs_bridge_ge hB (u := F x) hx
      have h1 : P' {ω | √(F x * (1 - F x)) ≤ |B (F x) ω|} ≤
          P' ({ω | √(F x * (1 - F x)) ≤ |B (F x) ω|} ∩ A) + P' Aᶜ :=
        (measure_mono fun ω hω => by
          by_cases h : ω ∈ A
          · exact Or.inl ⟨hω, h⟩
          · exact Or.inr h).trans (measure_union_le _ _)
      rw [hE] at h1
      have h2 : gaussTail ≤ P' ({ω | √(F x * (1 - F x)) ≤ |B (F x) ω|} ∩ A) + gaussTail / 2 :=
        h1.trans (add_le_add le_rfl hAc.le)
      have hne : gaussTail / 2 ≠ ∞ := (ENNReal.div_lt_top (ne_top_of_le_ne_top ENNReal.one_ne_top hα1)
        two_ne_zero).ne
      calc gaussTail / 2 = gaussTail - gaussTail / 2 := (ENNReal.sub_half
          (ne_top_of_le_ne_top ENNReal.one_ne_top hα1)).symm
        _ ≤ _ := tsub_le_iff_right.mpr h2
    -- the key bound
    have hkey : gaussTail / 2 * ∫⁻ x in S, ENNReal.ofReal √(F x * (1 - F x)) ≤ M := by
      rw [← lintegral_const_mul' _ _ (ENNReal.div_lt_top
        (ne_top_of_le_ne_top ENNReal.one_ne_top hα1) two_ne_zero).ne]
      calc ∫⁻ x in S, gaussTail / 2 * ENNReal.ofReal √(F x * (1 - F x))
          ≤ ∫⁻ x in S, ∫⁻ ω in A, {ω | √(F x * (1 - F x)) ≤ |B (F x) ω|}.indicator
              (fun _ => ENNReal.ofReal √(F x * (1 - F x))) ω ∂P' := by
            refine setLIntegral_mono' hSm fun x hx => ?_
            have hEm : MeasurableSet {ω | √(F x * (1 - F x)) ≤ |B (F x) ω|} :=
              measurableSet_le measurable_const (continuous_abs.measurable.comp (hB.measurable _))
            rw [lintegral_indicator_const hEm, Measure.restrict_apply hEm,
              mul_comm (gaussTail / 2)]
            gcongr
            exact hEA x hx
        _ ≤ ∫⁻ x in S, ∫⁻ ω in A, ‖B (F x) ω‖ₑ ∂P' := by
            refine lintegral_mono fun x => lintegral_mono fun ω => ?_
            by_cases hω : √(F x * (1 - F x)) ≤ |B (F x) ω|
            · rw [indicator_of_mem (show ω ∈ {ω | √(F x * (1 - F x)) ≤ |B (F x) ω|} from hω),
                Real.enorm_eq_ofReal_abs]
              exact ENNReal.ofReal_le_ofReal hω
            · rw [indicator_of_notMem
                (show ω ∉ {ω | √(F x * (1 - F x)) ≤ |B (F x) ω|} from hω)]
              exact zero_le
        _ = ∫⁻ ω in A, G ω ∂P' := by
            have hJ' : Measurable fun p : ℝ × Ω' => ‖B (F p.1) p.2‖ₑ := hJ.comp measurable_swap
            exact lintegral_lintegral_swap (f := fun x ω => ‖B (F x) ω‖ₑ) hJ'.aemeasurable
        _ ≤ ∫⁻ _ω in A, (M : ℝ≥0∞) ∂P' := setLIntegral_mono measurable_const fun ω hω => hω
        _ ≤ M := by
            rw [setLIntegral_const]
            calc (M : ℝ≥0∞) * P' A ≤ M * 1 := by gcongr; exact prob_le_one
              _ = M := mul_one _
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hα2.ne'] at hkey
    exact absurd hkey (not_le.mpr (ENNReal.natCast_lt_top M))
  · -- sufficiency
    intro hfin
    have hE : ∫⁻ ω, G ω ∂P' ≤ ∫⁻ x in S, ENNReal.ofReal √(F x * (1 - F x)) := by
      calc ∫⁻ ω, G ω ∂P' = ∫⁻ x in S, ∫⁻ ω, ‖B (F x) ω‖ₑ ∂P' :=
            lintegral_lintegral_swap hJ.aemeasurable
        _ ≤ _ := lintegral_mono fun x => by
            have := bridgeAbsMean_le hB (u := F x) ⟨hF.nonneg x, hF.le_one x⟩
            rwa [bridgeAbsMean_of_mem ⟨hF.nonneg x, hF.le_one x⟩] at this
    exact ae_lt_top hGm (hE.trans_lt hfin).ne

end QuantileProcess.QuantileL1
