/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.PPProcess.TwoBootRem
import QuantileProcess.PPProcess.TwoMain

/-!
# Section 4: bootstrap consistency with two independent samples

The two-sample bootstrap draws independent index maps `I : Fin m → Fin m` and
`J : Fin n → Fin n`, uniformly (independent multinomial weight vectors of dimensions `m` and `n`).
The bootstrap P–P process is `√n (R_{m,n}^* - R_{m,n})` (`ppBoot2`), and its conditional law given
the data is the uniform law over the pairs `(I, J)`.

`tendstoInMeasure_dBL_ppBoot2`: if `R` is absolutely continuous, `m(n) → ∞` and
`n / (m(n) + n) → ρ < 1`, then `d_BL(𝓛*(√n (R_{m,n}^* - R_{m,n})), 𝓛(c V₁ + V₂)) → 0` in
probability, where `V₁, V₂` are independent with the limit laws of `A_m` and `B_n` and
`c = √(ρ/(1-ρ))`.

`sufficiency2` bundles Theorem 2 for two samples: the limit is the law of `c B₁ ∘ R - r B₂`
for independent Brownian bridges, and the bootstrap is consistent for it.

The proof: `√n (R^* - R_{m,n}) = c_n A_m^*(I) + B_n^*(J) + (rem^* - rem)`, the coupling bound for
`d_BL`, `dBL_unifLaw_smul_add_le` for the linear part, Core's bootstrap of each linear term,
and `tendsto_integral_avg_remBoot2` for the remainder.
-/

namespace QuantileProcess.PPProcess

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
  QuantileProcess.QuantileL1
open scoped ENNReal

variable {μX μY : Measure ℝ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ}

/-- The two-sample bootstrap P–P process `√n (R_{m,n}^* - R_{m,n})` for index maps `(I, J)`. -/
noncomputable def ppBoot2 (μX μY : Measure ℝ) [IsProbabilityMeasure μY] (x y : ℕ → ℝ) (m n : ℕ)
    (w : (Fin m → Fin m) × (Fin n → Fin n)) : L1Unit :=
  ppProc2 μX μY (resample x m w.1) (resample y n w.2) m n - ppProc2 μX μY x y m n

/-- **Bootstrap consistency with two samples**. -/
theorem tendstoInMeasure_dBL_ppBoot2 (h : Core.TwoSample μX μY P X Y)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : ℝ → Ω' → ℝ} (hB : IsBrownianBridge B P')
    (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) {c : ℝ}
    (hc : Tendsto (fun n : ℕ => √(n : ℝ) / √(m n : ℝ)) atTop (𝓝 c))
    {ν₁ ν₂ : Measure L1Unit} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hA : TendstoInDistribution (fun m ω => linX μX μY (fun i => X i ω) m) atTop id
      (fun _ => P) ν₁)
    (hBl : TendstoInDistribution (fun n ω => linY hR (fun i => Y i ω) n) atTop id
      (fun _ => P) ν₂) :
    TendstoInMeasure P (fun n ω => dBL (unifLaw fun w : (Fin (m n) → Fin (m n)) × (Fin n → Fin n) =>
        ppBoot2 μX μY (fun i => X i ω) (fun i => Y i ω) (m n) n w)
      ((ν₁.prod ν₂).map fun p => c • p.1 + p.2)) atTop (fun _ => 0) := by
  set cn : ℕ → ℝ := fun n => √(n : ℝ) / √(m n : ℝ) with hcn
  have hK := eventually_sqrt_le hm hc
  have hc1 : 0 ≤ c + 1 := by
    have : 0 ≤ c := ge_of_tendsto' hc fun n => div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    linarith
  set Wt : ℕ → Type := fun n => (Fin (m n) → Fin (m n)) × (Fin n → Fin n)
  set rem : ℕ → Ω → ℝ := fun n ω => ‖ppProc2 μX μY (fun i => X i ω) (fun i => Y i ω) (m n) n -
    lin2 hR (fun i => X i ω) (fun i => Y i ω) (m n) n‖ with hremdef
  set T1 : ℕ → Ω → ℝ := fun n ω => (Fintype.card (Wt n) : ℝ)⁻¹ *
    ∑ w, min 2 (remBoot2 hR (fun i => X i ω) (fun i => Y i ω) (m n) n w) with hT1def
  set dX : ℕ → Ω → ℝ := fun n ω => dBL (bootLaw (m n) fun I =>
    linXBoot μX μY (fun i => X i ω) (m n) I) ν₁ with hdX
  set dY : ℕ → Ω → ℝ := fun n ω => dBL (bootLaw n fun J =>
    linYBoot hR (fun i => Y i ω) n J) ν₂ with hdY
  set e : ℕ → ℝ := fun n => ∫ z, min 2 (|cn n - c| * ‖z‖) ∂ν₁ with hedef
  set Kc := 2 + max 1 |c| with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  have hcard : ∀ (T : Type) [Fintype T] [Nonempty T], (0 : ℝ) < Fintype.card T := fun T _ _ =>
    Nat.cast_pos.mpr Fintype.card_pos
  -- the deterministic bound
  have hbound : ∀ n, |cn n - c| ≤ 1 → ∀ ω,
      dBL (unifLaw fun w : Wt n => ppBoot2 μX μY (fun i => X i ω) (fun i => Y i ω) (m n) n w)
        ((ν₁.prod ν₂).map fun p => c • p.1 + p.2) ≤
      (T1 n ω + min 2 (rem n ω) + e n + dY n ω) + Kc * dX n ω := by
    intro n hδ ω
    set x : ℕ → ℝ := fun i => X i ω
    set y : ℕ → ℝ := fun i => Y i ω
    set a : (Fin (m n) → Fin (m n)) → L1Unit := fun I => linXBoot μX μY x (m n) I
    set b : (Fin n → Fin n) → L1Unit := fun J => linYBoot hR y n J
    have hlin : ∀ w : Wt n, cn n • a w.1 + b w.2 =
        lin2 hR (resample x (m n) w.1) (resample y n w.2) (m n) n - lin2 hR x y (m n) n := by
      intro w
      simp only [a, b, linXBoot_eq, linYBoot_eq, lin2, smul_sub]
      abel
    have h1 := dBL_triangle
      (unifLaw fun w : Wt n => ppBoot2 μX μY x y (m n) n w)
      (unifLaw fun w : Wt n => cn n • a w.1 + b w.2) ((ν₁.prod ν₂).map fun p => c • p.1 + p.2)
    have h2 := dBL_unifLaw_le (fun w : Wt n => ppBoot2 μX μY x y (m n) n w)
      (fun w : Wt n => cn n • a w.1 + b w.2)
    have h3 : ∀ w : Wt n, min 2 (dist (ppBoot2 μX μY x y (m n) n w) (cn n • a w.1 + b w.2)) ≤
        min 2 (remBoot2 hR x y (m n) n w) + min 2 (rem n ω) := by
      intro w
      have hd : dist (ppBoot2 μX μY x y (m n) n w) (cn n • a w.1 + b w.2) ≤
          remBoot2 hR x y (m n) n w + rem n ω := by
        rw [dist_eq_norm, ppBoot2, hlin w, remBoot2]
        have : ppProc2 μX μY (resample x (m n) w.1) (resample y n w.2) (m n) n -
            ppProc2 μX μY x y (m n) n -
            (lin2 hR (resample x (m n) w.1) (resample y n w.2) (m n) n - lin2 hR x y (m n) n) =
            (ppProc2 μX μY (resample x (m n) w.1) (resample y n w.2) (m n) n -
              lin2 hR (resample x (m n) w.1) (resample y n w.2) (m n) n) -
            (ppProc2 μX μY x y (m n) n - lin2 hR x y (m n) n) := by abel
        rw [this]
        exact norm_sub_le _ _
      exact (min_le_min_left _ hd).trans (min_two_add_le_min_add_min
        (by unfold remBoot2; exact norm_nonneg _) (norm_nonneg _))
    have h4 : (Fintype.card (Wt n) : ℝ)⁻¹ *
        ∑ w, min 2 (dist (ppBoot2 μX μY x y (m n) n w) (cn n • a w.1 + b w.2)) ≤
        T1 n ω + min 2 (rem n ω) := by
      calc (Fintype.card (Wt n) : ℝ)⁻¹ *
            ∑ w, min 2 (dist (ppBoot2 μX μY x y (m n) n w) (cn n • a w.1 + b w.2))
          ≤ (Fintype.card (Wt n) : ℝ)⁻¹ *
              ∑ w, (min 2 (remBoot2 hR x y (m n) n w) + min 2 (rem n ω)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => h3 w)
              (inv_nonneg.mpr (hcard (Wt n)).le)
        _ = T1 n ω + min 2 (rem n ω) := by
            rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← mul_assoc, inv_mul_cancel₀ (hcard (Wt n)).ne', one_mul]
    have h5 := dBL_unifLaw_smul_add_le a b (cn n) c ν₁ ν₂
    have h6 := avg_min_two_le a ν₁ (abs_nonneg (cn n - c))
    have h7 : max 2 |cn n - c| = 2 := max_eq_left (hδ.trans (by norm_num))
    rw [h7] at h6
    have hdX0 : 0 ≤ dX n ω := dBL_nonneg _ _
    have hdXe : dBL (unifLaw a) ν₁ = dX n ω := rfl
    have hdYe : dBL (unifLaw b) ν₂ = dY n ω := rfl
    rw [hdXe, hdYe] at h5
    rw [hdXe] at h6
    simp only [hKc]
    nlinarith [le_max_left 1 |c|]
  -- the terms
  have hδ : ∀ᶠ n in atTop, |cn n - c| ≤ 1 := by
    have := (hc.sub_const c)
    rw [sub_self] at this
    filter_upwards [this.eventually (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)] with n hn
    simpa [Real.dist_eq] using hn
  have hT1 : TendstoInMeasure P T1 atTop (fun _ => 0) :=
    tendstoInMeasure_of_tendsto_integral
      (fun n ω => mul_nonneg (inv_nonneg.mpr (hcard (Wt n)).le)
        (Finset.sum_nonneg fun w _ => le_min zero_le_two (by unfold remBoot2; exact norm_nonneg _)))
      (fun n => by
        refine (integrable_finsetSum _ fun w _ => ?_).const_mul _
        exact Integrable.of_bound (measurable_const.min
          (measurable_remBoot2 h hR (m n) n w)).aestronglyMeasurable 2 (ae_of_all _ fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_two
              (by unfold remBoot2; exact norm_nonneg _))]
            exact min_le_left _ _))
      (tendsto_integral_avg_remBoot2 h hB hR hm hc1 hK)
  have hN : TendstoInMeasure P rem atTop (fun _ => 0) := by
    have hl := tendstoInMeasure_ppProc2_sub_lin2 h.fst h.snd hB hR hm hK
    rw [tendstoInMeasure_iff_norm] at hl ⊢
    intro ε hε
    simpa only [sub_zero, norm_norm, hremdef] using hl ε hε
  have hT2 : TendstoInMeasure P (fun n ω => min 2 (rem n ω)) atTop (fun _ => 0) :=
    TendstoInMeasure.of_abs_le_add (K := 0) le_rfl hN hN (Eventually.of_forall fun n =>
      ae_of_all _ fun ω => by
        rw [zero_mul, add_zero, abs_of_nonneg (le_min zero_le_two (norm_nonneg _))]
        exact min_le_right _ _)
  have he : Tendsto e atTop (𝓝 0) := by
    have hδ0 : Tendsto (fun n => |cn n - c|) atTop (𝓝 0) := by
      have := (hc.sub_const c).abs
      simpa using this
    have hlim := tendsto_integral_of_dominated_convergence (μ := ν₁)
      (F := fun n z => min 2 (|cn n - c| * ‖z‖)) (f := fun _ => (0 : ℝ)) (fun _ => 2)
      (fun n => (measurable_const.min (measurable_const.mul continuous_norm.measurable)
        ).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_two
          (mul_nonneg (abs_nonneg _) (norm_nonneg _)))]
        exact min_le_left _ _)
      (ae_of_all _ fun z => by
        have := (tendsto_const_nhds (x := (2 : ℝ))).min (hδ0.mul_const ‖z‖)
        rw [zero_mul, min_eq_right zero_le_two] at this
        exact this)
    rw [integral_zero] at hlim
    exact hlim
  have hT3 : TendstoInMeasure P (fun n (_ : Ω) => e n) atTop (fun _ => 0) :=
    tendstoInMeasure_of_tendsto_ae (fun n => aestronglyMeasurable_const) (ae_of_all _ fun _ => he)
  have hdXm : ∀ n, Measurable (dX n) := fun n => by
    refine measurable_dBL_unifLaw (fun I => ?_) ν₁
    rw [show (fun ω => linXBoot μX μY (fun i => X i ω) (m n) I) = fun ω =>
      linX μX μY (resample (fun i => X i ω) (m n) I) (m n) - linX μX μY (fun i => X i ω) (m n)
      from funext fun ω => linXBoot_eq _ _ I]
    exact ((measurable_linX_seq (m n)).comp (measurable_pi_iff.mpr
      (measurable_resample h.fst (m n) I))).sub
      ((measurable_linX_seq (m n)).comp (measurable_pi_iff.mpr h.fst.measurable))
  have hdYm : ∀ n, Measurable (dY n) := fun n => by
    refine measurable_dBL_unifLaw (fun J => ?_) ν₂
    rw [show (fun ω => linYBoot hR (fun i => Y i ω) n J) = fun ω =>
      linY hR (resample (fun i => Y i ω) n J) n - linY hR (fun i => Y i ω) n
      from funext fun ω => linYBoot_eq hR _ _ J]
    exact ((measurable_linY_seq hR n).comp (measurable_pi_iff.mpr
      (measurable_resample h.snd n J))).sub
      ((measurable_linY_seq hR n).comp (measurable_pi_iff.mpr h.snd.measurable))
  have hdX : TendstoInMeasure P dX atTop (fun _ => 0) := by
    refine tendstoInMeasure_of_tendsto_ae (fun n => (hdXm n).aestronglyMeasurable) ?_
    filter_upwards [ae_tendsto_dBL_linXBoot h.fst hA] with ω hω
    exact hω.comp hm
  have hdY : TendstoInMeasure P dY atTop (fun _ => 0) :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hdYm n).aestronglyMeasurable)
      (ae_tendsto_dBL_linYBoot hR h.snd hBl)
  have hT1nn : ∀ n ω, 0 ≤ T1 n ω := fun n ω => mul_nonneg (inv_nonneg.mpr (hcard (Wt n)).le)
    (Finset.sum_nonneg fun w _ => le_min zero_le_two (by unfold remBoot2; exact norm_nonneg _))
  have he0 : ∀ n, 0 ≤ e n := fun n =>
    integral_nonneg fun z => le_min zero_le_two (mul_nonneg (abs_nonneg _) (norm_nonneg _))
  have h12 : TendstoInMeasure P (fun n ω => T1 n ω + min 2 (rem n ω)) atTop (fun _ => 0) :=
    TendstoInMeasure.of_abs_le_add zero_le_one hT1 hT2 (Eventually.of_forall fun n =>
      ae_of_all _ fun ω => by
        rw [one_mul, abs_of_nonneg (add_nonneg (hT1nn n ω)
          (le_min zero_le_two (norm_nonneg _)))])
  have h123 : TendstoInMeasure P (fun n ω => T1 n ω + min 2 (rem n ω) + e n) atTop
      (fun _ => 0) :=
    TendstoInMeasure.of_abs_le_add zero_le_one h12 hT3 (Eventually.of_forall fun n =>
      ae_of_all _ fun ω => by
        rw [one_mul, abs_of_nonneg (add_nonneg (add_nonneg (hT1nn n ω)
          (le_min zero_le_two (norm_nonneg _))) (he0 n))])
  have h1234 : TendstoInMeasure P (fun n ω => T1 n ω + min 2 (rem n ω) + e n + dY n ω) atTop
      (fun _ => 0) :=
    TendstoInMeasure.of_abs_le_add zero_le_one h123 hdY (Eventually.of_forall fun n =>
      ae_of_all _ fun ω => by
        rw [one_mul, abs_of_nonneg (add_nonneg (add_nonneg (add_nonneg (hT1nn n ω)
          (le_min zero_le_two (norm_nonneg _))) (he0 n)) (dBL_nonneg _ _))])
  refine TendstoInMeasure.of_abs_le_add hKc0 h1234 hdX ?_
  filter_upwards [hδ] with n hn
  exact ae_of_all _ fun ω => by
    rw [abs_of_nonneg (dBL_nonneg _ _)]
    exact hbound n hn ω

/-- **Theorem 2 for two independent samples**: if `R` is absolutely continuous, `m(n) → ∞` and
`n / (m(n) + n) → ρ < 1`, then with `c = √(ρ/(1-ρ))` and independent Brownian bridges `B₁, B₂`,
* `√n (F_{m(n)} ∘ Q_n - R) → Z = c B₁ ∘ R - r B₂` in distribution in `L¹(0, 1)`;
* the bootstrap with independent multinomial weight vectors of dimensions `m(n)` and `n` is
  consistent: `d_BL(𝓛*(√n (R_{m,n}^* - R_{m,n})), 𝓛(Z)) → 0` in probability. -/
theorem sufficiency2 (h : Core.TwoSample μX μY P X Y)
    (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) {ρ : ℝ} (hρ1 : ρ < 1)
    (hρ : Tendsto (fun n : ℕ => (n : ℝ) / ((m n : ℝ) + n)) atTop (𝓝 ρ))
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁}
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {B₁ : ℝ → Ω₁ → ℝ} {B₂ : ℝ → Ω₂ → ℝ} (h₁ : IsBrownianBridge B₁ P₁)
    (h₂ : IsBrownianBridge B₂ P₂) :
    TendstoInDistribution
      (fun n ω => ppProc2 μX μY (fun i => X i ω) (fun i => Y i ω) (m n) n) atTop
      (limitL1 μX μY (isLimitPair_prod h₁ h₂).continuousOn₁ (isLimitPair_prod h₁ h₂).continuousOn₂
        √(ρ / (1 - ρ))) (fun _ => P) (P₁.prod P₂) ∧
    TendstoInMeasure P (fun n ω => dBL (unifLaw fun w : (Fin (m n) → Fin (m n)) × (Fin n → Fin n) =>
        ppBoot2 μX μY (fun i => X i ω) (fun i => Y i ω) (m n) n w)
      ((P₁.prod P₂).map (limitL1 μX μY (isLimitPair_prod h₁ h₂).continuousOn₁
        (isLimitPair_prod h₁ h₂).continuousOn₂ √(ρ / (1 - ρ))))) atTop (fun _ => 0) := by
  set c := √(ρ / (1 - ρ))
  have hc := tendsto_sqrt_div_sqrt hm hρ1 hρ
  refine ⟨tendstoInDistribution_ppProc2 h hR hm hρ1 hρ h₁ h₂, ?_⟩
  obtain ⟨ν₁, _, hA⟩ := exists_tendstoInDistribution_linX (μY := μY) h.fst
  obtain ⟨ν₂, _, hBl⟩ := exists_tendstoInDistribution_linY hR h.snd
  obtain ⟨μ₀, _, -, hproj⟩ := exists_tendstoInDistribution_lin2 hR h hm hc
  have hP := isLimitPair_prod h₁ h₂
  have e1 := map_prod_eq_of_projections hR c (map_dual_linX_limit hR h.fst hA)
    (map_dual_linY_limit hR h.snd hBl) hproj
  have e2 := map_limitL1_eq hR (μX.prod μY) map_fst_prod_of_isProbabilityMeasure map_snd_prod_of_isProbabilityMeasure prod_real_Iic_prod hP c
    hproj
  rw [e2, ← e1]
  exact tendstoInMeasure_dBL_ppBoot2 h h₁ hR hm hc hA hBl

/-- **Theorem 2 for two samples**, with the Brownian bridge obtained from Brownian motion. -/
theorem sufficiency2_of_brownianExists (h : Core.TwoSample μX μY P X Y)
    (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) {ρ : ℝ} (hρ1 : ρ < 1)
    (hρ : Tendsto (fun n : ℕ => (n : ℝ) / ((m n : ℝ) + n)) atTop (𝓝 ρ)) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (B : ℝ → Ω' → ℝ) (hB : IsBrownianBridge B P'),
      TendstoInDistribution
        (fun n ω => ppProc2 μX μY (fun i => X i ω) (fun i => Y i ω) (m n) n) atTop
        (limitL1 μX μY (isLimitPair_prod hB hB).continuousOn₁ (isLimitPair_prod hB hB).continuousOn₂
          √(ρ / (1 - ρ))) (fun _ => P) (P'.prod P') ∧
      TendstoInMeasure P (fun n ω => dBL
        (unifLaw fun w : (Fin (m n) → Fin (m n)) × (Fin n → Fin n) =>
          ppBoot2 μX μY (fun i => X i ω) (fun i => Y i ω) (m n) n w)
        ((P'.prod P').map (limitL1 μX μY (isLimitPair_prod hB hB).continuousOn₁
          (isLimitPair_prod hB hB).continuousOn₂ √(ρ / (1 - ρ))))) atTop (fun _ => 0) := by
  obtain ⟨Ω', _, P', _, B, hB⟩ := exists_isBrownianBridge
  refine ⟨Ω', inferInstance, P', inferInstance, B, hB, ?_⟩
  exact sufficiency2 h hR hm hρ1 hρ hB hB

end QuantileProcess.PPProcess
