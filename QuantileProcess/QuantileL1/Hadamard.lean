/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.QuantileL1.ZetaConvergence
import QuantileProcess.QuantileL1.PerturbationFormula
import QuantileProcess.QuantileL1.DerivativeBound
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Theorem 2.1: Hadamard differentiability of the quantile map into `L¹(0, 1)`

Let `F` be a cdf whose quantile function `Q = F⁻¹` is locally absolutely continuous on `(0, 1)`,
with density `q`. Let `h ∈ T_F`, that is, `h = g̃ ∘ F` integrable with `g̃` continuous on `[0, 1]`
and `g̃(0) = g̃(1) = 0`. For `t_n ↓ 0` and integrable Borel `h_n` with `‖h_n - h‖₁ → 0` such that
`G_n = F + t_n h_n` is a cdf with `G_n = 0` below `α_F` and `G_n = 1` from `β_F` on, we prove

  `‖t_n⁻¹ (G_n⁻¹ - Q) + (h ∘ Q) q‖_{L¹(0,1)} → 0`

(`tendsto_lintegral_quantile_perturbation`), display (10) of the paper. This is the Hadamard
differentiability of `G ↦ G⁻¹` at `F` tangentially to `T_F` with derivative `h ↦ -(h ∘ Q) q`;
continuity and linearity of the derivative are Lemma 2.1 (`integrableOn_comp_quantileFn_mul_density`).

The paper assumes in addition that `Q` is integrable and that each `G_n` has an integrable quantile
function; neither is used here. The perturbations are Borel integrable functions rather than
integrable càdlàg functions.

Proof: with `ζ_t` as in `ZetaConvergence`, Lemmas 2.2, 2.3 and A.3 give
`∫ |t⁻¹ (G⁻¹ - Q) - ζ_t| ≤ ‖h - h_n‖₁` (`lintegral_xi_add_le`), and `‖ζ_t + g q‖₁ → 0` is
`tendsto_lintegral_zeta`.
-/

namespace QuantileProcess.QuantileL1

open Set Filter Topology MeasureTheory QuantileProcess.Core
open scoped ENNReal

variable {F q h : ℝ → ℝ}

/-- `∫_0^1 f(v) q(v) dv = ∫ f dQ`. -/
theorem IsQuantileDensity.integral_mul_eq_integral_lsMeasure (hF : IsCDF F)
    (hq : IsQuantileDensity (quantileFn F) q) (f : ℝ → ℝ) :
    ∫ v in Ioo 0 1, f v * q v = ∫ v, f v ∂(lsMeasure F) := by
  rw [hq.lsMeasure_eq hF, densityMeasure, integral_withDensity_eq_integral_toReal_smul₀
    (f := fun u => ENNReal.ofReal (q u)) hq.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae
    (((ae_restrict_iff' measurableSet_Ioo).mpr (hq.ae_nonneg hF)).mono fun v hv => ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal hv, mul_comm]

/-- For integrable Borel `k`, `v ↦ 1(u ≤ v + k(Q(v))) - 1(u ≤ v)` is `dQ`-integrable for almost
every `u ∈ (0, 1)` (Lemma 2.3 with `h₂ = 0`). -/
theorem ae_integrable_ite_sub (hF : IsCDF F) (hQ : ContinuousOn (quantileFn F) (Ioo 0 1))
    {k : ℝ → ℝ} (hk : Measurable k) (hki : Integrable k) :
    ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)), Integrable (fun v =>
      (if u ≤ v + k (quantileFn F v) then (1 : ℝ) else 0) - (if u ≤ v then 1 else 0))
      (lsMeasure F) := by
  have hQm := hF.measurable_quantileFn
  have hb := lintegral_perturbation_le hF hQ hk (measurable_const : Measurable fun _ : ℝ => (0 : ℝ))
  simp only [add_zero, sub_zero] at hb
  have hfin : ∫⁻ x, ‖k x‖ₑ < ∞ := hki.2
  have hm1 : Measurable fun p : ℝ × ℝ =>
      (if p.1 ≤ p.2 + k (quantileFn F p.2) then (1 : ℝ) else 0) - (if p.1 ≤ p.2 then 1 else 0) := by
    refine Measurable.sub ?_ ?_ <;> refine Measurable.ite ?_ measurable_const measurable_const
    · exact measurableSet_le measurable_fst (measurable_snd.add (hk.comp (hQm.comp measurable_snd)))
    · exact measurableSet_le measurable_fst measurable_snd
  filter_upwards [ae_lt_top (hm1.enorm.lintegral_prod_right' (ν := lsMeasure F))
    (ne_top_of_le_ne_top hfin.ne hb)] with u hu
  exact ⟨(hm1.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, hu⟩

theorem aemeasurable_zeta {g : ℝ → ℝ} (hg : Continuous g)
    (hq : AEStronglyMeasurable q (volume.restrict (Ioo 0 1))) (t : ℝ) :
    AEMeasurable (zeta g q t) (volume.restrict (Ioo 0 1)) := by
  have : AEStronglyMeasurable (fun u => ∫ v in Ioo 0 1, indDiff g t u v * q v)
      (volume.restrict (Ioo 0 1)) :=
    AEStronglyMeasurable.integral_prod_right' (f := fun p : ℝ × ℝ => indDiff g t p.1 p.2 * q p.2)
      ((measurable_indDiff_uncurry hg t).aestronglyMeasurable.mul
        hq.aemeasurable.comp_snd.aestronglyMeasurable)
  exact (this.const_mul t⁻¹).neg.aemeasurable

/-- The comparison between `ξ = t⁻¹ (G⁻¹ - Q)` and `ζ_t` in the proof of Theorem 2.1: with
`G = F + t k`, `∫_0^1 |ξ + (h ∘ Q) q| ≤ ‖h - k‖₁ + ∫_0^1 |ζ_t + g q|`. -/
theorem lintegral_xi_add_le (hF : IsCDF F) (hQ : LocallyAbsCont (quantileFn F))
    (hq : IsQuantileDensity (quantileFn F) q) {g : ℝ → ℝ} (hg : Continuous g)
    (hgh : ∀ᵐ v ∂(lsMeasure F), h (quantileFn F v) = g v)
    (hgqae : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)), h (quantileFn F u) * q u = g u * q u)
    (hhm : Measurable h) (hhi : Integrable h) {k : ℝ → ℝ} (hkm : Measurable k)
    (hki : Integrable k) {t : ℝ} (ht : 0 < t) (hG : IsCDF fun x => F x + t * k x)
    (hα : ∀ x : ℝ, (x : EReal) < lowerEnd F → F x + t * k x = 0)
    (hβ : ∀ x : ℝ, upperEnd F ≤ (x : EReal) → F x + t * k x = 1) :
    ∫⁻ u in Ioo 0 1, ‖t⁻¹ * (quantileFn (fun x => F x + t * k x) u - quantileFn F u) +
        h (quantileFn F u) * q u‖ₑ ≤
      (∫⁻ x, ‖h x - k x‖ₑ) + ∫⁻ u in Ioo 0 1, ‖zeta g q t u + g u * q u‖ₑ := by
  have hQc := hQ.continuousOn
  have hDk := ae_integrable_ite_sub hF hQc (k := fun x => t * k x) (measurable_const.mul hkm)
    (hki.const_mul t)
  have hDh := ae_integrable_ite_sub hF hQc (k := fun x => t * h x) (measurable_const.mul hhm)
    (hhi.const_mul t)
  have hpt : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ‖t⁻¹ * (quantileFn (fun x => F x + t * k x) u - quantileFn F u) - zeta g q t u‖ₑ ≤
        ENNReal.ofReal t⁻¹ * ∫⁻ v, ‖(if u ≤ v + t * h (quantileFn F v) then (1 : ℝ) else 0) -
          (if u ≤ v + t * k (quantileFn F v) then 1 else 0)‖ₑ ∂(lsMeasure F) := by
    filter_upwards [hDk, hDh, ae_restrict_mem measurableSet_Ioo] with u hk hh hu
    have h22 := quantileFn_sub_eq_integral_lsMeasure hF hQc hG hα hβ hu
    simp only [add_sub_cancel_left] at h22
    have hz : zeta g q t u = -(t⁻¹ * ∫ v, ((if u ≤ v + t * h (quantileFn F v) then (1 : ℝ)
        else 0) - (if u ≤ v then 1 else 0)) ∂(lsMeasure F)) := by
      rw [zeta, hq.integral_mul_eq_integral_lsMeasure hF (indDiff g t u)]
      congr 2
      refine integral_congr_ae (hgh.mono fun v hv => ?_)
      simp only [indDiff, hv]
    have hA : Integrable (fun v => (if u ≤ v then (1 : ℝ) else 0) -
        (if u ≤ v + t * k (quantileFn F v) then 1 else 0)) (lsMeasure F) :=
      hk.neg.congr (ae_of_all _ fun v => by simp only [Pi.neg_apply]; ring)
    have heq : t⁻¹ * (∫ v, ((if u ≤ v then (1 : ℝ) else 0) -
          (if u ≤ v + t * k (quantileFn F v) then 1 else 0)) ∂(lsMeasure F)) -
        -(t⁻¹ * ∫ v, ((if u ≤ v + t * h (quantileFn F v) then (1 : ℝ) else 0) -
          (if u ≤ v then 1 else 0)) ∂(lsMeasure F)) =
        t⁻¹ * ∫ v, ((if u ≤ v + t * h (quantileFn F v) then (1 : ℝ) else 0) -
          (if u ≤ v + t * k (quantileFn F v) then 1 else 0)) ∂(lsMeasure F) := by
      rw [sub_neg_eq_add, ← mul_add, ← integral_add hA hh]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      simp only
      ring
    rw [h22, hz, heq, enorm_mul, Real.enorm_of_nonneg (inv_nonneg.mpr ht.le)]
    exact mul_le_mul_right (enorm_integral_le_lintegral_enorm _) _
  have h23 := lintegral_perturbation_le hF hQc (h₁ := fun x => t * h x) (h₂ := fun x => t * k x)
    (measurable_const.mul hhm) (measurable_const.mul hkm)
  beta_reduce at h23
  have hxz : ∫⁻ u in Ioo 0 1,
      ‖t⁻¹ * (quantileFn (fun x => F x + t * k x) u - quantileFn F u) - zeta g q t u‖ₑ ≤
        ∫⁻ x, ‖h x - k x‖ₑ := by
    calc _ ≤ ∫⁻ u in Ioo 0 1, ENNReal.ofReal t⁻¹ * ∫⁻ v,
          ‖(if u ≤ v + t * h (quantileFn F v) then (1 : ℝ) else 0) -
            (if u ≤ v + t * k (quantileFn F v) then 1 else 0)‖ₑ ∂(lsMeasure F) :=
          lintegral_mono_ae hpt
      _ = ENNReal.ofReal t⁻¹ * ∫⁻ u in Ioo 0 1, ∫⁻ v,
          ‖(if u ≤ v + t * h (quantileFn F v) then (1 : ℝ) else 0) -
            (if u ≤ v + t * k (quantileFn F v) then 1 else 0)‖ₑ ∂(lsMeasure F) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal t⁻¹ * ∫⁻ x, ‖t * h x - t * k x‖ₑ := mul_le_mul_right h23 _
      _ = ∫⁻ x, ‖h x - k x‖ₑ := by
          simp_rw [← mul_sub, enorm_mul, Real.enorm_of_nonneg ht.le]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr ht.le), inv_mul_cancel₀ ht.ne',
            ENNReal.ofReal_one, one_mul]
  have hzm : AEMeasurable (fun u => ‖zeta g q t u + g u * q u‖ₑ) (volume.restrict (Ioo 0 1)) :=
    ((aemeasurable_zeta hg hq.aestronglyMeasurable t).add
      (hg.measurable.aemeasurable.mul hq.aestronglyMeasurable.aemeasurable)).enorm
  calc _ ≤ ∫⁻ u in Ioo 0 1,
        (‖t⁻¹ * (quantileFn (fun x => F x + t * k x) u - quantileFn F u) - zeta g q t u‖ₑ +
          ‖zeta g q t u + g u * q u‖ₑ) := by
        refine lintegral_mono_ae (hgqae.mono fun u hu => ?_)
        rw [hu]
        calc _ = ‖(t⁻¹ * (quantileFn (fun x => F x + t * k x) u - quantileFn F u) -
              zeta g q t u) + (zeta g q t u + g u * q u)‖ₑ := by congr 1; ring
          _ ≤ _ := enorm_add_le _ _
    _ = _ := lintegral_add_right' _ hzm
    _ ≤ (∫⁻ x, ‖h x - k x‖ₑ) + ∫⁻ u in Ioo 0 1, ‖zeta g q t u + g u * q u‖ₑ :=
        add_le_add hxz le_rfl

/-- An element of `T_F` is `g ∘ F` for some `g` continuous on `ℝ` and vanishing off `(0, 1)`:
restrict `g̃` to `(0, 1)` and extend by zero. -/
theorem exists_continuous_of_mem_tangentSet (hF : IsCDF F) (hT : h ∈ tangentSet F) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ v ∉ Ioo (0 : ℝ) 1, g v = 0) ∧ h = g ∘ F := by
  obtain ⟨-, g₀, hg₀c, hg₀0, hg₀1, rfl⟩ := hT
  set g : ℝ → ℝ := fun v => if v ∈ Ioo (0 : ℝ) 1 then g₀ v else 0 with hgdef
  have hg : Continuous g := by
    refine continuous_if ?_ ?_ continuousOn_const
    · intro a ha
      rw [ofPred_mem_eq, frontier_Ioo zero_lt_one] at ha
      rcases ha with rfl | rfl
      · exact hg₀0
      · exact hg₀1
    · rw [ofPred_mem_eq, closure_Ioo zero_ne_one]
      exact hg₀c
  have hg0 : ∀ v ∉ Ioo (0 : ℝ) 1, g v = 0 := fun v hv => by
    show (if v ∈ Ioo (0 : ℝ) 1 then g₀ v else 0) = 0
    simp only [hv, ite_false]
  refine ⟨g, hg, hg0, ?_⟩
  funext x
  simp only [Function.comp_apply, hgdef]
  split_ifs with hx
  · rfl
  rcases (hF.nonneg x).eq_or_lt with h0 | h0
  · rw [← h0, hg₀0]
  rcases (hF.le_one x).eq_or_lt with h1 | h1
  · rw [h1, hg₀1]
  exact absurd ⟨h0, h1⟩ hx

theorem measurable_of_mem_tangentSet (hF : IsCDF F) (hT : h ∈ tangentSet F) : Measurable h := by
  obtain ⟨g, hg, -, rfl⟩ := exists_continuous_of_mem_tangentSet hF hT
  exact hg.measurable.comp hF.measurable

/-- **Theorem 2.1**, display (10): for `h ∈ T_F`, `t_n ↓ 0`, and integrable Borel `h_n` with
`‖h_n - h‖₁ → 0` such that `F + t_n h_n` is a cdf vanishing below `α_F` and equal to one from
`β_F` on, `‖t_n⁻¹ ((F + t_n h_n)⁻¹ - Q) + (h ∘ Q) q‖_{L¹(0,1)} → 0`. -/
theorem tendsto_lintegral_quantile_perturbation (hF : IsCDF F)
    (hQ : LocallyAbsCont (quantileFn F)) (hq : IsQuantileDensity (quantileFn F) q)
    (hT : h ∈ tangentSet F) {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[>] 0))
    {k : ℕ → ℝ → ℝ} (hkm : ∀ n, Measurable (k n)) (hki : ∀ n, Integrable (k n))
    (hk : Tendsto (fun n => ∫⁻ x, ‖k n x - h x‖ₑ) atTop (𝓝 0))
    (hG : ∀ n, IsCDF fun x => F x + t n * k n x)
    (hα : ∀ n, ∀ x : ℝ, (x : EReal) < lowerEnd F → F x + t n * k n x = 0)
    (hβ : ∀ n, ∀ x : ℝ, upperEnd F ≤ (x : EReal) → F x + t n * k n x = 1) :
    Tendsto (fun n => ∫⁻ u in Ioo 0 1, ‖(t n)⁻¹ * (quantileFn (fun x => F x + t n * k n x) u -
      quantileFn F u) + h (quantileFn F u) * q u‖ₑ) atTop (𝓝 0) := by
  obtain ⟨g, hg, hg0, rfl⟩ := exists_continuous_of_mem_tangentSet hF hT
  have hhi : Integrable (g ∘ F) := hT.1
  have hhm : Measurable (g ∘ F) := hg.measurable.comp hF.measurable
  have hQm := hF.measurable_quantileFn
  -- Lemma A.3: `h(Q(v)) = g(v)` for `dQ`-almost every `v`
  have hgh : ∀ᵐ v ∂(lsMeasure F), (g ∘ F) (quantileFn F v) = g v :=
    hF.ae_apply_quantileFn_eq.mono fun v hv => by simp only [Function.comp_apply, hv]
  -- hence `(h ∘ Q) q = g q` almost everywhere on `(0, 1)`
  have hdm : Measurable fun u => ‖(g ∘ F) (quantileFn F u) - g u‖ₑ :=
    ((hhm.comp hQm).sub hg.measurable).enorm
  have hz0 : ∫⁻ u in Ioo 0 1, ENNReal.ofReal (q u) * ‖(g ∘ F) (quantileFn F u) - g u‖ₑ = 0 := by
    rw [← hq.lintegral_lsMeasure_of_aemeasurable hF hdm]
    refine (lintegral_congr_ae (hgh.mono fun v hv => ?_)).trans lintegral_zero
    simp only [hv, sub_self, enorm_zero]
  have hz1 := (lintegral_eq_zero_iff' (hq.aestronglyMeasurable.aemeasurable.ennreal_ofReal.mul
    hdm.aemeasurable)).mp hz0
  have hgqae : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      (g ∘ F) (quantileFn F u) * q u = g u * q u := by
    filter_upwards [hz1, (ae_restrict_iff' measurableSet_Ioo).mpr (hq.ae_nonneg hF)]
      with u h1 h2
    simp only [Pi.mul_apply, Pi.zero_apply] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · have : q u = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp h) h2
      simp [this]
    · rw [sub_eq_zero.mp (enorm_eq_zero.mp h)]
  have hgq : IntegrableOn (fun v => g v * q v) (Ioo 0 1) :=
    (integrableOn_comp_quantileFn_mul_density hF hQ hq hhm hhi).1.congr hgqae
  have hZ := (tendsto_lintegral_zeta hg hg0 hq.locallyIntegrableOn hgq).comp ht
  have hk' : Tendsto (fun n => ∫⁻ x, ‖(g ∘ F) x - k n x‖ₑ) atTop (𝓝 0) :=
    hk.congr fun n => lintegral_congr fun x => enorm_sub_rev _ _
  have hsum := hk'.add hZ
  rw [add_zero] at hsum
  have hpos : ∀ᶠ n in atTop, t n ∈ Ioi 0 := (tendsto_nhdsWithin_iff.mp ht).2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le) (hpos.mono fun n hn => ?_)
  refine (lintegral_xi_add_le hF hQ hq hg hgh hgqae hhm hhi (hkm n) (hki n) hn (hG n) (hα n)
    (hβ n)).trans (le_of_eq ?_)
  rfl

end QuantileProcess.QuantileL1
