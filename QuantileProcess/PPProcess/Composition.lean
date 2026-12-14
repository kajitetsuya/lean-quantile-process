/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Hadamard differentiability of composition into `L¹[0,1]` (Lemma 1)

Let `B : [0,1] → ℝ` be absolutely continuous with density `b`. For `t_n ↓ 0` and perturbations
`α_n → α`, `β_n → β` that converge uniformly on `[0,1]` to continuous limits, with
`I + t_n α_n` mapping `[0,1]` into `[0,1]`,

`∫_0^1 |t_n⁻¹ [(B + t_n β_n) ∘ (I + t_n α_n) - B] - β - b α| → 0`
(`tendsto_lintegral_comp_perturbation`).

This is the sequential form of Lemma 1: the composition `φ(A, B) = B ∘ A` is Hadamard
differentiable at `(I, B)` tangentially to `C[0,1] × C[0,1]`, with derivative `β + b α`.

The key step is `tendsto_lintegral_density_quotient`:
`∫_0^1 |t_n⁻¹ [B(u + t_n α_n(u)) - B(u)] - b(u) α(u)| du → 0`. The paper uses a change of
variables. Here `b` is approximated in `L¹` by a continuous `g`.

* The `g` part is uniformly small, because `g` is uniformly continuous and `α_n → α`
  uniformly.
* The error `b - g` contributes at most `2M ‖b - g‖₁ + M ‖b - g‖₁`, by Tonelli, where `M`
  bounds `|α_n|` and `|α|`.
-/

namespace QuantileProcess.PPProcess

open Set Filter Topology MeasureTheory
open scoped ENNReal Interval

/-- The unit interval as a set of reals. -/
abbrev I01 : Set ℝ := Icc (0 : ℝ) 1

/-- `‖∫_a^b f‖ₑ ≤ ∫_{Ι a b} ‖f‖ₑ`. -/
theorem enorm_intervalIntegral_le (f : ℝ → ℝ) (a b : ℝ) :
    ‖∫ x in a..b, f x‖ₑ ≤ ∫⁻ x in Ι a b, ‖f x‖ₑ := by
  rw [← ofReal_norm, intervalIntegral.norm_integral_eq_norm_integral_uIoc,
    ofReal_norm]
  exact enorm_integral_le_lintegral_enorm _

/-- The `L¹` approximation of the density: a continuous, compactly supported `g` with
`∫_0^1 |b - g| ≤ δ`. -/
theorem exists_continuous_lintegral_sub_le {b : ℝ → ℝ} (hb : IntegrableOn b I01) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ g : ℝ → ℝ, Continuous g ∧ HasCompactSupport g ∧
      ∫⁻ v in I01, ‖b v - g v‖ₑ ≤ ENNReal.ofReal δ := by
  have hf : Integrable (I01.indicator b) := (integrable_indicator_iff measurableSet_Icc).mpr hb
  obtain ⟨g, hgc, hgε, hgcont, -⟩ :=
    hf.exists_hasCompactSupport_lintegral_sub_le (ε := ENNReal.ofReal δ)
      (ENNReal.ofReal_pos.mpr hδ).ne'
  refine ⟨g, hgcont, hgc, le_trans ?_ hgε⟩
  calc ∫⁻ v in I01, ‖b v - g v‖ₑ = ∫⁻ v in I01, ‖I01.indicator b v - g v‖ₑ :=
        setLIntegral_congr_fun measurableSet_Icc fun v hv => by rw [indicator_of_mem hv]
    _ ≤ ∫⁻ v, ‖I01.indicator b v - g v‖ₑ := setLIntegral_le_lintegral _ _

/-- **The key step of Lemma 1**: `∫_0^1 |t_n⁻¹ ∫_u^{u + t_n α_n(u)} b - b(u) α(u)| du → 0`. -/
theorem tendsto_lintegral_density_quotient {b : ℝ → ℝ} (hb : IntegrableOn b I01)
    {t : ℕ → ℝ} (ht : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0))
    {α : ℝ → ℝ} (hα : ContinuousOn α I01) {αn : ℕ → ℝ → ℝ}
    (hαn : TendstoUniformlyOn αn α atTop I01)
    (hA : ∀ n, ∀ u ∈ I01, u + t n * αn n u ∈ I01) :
    Tendsto (fun n => ∫⁻ u in I01,
      ‖(t n)⁻¹ * (∫ v in u..(u + t n * αn n u), b v) - b u * α u‖ₑ) atTop (𝓝 0) := by
  -- a bound `M` for `α` and, eventually, for `α_n`
  obtain ⟨Mα, hMα⟩ := isCompact_Icc.exists_bound_of_continuousOn hα
  have hMα0 : 0 ≤ Mα := (norm_nonneg _).trans (hMα 0 ⟨le_rfl, zero_le_one⟩)
  set M : ℝ := Mα + 1 with hMdef
  have hM0 : 0 < M := by linarith
  have hαM : ∀ u ∈ I01, |α u| ≤ M := fun u hu => by
    have := hMα u hu; rw [Real.norm_eq_abs] at this; linarith
  have hunif := Metric.tendstoUniformlyOn_iff.mp hαn
  have hαnM : ∀ᶠ n in atTop, ∀ u ∈ I01, |αn n u| ≤ M := by
    filter_upwards [hunif 1 one_pos] with n hn u hu
    have h1 := hn u hu
    rw [Real.dist_eq] at h1
    have := hαM u hu
    have h2 : |αn n u| ≤ |α u| + |α u - αn n u| := by
      calc |αn n u| = |α u - (α u - αn n u)| := by ring_nf
        _ ≤ |α u| + |α u - αn n u| := abs_sub _ _
    linarith [hMα u hu, Real.norm_eq_abs (α u)]
  set C : ℝ := 4 * M + 1 with hCdef
  have hC : 0 < C := by linarith
  -- the main estimate
  have hmain : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∫⁻ u in I01,
      ‖(t n)⁻¹ * (∫ v in u..(u + t n * αn n u), b v) - b u * α u‖ₑ ≤ ENNReal.ofReal (C * δ) := by
    intro δ hδ
    obtain ⟨g, hgcont, hgc, hbg⟩ := exists_continuous_lintegral_sub_le hb hδ
    set b' : ℝ → ℝ := hb.aestronglyMeasurable.mk b with hb'def
    have hb'm : Measurable b' := hb.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hbb' : b =ᵐ[volume.restrict I01] b' := hb.aestronglyMeasurable.ae_eq_mk
    have hbg' : ∫⁻ v in I01, ‖b' v - g v‖ₑ ≤ ENNReal.ofReal δ := by
      refine le_of_eq_of_le (lintegral_congr_ae ?_) hbg
      filter_upwards [hbb'] with v hv
      rw [hv]
    obtain ⟨Cg, hCg⟩ := hgcont.bounded_above_of_compact_support hgc
    have hCg0 : 0 ≤ Cg := (norm_nonneg _).trans (hCg 0)
    obtain ⟨δg, hδg, hgu⟩ := Metric.uniformContinuous_iff.mp
      (hgc.uniformContinuous_of_continuous hgcont) δ hδ
    have htM : ∀ᶠ n in atTop, t n * M < δg := by
      have := (ht0.mul_const M).eventually (gt_mem_nhds (by rw [zero_mul]; exact hδg))
      exact this
    have hαα : ∀ᶠ n in atTop, ∀ u ∈ I01, |αn n u - α u| ≤ δ / (Cg + 1) := by
      filter_upwards [hunif (δ / (Cg + 1)) (by positivity)] with n hn u hu
      have := hn u hu
      rw [Real.dist_eq, abs_sub_comm] at this
      exact this.le
    filter_upwards [hαnM, htM, hαα] with n hnM hntM hnαα
    have htn := ht n
    -- the bound on `|v - u|` along the path
    set K : ℝ → ℝ → ℝ≥0∞ := fun u v => if |v - u| ≤ t n * M then ‖b' v - g v‖ₑ else 0 with hKdef
    have hpt : ∀ u ∈ I01, ‖(t n)⁻¹ * (∫ v in u..(u + t n * αn n u), b v) - b u * α u‖ₑ ≤
        ENNReal.ofReal (t n)⁻¹ * (∫⁻ v in I01, K u v) +
          (ENNReal.ofReal M * ‖b u - g u‖ₑ + ENNReal.ofReal (M * δ + δ)) := by
      intro u hu
      set a := u + t n * αn n u with hadef
      have ha : a ∈ I01 := hA n u hu
      have hsub : uIcc u a ⊆ I01 := uIcc_subset_Icc hu ha
      have hbi : IntervalIntegrable b volume u a := (hb.mono_set hsub).intervalIntegrable
      have hgi : IntervalIntegrable g volume u a := hgcont.intervalIntegrable _ _
      have hau : |a - u| ≤ t n * M := by
        rw [hadef, add_sub_cancel_left, abs_mul, abs_of_pos htn]
        exact mul_le_mul_of_nonneg_left (hnM u hu) htn.le
      have hsplit : (t n)⁻¹ * (∫ v in u..a, b v) - b u * α u =
          (t n)⁻¹ * (∫ v in u..a, (b v - g v)) + (t n)⁻¹ * (∫ v in u..a, (g v - g u)) +
            g u * (αn n u - α u) + (g u - b u) * α u := by
        rw [intervalIntegral.integral_sub hbi hgi,
          intervalIntegral.integral_sub hgi intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul]
        have : a - u = t n * αn n u := by rw [hadef]; ring
        rw [this]
        field_simp
        ring
      rw [hsplit]
      have h4add : ∀ x y z w : ℝ, ‖x + y + z + w‖ₑ ≤ ‖x‖ₑ + ‖y‖ₑ + ‖z‖ₑ + ‖w‖ₑ := by
        intro x y z w
        calc ‖x + y + z + w‖ₑ ≤ ‖x + y + z‖ₑ + ‖w‖ₑ := enorm_add_le _ _
          _ ≤ ‖x + y‖ₑ + ‖z‖ₑ + ‖w‖ₑ := by gcongr; exact enorm_add_le _ _
          _ ≤ ‖x‖ₑ + ‖y‖ₑ + ‖z‖ₑ + ‖w‖ₑ := by gcongr; exact enorm_add_le _ _
      refine (h4add _ _ _ _).trans ?_
      -- the four terms
      have h1 : ‖(t n)⁻¹ * (∫ v in u..a, (b v - g v))‖ₑ ≤
          ENNReal.ofReal (t n)⁻¹ * (∫⁻ v in I01, K u v) := by
        rw [enorm_mul, Real.enorm_of_nonneg (inv_nonneg.mpr htn.le)]
        gcongr
        refine (enorm_intervalIntegral_le _ u a).trans ?_
        have hsubI : Ι u a ⊆ I01 := (uIoc_subset_uIcc).trans hsub
        have hcongr : ∫⁻ v in Ι u a, ‖b v - g v‖ₑ = ∫⁻ v in Ι u a, ‖b' v - g v‖ₑ := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubI hbb'] with v hv
          rw [hv]
        rw [hcongr, ← lintegral_indicator measurableSet_uIoc,
          ← lintegral_indicator measurableSet_Icc]
        refine lintegral_mono fun v => ?_
        by_cases hv : v ∈ Ι u a
        · have hvI : v ∈ I01 := hsub (uIoc_subset_uIcc hv)
          have hvu : |v - u| ≤ t n * M := by
            refine le_trans ?_ hau
            rcases le_total u a with h | h
            · rw [uIoc_of_le h] at hv
              rw [abs_of_nonneg (by linarith [hv.1]), abs_of_nonneg (by linarith)]
              linarith [hv.2]
            · rw [uIoc_of_ge h] at hv
              rw [abs_of_nonpos (by linarith [hv.2]), abs_of_nonpos (by linarith)]
              linarith [hv.1]
          rw [indicator_of_mem hv, indicator_of_mem hvI]
          simp [hKdef, hvu]
        · rw [indicator_of_notMem hv]; exact zero_le
      have h2 : ‖(t n)⁻¹ * (∫ v in u..a, (g v - g u))‖ₑ ≤ ENNReal.ofReal (M * δ) := by
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [norm_mul, Real.norm_eq_abs, abs_inv, abs_of_pos htn]
        have hb2 : ‖∫ v in u..a, (g v - g u)‖ ≤ δ * |a - u| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
          have hvu : |v - u| ≤ |a - u| := by
            rcases le_total u a with h | h
            · rw [uIoc_of_le h] at hv
              rw [abs_of_nonneg (by linarith [hv.1]), abs_of_nonneg (by linarith)]
              linarith [hv.2]
            · rw [uIoc_of_ge h] at hv
              rw [abs_of_nonpos (by linarith [hv.2]), abs_of_nonpos (by linarith)]
              linarith [hv.1]
          have := hgu (a := v) (b := u) (by rw [Real.dist_eq]; linarith)
          rw [Real.dist_eq] at this
          rw [Real.norm_eq_abs]; exact this.le
        calc (t n)⁻¹ * ‖∫ v in u..a, (g v - g u)‖ ≤ (t n)⁻¹ * (δ * (t n * M)) := by
              gcongr
              exact hb2.trans (mul_le_mul_of_nonneg_left hau hδ.le)
          _ = M * δ := by field_simp
      have h3 : ‖g u * (αn n u - α u)‖ₑ ≤ ENNReal.ofReal δ := by
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        have hg := hCg u
        rw [Real.norm_eq_abs] at hg
        calc |g u| * |αn n u - α u| ≤ Cg * (δ / (Cg + 1)) :=
              mul_le_mul hg (hnαα u hu) (abs_nonneg _) hCg0
          _ ≤ δ := by
              rw [mul_div_assoc', div_le_iff₀ (by linarith)]
              nlinarith
      have h4 : ‖(g u - b u) * α u‖ₑ ≤ ENNReal.ofReal M * ‖b u - g u‖ₑ := by
        rw [enorm_mul, mul_comm, ← enorm_neg (g u - b u), neg_sub]
        gcongr
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (by rw [Real.norm_eq_abs]; exact hαM u hu)
      calc ‖(t n)⁻¹ * (∫ v in u..a, (b v - g v))‖ₑ + ‖(t n)⁻¹ * (∫ v in u..a, (g v - g u))‖ₑ +
            ‖g u * (αn n u - α u)‖ₑ + ‖(g u - b u) * α u‖ₑ
          ≤ ENNReal.ofReal (t n)⁻¹ * (∫⁻ v in I01, K u v) + ENNReal.ofReal (M * δ) +
            ENNReal.ofReal δ + ENNReal.ofReal M * ‖b u - g u‖ₑ := by gcongr
        _ = _ := by
          rw [ENNReal.ofReal_add (by positivity) hδ.le]
          ring
    -- integrate
    have hKm : Measurable (Function.uncurry K) := by
      refine Measurable.ite (measurableSet_le ?_ measurable_const) ?_ measurable_const
      · exact continuous_abs.measurable.comp (measurable_snd.sub measurable_fst)
      · exact ((hb'm.comp measurable_snd).sub (hgcont.measurable.comp measurable_snd)).enorm
    have hT1m : Measurable fun u => ENNReal.ofReal (t n)⁻¹ * (∫⁻ v in I01, K u v) :=
      (hKm.lintegral_prod_right').const_mul _
    have hinner : ∀ v, ∫⁻ u in I01, K u v ≤ ‖b' v - g v‖ₑ * ENNReal.ofReal (2 * (t n * M)) := by
      intro v
      calc ∫⁻ u in I01, K u v
          ≤ ∫⁻ u, (Icc (v - t n * M) (v + t n * M)).indicator (fun _ => ‖b' v - g v‖ₑ) u := by
            refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun u => ?_)
            simp only [hKdef]
            split_ifs with h
            · have hu : u ∈ Icc (v - t n * M) (v + t n * M) := by
                rw [abs_le] at h; constructor <;> linarith [h.1, h.2]
              rw [indicator_of_mem hu]
            · exact zero_le
        _ = ‖b' v - g v‖ₑ * ENNReal.ofReal (2 * (t n * M)) := by
            rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]
            congr 2; ring
    have hT1 : ∫⁻ u in I01, ENNReal.ofReal (t n)⁻¹ * (∫⁻ v in I01, K u v) ≤
        ENNReal.ofReal (2 * M) * ENNReal.ofReal δ := by
      have hKr : Measurable fun u => ∫⁻ v in I01, K u v := hKm.lintegral_prod_right'
      rw [lintegral_const_mul _ hKr, lintegral_lintegral_swap (f := K) hKm.aemeasurable]
      calc ENNReal.ofReal (t n)⁻¹ * ∫⁻ v in I01, ∫⁻ u in I01, K u v
          ≤ ENNReal.ofReal (t n)⁻¹ * ∫⁻ v in I01, ‖b' v - g v‖ₑ * ENNReal.ofReal (2 * (t n * M)) := by
            gcongr with v; exact hinner v
        _ = ENNReal.ofReal (2 * M) * ∫⁻ v in I01, ‖b' v - g v‖ₑ := by
            rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, mul_comm _ (ENNReal.ofReal _),
              ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            field_simp
        _ ≤ ENNReal.ofReal (2 * M) * ENNReal.ofReal δ := by gcongr
    calc ∫⁻ u in I01, ‖(t n)⁻¹ * (∫ v in u..(u + t n * αn n u), b v) - b u * α u‖ₑ
        ≤ ∫⁻ u in I01, (ENNReal.ofReal (t n)⁻¹ * (∫⁻ v in I01, K u v) +
          (ENNReal.ofReal M * ‖b u - g u‖ₑ + ENNReal.ofReal (M * δ + δ))) :=
          setLIntegral_mono' measurableSet_Icc hpt
      _ = (∫⁻ u in I01, ENNReal.ofReal (t n)⁻¹ * (∫⁻ v in I01, K u v)) +
          (ENNReal.ofReal M * (∫⁻ u in I01, ‖b u - g u‖ₑ) + ENNReal.ofReal (M * δ + δ)) := by
          rw [lintegral_add_left hT1m, lintegral_add_right _ measurable_const,
            lintegral_const_mul' (ENNReal.ofReal M) _ ENNReal.ofReal_ne_top, setLIntegral_const, Real.volume_Icc,
            sub_zero, ENNReal.ofReal_one, mul_one]
      _ ≤ ENNReal.ofReal (2 * M) * ENNReal.ofReal δ +
          (ENNReal.ofReal M * ENNReal.ofReal δ + ENNReal.ofReal (M * δ + δ)) := by
          exact add_le_add hT1 (add_le_add (mul_le_mul' le_rfl hbg) le_rfl)
      _ = ENNReal.ofReal (C * δ) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hM0.le,
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity), hCdef]
          congr 1; ring
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hεtop : ε = ⊤
  · exact Eventually.of_forall fun _ => hεtop ▸ le_top
  have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
  filter_upwards [hmain (ε.toReal / C) (by positivity)] with n hn
  refine hn.trans (le_of_eq ?_)
  rw [mul_div_cancel₀ _ hC.ne', ENNReal.ofReal_toReal hεtop]

/-- **Lemma 1 (sequential form).** Let `B` be absolutely continuous on `[0,1]` with density
`b ∈ L¹[0,1]`, let `α, β` be continuous on `[0,1]`, and let `αn → α`, `βn → β` uniformly on
`[0,1]`. If `t n ↓ 0` and the perturbed maps `A n = I + t n • αn n` send `[0,1]` into itself,
then with `B n = B + t n • βn n`,
`(t n)⁻¹ (B n ∘ A n - B) → β + b α` in `L¹[0,1]`.
This is Hadamard differentiability of `(A, B) ↦ B ∘ A` at `(I, B)` tangentially to
`C[0,1] × C[0,1]`, stated along sequences. No measurability of `αn, βn` is assumed; when the
integrand is measurable (as on the paper's domain, `A` Lebesgue and `B` Borel measurable) the
convergence of `∫⁻` to `0` is `L¹` convergence, otherwise `∫⁻` is the lower integral. -/
theorem tendsto_lintegral_comp_perturbation {B b : ℝ → ℝ} (hb : IntegrableOn b I01)
    (hB : ∀ u ∈ I01, B u = B 0 + ∫ v in (0:ℝ)..u, b v)
    {t : ℕ → ℝ} (ht : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0))
    {α β : ℝ → ℝ} (hα : ContinuousOn α I01) (hβ : ContinuousOn β I01)
    {αn βn : ℕ → ℝ → ℝ} (hαn : TendstoUniformlyOn αn α atTop I01)
    (hβn : TendstoUniformlyOn βn β atTop I01)
    (hA : ∀ n, ∀ u ∈ I01, u + t n * αn n u ∈ I01) :
    Tendsto (fun n => ∫⁻ u in I01,
      ‖(t n)⁻¹ * ((B (u + t n * αn n u) + t n * βn n (u + t n * αn n u)) - B u)
        - (β u + b u * α u)‖ₑ) atTop (𝓝 0) := by
  -- the `β` part is uniformly small
  have hβpart : ∀ η > 0, ∀ᶠ n in atTop, ∀ u ∈ I01,
      ‖βn n (u + t n * αn n u) - β u‖ ≤ 2 * η := by
    intro η hη
    obtain ⟨Cα, hCα⟩ := isCompact_Icc.exists_bound_of_continuousOn hα
    have hβu := isCompact_Icc.uniformContinuousOn_of_continuous hβ
    rw [Metric.uniformContinuousOn_iff] at hβu
    obtain ⟨δ, hδ, hδβ⟩ := hβu η hη
    have h1 := (Metric.tendstoUniformlyOn_iff.1 hαn) 1 one_pos
    have h2 := (Metric.tendstoUniformlyOn_iff.1 hβn) η hη
    have h3 : ∀ᶠ n in atTop, t n * (|Cα| + 1) < δ := by
      have : Tendsto (fun n => t n * (|Cα| + 1)) atTop (𝓝 0) := by
        simpa using ht0.mul_const (|Cα| + 1)
      exact this.eventually (Iio_mem_nhds hδ)
    filter_upwards [h1, h2, h3] with n h1n h2n h3n u hu
    have hAu := hA n u hu
    have hαb : |αn n u| ≤ |Cα| + 1 := by
      have e1 := h1n u hu
      have e2 := hCα u hu
      rw [Real.dist_eq] at e1
      rw [Real.norm_eq_abs] at e2
      have e3 := abs_sub_abs_le_abs_sub (αn n u) (α u)
      rw [abs_sub_comm] at e3
      linarith [le_abs_self Cα]
    have hclose : dist (u + t n * αn n u) u < δ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos (ht n)]
      calc t n * |αn n u| ≤ t n * (|Cα| + 1) := mul_le_mul_of_nonneg_left hαb (ht n).le
        _ < δ := h3n
    have e3 := hδβ _ hAu _ hu hclose
    have e4 := h2n _ hAu
    rw [Real.dist_eq] at e3 e4
    rw [Real.norm_eq_abs]
    calc |βn n (u + t n * αn n u) - β u|
        = |(β (u + t n * αn n u) - β u) - (β (u + t n * αn n u) - βn n (u + t n * αn n u))| := by
          congr 1; ring
      _ ≤ |β (u + t n * αn n u) - β u| + |β (u + t n * αn n u) - βn n (u + t n * αn n u)| :=
          abs_sub _ _
      _ ≤ 2 * η := by linarith
  -- pointwise decomposition
  have hii : ∀ x ∈ I01, IntervalIntegrable b volume 0 x := fun x hx =>
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).2 (hb.mono_set (Icc_subset_Icc le_rfl hx.2))
  have hpt : ∀ n, ∀ u ∈ I01,
      (t n)⁻¹ * ((B (u + t n * αn n u) + t n * βn n (u + t n * αn n u)) - B u)
        - (β u + b u * α u) =
      ((t n)⁻¹ * (∫ v in u..(u + t n * αn n u), b v) - b u * α u)
        + (βn n (u + t n * αn n u) - β u) := by
    intro n u hu
    have hAu := hA n u hu
    have hBdiff : B (u + t n * αn n u) - B u = ∫ v in u..(u + t n * αn n u), b v := by
      rw [hB _ hAu, hB u hu, add_sub_add_left_eq_sub,
        intervalIntegral.integral_interval_sub_left (hii _ hAu) (hii u hu)]
    rw [show B (u + t n * αn n u) + t n * βn n (u + t n * αn n u) - B u =
        (B (u + t n * αn n u) - B u) + t n * βn n (u + t n * αn n u) by ring,
      mul_add, inv_mul_cancel_left₀ (ht n).ne', hBdiff]
    ring
  have hkey := tendsto_lintegral_density_quotient hb ht ht0 hα hαn hA
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hεtop : ε = ⊤
  · exact Eventually.of_forall fun _ => hεtop ▸ le_top
  have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
  have hk := (ENNReal.tendsto_nhds_zero.1 hkey) (ENNReal.ofReal (ε.toReal / 2))
    (ENNReal.ofReal_pos.2 (by positivity))
  filter_upwards [hk, hβpart (ε.toReal / 4) (by positivity)] with n hkn hβn'
  calc ∫⁻ u in I01,
        ‖(t n)⁻¹ * ((B (u + t n * αn n u) + t n * βn n (u + t n * αn n u)) - B u)
          - (β u + b u * α u)‖ₑ
      ≤ ∫⁻ u in I01, (‖(t n)⁻¹ * (∫ v in u..(u + t n * αn n u), b v) - b u * α u‖ₑ
          + ENNReal.ofReal (ε.toReal / 2)) := by
        refine setLIntegral_mono' measurableSet_Icc fun u hu => ?_
        rw [hpt n u hu]
        refine (enorm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (by linarith [hβn' u hu])
    _ = (∫⁻ u in I01, ‖(t n)⁻¹ * (∫ v in u..(u + t n * αn n u), b v) - b u * α u‖ₑ)
          + ENNReal.ofReal (ε.toReal / 2) := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Icc,
          sub_zero, ENNReal.ofReal_one, mul_one]
    _ ≤ ENNReal.ofReal (ε.toReal / 2) + ENNReal.ofReal (ε.toReal / 2) := add_le_add hkn le_rfl
    _ = ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
          ENNReal.ofReal_toReal hεtop]

end QuantileProcess.PPProcess
