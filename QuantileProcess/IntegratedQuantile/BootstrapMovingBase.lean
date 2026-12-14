/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.InverseMapDelta
import QuantileProcess.Core.Delta.Defs

/-!
# Differentiability of the inverse map along moving base points

For `F ∈ 𝔻¹` with `Q` continuous on `(0, 1)`, the map `G ↦ J_u G⁻¹` on `𝔻¹_F ⊆ C(EReal, ℝ)`
(`primEmb`, `invMap`) satisfies display (3.10.12) of van der Vaart and Wellner (2023) at `F`,
tangentially to the whole space, with the derivative `invDeriv F` (`uniformHadamardDiffAt_inverse`).

Proof: the directions vanish at `α_F`; `JG_k → JF` and `JR_k → JF` uniformly, so by the duality
and the unique maximizer `Q(u)` of `x ↦ ux - JF(x)`, `G_k⁻¹(u) → Q(u)` and `R_k⁻¹(u) → Q(u)` for
`u ∈ (0, 1)`, uniformly on `[0, 1]` in `EReal` by Pólya's theorem; the envelope bounds
`-(Jg_k)(G_k⁻¹(u)) ≤ ((J_u R_k⁻¹)(u) - (J_u G_k⁻¹)(u))/t_k ≤ -(Jg_k)(R_k⁻¹(u))` then converge
uniformly to `(Jg)(α_F) - (Jg)(Q(u))`. The proof of `hadamard_inverse` is the case `G_k = F`.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory QuantileProcess.Core

variable {F : ℝ → ℝ}

/-! ### Feasibility along moving base points -/

/-- Feasibility with a moving base point: if `G` and `R` both vanish below `α_F` and
`JR = JG + t K` with `t > 0` and `K ⊥ = 0`, then `K(α_F) = 0`. -/
theorem apply_lowerEnd_eq_zero_of_base (hF : IsCDF F) {G R : ℝ → ℝ}
    (hG : ∀ y : ℝ, (y : EReal) < lowerEnd F → G y = 0)
    (hR : ∀ y : ℝ, (y : EReal) < lowerEnd F → R y = 0) {t : ℝ} (ht : 0 < t)
    (K : C(EReal, ℝ)) (hK0 : K ⊥ = 0) (hpert : ∀ x : ℝ, intCdf R x = intCdf G x + t * K x) :
    K (lowerEnd F) = 0 := by
  have hreal : ∀ x : ℝ, (x : EReal) < lowerEnd F → K x = 0 := by
    intro x hx
    have h := hpert x
    rw [intCdf_eq_zero_of_lt_lowerEnd hR hx, intCdf_eq_zero_of_lt_lowerEnd hG hx] at h
    have : t * K x = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left ht.ne'
  by_cases hb : lowerEnd F = ⊥
  · rw [hb]
    exact hK0
  have ha : lowerEnd F = ((lowerEnd F).toReal : EReal) :=
    (EReal.coe_toReal hF.lowerEnd_ne_top hb).symm
  rw [ha]
  have hc : Tendsto (fun x : ℝ => K x) (𝓝[<] (lowerEnd F).toReal)
      (𝓝 (K ((lowerEnd F).toReal : EReal))) :=
    ((K.continuous.comp continuous_coe_real_ereal).tendsto _).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique hc (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with x hx
  refine (hreal x ?_).symm
  rw [ha]
  exact EReal.coe_lt_coe_iff.mpr hx

/-! ### Convergence of the quantiles under uniform convergence of the primitives -/

/-- If `sup_x |JG_n - JF| → 0`, then `G_n⁻¹(u) → Q(u)` for every `u ∈ (0, 1)`. -/
theorem tendsto_quantileFn_of_uniform (hF : IsIntegrableCDF F)
    (hQ : ContinuousOn (quantileFn F) (Ioo 0 1)) {G : ℕ → ℝ → ℝ}
    (hG : ∀ n, IsIntegrableCDF (G n))
    (hGF : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : ℝ, |intCdf (G n) x - intCdf F x| ≤ ε)
    {u : ℝ} (hu : u ∈ Ioo 0 1) :
    Tendsto (fun n => quantileFn (G n) u) atTop (𝓝 (quantileFn F u)) := by
  have hφ : Continuous fun x => u * x - intCdf F x :=
    (continuous_const.mul continuous_id).sub hF.1.continuous_intCdf
  obtain ⟨hlubF, hmaxF⟩ := integratedDuality F hF u (Ioo_subset_Icc_self hu)
  have hqF := (hmaxF hu (quantileFn F u)).mpr
    ⟨fun y hy => (hF.1.apply_lt_of_lt_quantile hu hy).le, hF.1.le_apply_quantile hu⟩
  refine tendsto_of_unique_max hφ (fun x => ?_) (fun x hx => eq_quantileFn_of_max hF hQ hu hx)
    (tendsto_objective_cocompact hF hu) (ψ := fun n x => u * x - intCdf (G n) x) ?_
    (x := fun n => quantileFn (G n) u) (fun n y => ?_)
  · rw [hqF]
    exact hlubF.1 (mem_range_self x)
  · intro ε hε
    filter_upwards [hGF ε hε] with n hn x
    rw [show u * x - intCdf (G n) x - (u * x - intCdf F x) =
      -(intCdf (G n) x - intCdf F x) by ring, abs_neg]
    exact hn x
  · obtain ⟨hlub, hmax⟩ := integratedDuality (G n) (hG n) u (Ioo_subset_Icc_self hu)
    have hq := (hmax hu (quantileFn (G n) u)).mpr
      ⟨fun y hy => ((hG n).1.apply_lt_of_lt_quantile hu hy).le, (hG n).1.le_apply_quantile hu⟩
    show u * y - intCdf (G n) y ≤ u * quantileFn (G n) u - intCdf (G n) (quantileFn (G n) u)
    rw [hq]
    exact hlub.1 (mem_range_self y)

/-- Under the same hypotheses with `G_n ∈ 𝔻¹_F`, `G_n⁻¹ → Q` uniformly on `(0, 1)` in the
coordinate `erealCoord` of `EReal` (Pólya's theorem). -/
theorem eventually_erealCoord_quantileFn
    (hF : IsIntegrableCDF F) (hQ : ContinuousOn (quantileFn F) (Ioo 0 1)) {G : ℕ → ℝ → ℝ}
    (hG : ∀ n, IsAdmissibleCDF F (G n))
    (hGF : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : ℝ, |intCdf (G n) x - intCdf F x| ≤ ε)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ u ∈ Ioo (0 : ℝ) 1,
      |erealCoord (quantileFn (G n) u) - erealCoord (quantileFn F u)| < δ := by
  have hconv : ∀ u ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n => quantileFn (G n) u) atTop (𝓝 (quantileFn F u)) :=
    fun u hu => tendsto_quantileFn_of_uniform hF hQ (fun n => (hG n).1) hGF hu
  set f : ℕ → ℝ → ℝ := fun n u => erealCoord (extQuantileWith (lowerEnd F) (upperEnd F) (G n) u)
    with hf
  set g : ℝ → ℝ := fun u => erealCoord (extQuantile F u) with hg
  have hmono : ∀ n, MonotoneOn (f n) (Icc 0 1) := fun n =>
    monotone_erealCoord.comp_monotoneOn (monotoneOn_extQuantileWith (hG n).1.1
      (fun u hu => (hG n).lowerEnd_le_quantile hu) (fun u hu => (hG n).quantile_le_upperEnd hu)
      hF.1.lowerEnd_le_upperEnd)
  have hgc : ContinuousOn g (Icc 0 1) :=
    continuous_erealCoord.comp_continuousOn (hF.1.continuousOn_extQuantile hQ)
  have hfu : ∀ n, ∀ u ∈ Ioo (0 : ℝ) 1, f n u = erealCoord (quantileFn (G n) u) :=
    fun n u hu => by simp [hf, extQuantileWith, not_le.mpr hu.1, not_le.mpr hu.2]
  have hgu : ∀ u ∈ Ioo (0 : ℝ) 1, g u = erealCoord (quantileFn F u) := fun u hu => by
    simp [hg, extQuantile_of_mem hu]
  have hpt : ∀ u ∈ Icc (0 : ℝ) 1, Tendsto (fun n => f n u) atTop (𝓝 (g u)) := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with h0 | h0
    · subst h0
      have e1 : ∀ n, f n 0 = erealCoord (lowerEnd F) := fun n => by simp [hf, extQuantileWith]
      have e2 : g 0 = erealCoord (lowerEnd F) := by simp [hg]
      simp only [e1, e2]
      exact tendsto_const_nhds
    rcases eq_or_lt_of_le hu.2 with h1 | h1
    · subst h1
      have e1 : ∀ n, f n 1 = erealCoord (upperEnd F) := fun n => by
        simp [hf, extQuantileWith, show ¬ ((1 : ℝ) ≤ 0) by norm_num]
      have e2 : g 1 = erealCoord (upperEnd F) := by simp [hg]
      simp only [e1, e2]
      exact tendsto_const_nhds
    have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨h0, h1⟩
    rw [hgu u hu']
    refine (((continuous_erealCoord.comp continuous_coe_real_ereal).tendsto _).comp
      (hconv u hu')).congr fun n => ?_
    simp [hfu n u hu']
  have hunif := Metric.tendstoUniformlyOn_iff.mp (polyaMonotone f g hmono hgc hpt)
  filter_upwards [hunif δ hδ] with n hn u hu
  have := hn u (Ioo_subset_Icc_self hu)
  rwa [hfu n u hu, hgu u hu, Real.dist_eq, abs_sub_comm] at this

/-! ### The moving-base theorem at the primitive level -/

/-- **Differentiability along moving base points, primitive level**: `F ∈ 𝔻¹` with `Q`
continuous on `(0, 1)`; `t_n > 0`, `t_n → 0`; `H_n → H` in `C(EReal, ℝ)` with `H_n ⊥ = 0`; base
points `G_n ∈ 𝔻¹_F` with `sup_x |JG_n - JF| → 0`; and `R_n ∈ 𝔻¹_F` with `JR_n = JG_n + t_n H_n`.
Then `((J_u R_n⁻¹) - (J_u G_n⁻¹)) / t_n → H(α_F) - H ∘ Q` uniformly on `[0, 1]`. -/
theorem hadamard_inverse_moving
    (hF : IsIntegrableCDF F) (hQ : ContinuousOn (quantileFn F) (Ioo 0 1))
    {t : ℕ → ℝ} (ht : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0))
    {H : C(EReal, ℝ)} {Hs : ℕ → C(EReal, ℝ)} (hHs : Tendsto Hs atTop (𝓝 H))
    (hHs0 : ∀ n, Hs n ⊥ = 0)
    {G R : ℕ → ℝ → ℝ} (hG : ∀ n, IsAdmissibleCDF F (G n)) (hR : ∀ n, IsAdmissibleCDF F (R n))
    (hGF : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : ℝ, |intCdf (G n) x - intCdf F x| ≤ ε)
    (hpert : ∀ n (x : ℝ), intCdf (R n) x = intCdf (G n) x + t n * Hs n x) :
    TendstoUniformlyOn (fun n u => (intQuantileFn (R n) u - intQuantileFn (G n) u) / t n)
      (invDerivFun F H) atTop (Icc 0 1) := by
  -- The directions vanish at `α_F`.
  have hvan : ∀ n, Hs n (lowerEnd F) = 0 := fun n =>
    apply_lowerEnd_eq_zero_of_base hF.1 (hG n).2.1 (hR n).2.1 (ht n) (Hs n) (hHs0 n) (hpert n)
  have hH0 : H (lowerEnd F) = 0 := by
    have hc : Tendsto (fun n => Hs n (lowerEnd F)) atTop (𝓝 (H (lowerEnd F))) :=
      ((continuous_eval_const (lowerEnd F)).tendsto H).comp hHs
    simp only [hvan] at hc
    exact tendsto_nhds_unique hc tendsto_const_nhds
  -- The perturbed primitives also converge uniformly.
  have hRF : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : ℝ, |intCdf (R n) x - intCdf F x| ≤ ε := by
    intro ε hε
    have hprod : Tendsto (fun n => t n * ‖Hs n‖) atTop (𝓝 0) := by
      simpa using ht0.mul hHs.norm
    filter_upwards [hGF (ε / 2) (by positivity),
      hprod.eventually (Iic_mem_nhds (by positivity : 0 < ε / 2))] with n hn hn' x
    have h1 := (Hs n).norm_coe_le_norm x
    rw [Real.norm_eq_abs] at h1
    have h2 : |t n * Hs n x| ≤ ε / 2 := by
      rw [abs_mul, abs_of_pos (ht n)]
      exact (mul_le_mul_of_nonneg_left h1 (ht n).le).trans hn'
    rw [hpert n x, show intCdf (G n) x + t n * Hs n x - intCdf F x =
      (intCdf (G n) x - intCdf F x) + t n * Hs n x by ring]
    have := hn x
    have := abs_add_le (intCdf (G n) x - intCdf F x) (t n * Hs n x)
    linarith
  -- Assemble the envelope bounds.
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hHδ⟩ := exists_delta H (by positivity : 0 < ε / 4)
  have hnorm : ∀ᶠ n in atTop, ‖Hs n - H‖ < ε / 4 :=
    (tendsto_iff_norm_sub_tendsto_zero.mp hHs).eventually (Iio_mem_nhds (by positivity))
  filter_upwards [hnorm, eventually_erealCoord_quantileFn hF hQ hG hGF hδ,
    eventually_erealCoord_quantileFn hF hQ hR hRF hδ] with n hn hfG hfR
  have hin : ∀ u ∈ Ioo (0 : ℝ) 1,
      |(intQuantileFn (R n) u - intQuantileFn (G n) u) / t n - invDerivFun F H u| ≤ ε / 2 := by
    intro u hu
    obtain ⟨hlo, hhi⟩ := envelope (hG n).1 (hR n).1 (ht n) (Hs n) (hpert n) hu
    have hT : invDerivFun F H u = -H (quantileFn F u) := by
      simp [invDerivFun, hH0, extQuantile_of_mem hu]
    have e1 : |Hs n (quantileFn (G n) u) - H (quantileFn (G n) u)| ≤ ‖Hs n - H‖ := by
      simpa [Real.norm_eq_abs] using (Hs n - H).norm_coe_le_norm (quantileFn (G n) u)
    have e2 : |Hs n (quantileFn (R n) u) - H (quantileFn (R n) u)| ≤ ‖Hs n - H‖ := by
      simpa [Real.norm_eq_abs] using (Hs n - H).norm_coe_le_norm (quantileFn (R n) u)
    have e3 : |H (quantileFn (G n) u) - H (quantileFn F u)| < ε / 4 := hHδ _ _ (hfG u hu)
    have e4 : |H (quantileFn (R n) u) - H (quantileFn F u)| < ε / 4 := hHδ _ _ (hfR u hu)
    rw [hT, abs_le]
    have e1' := abs_le.mp e1
    have e2' := abs_le.mp e2
    have e3' := abs_lt.mp e3
    have e4' := abs_lt.mp e4
    constructor <;> linarith [e1'.1, e1'.2, e2'.1, e2'.2, e3'.1, e3'.2, e4'.1, e4'.2]
  have hcont : ContinuousOn
      (fun u => (intQuantileFn (R n) u - intQuantileFn (G n) u) / t n - invDerivFun F H u)
      (Icc 0 1) := by
    have hT : ContinuousOn (invDerivFun F H) (Icc 0 1) :=
      continuous_const.continuousOn.sub
        (H.continuous.comp_continuousOn (hF.1.continuousOn_extQuantile hQ))
    exact (((continuousOn_intQuantileFn (hR n).1).sub
      (continuousOn_intQuantileFn (hG n).1)).div_const _).sub hT
  intro u hu
  have hcl : u ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact hu
  have : (𝓝[Ioo (0 : ℝ) 1] u).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hlim := ((continuous_abs.continuousAt).comp_continuousWithinAt
    ((hcont u hu).mono Ioo_subset_Icc_self)).tendsto
  have : |(intQuantileFn (R n) u - intQuantileFn (G n) u) / t n - invDerivFun F H u| ≤ ε / 2 :=
    le_of_tendsto hlim (eventually_nhdsWithin_of_forall hin)
  rw [Real.dist_eq, abs_sub_comm]
  linarith

/-! ### The delta-method form -/

/-- **Differentiability of the inverse map along moving base points**: display (3.10.12) of van
der Vaart and Wellner (2023) at `F`, tangentially to the whole space, with derivative
`invDeriv F`. -/
theorem uniformHadamardDiffAt_inverse
    (hF : IsIntegrableCDF F) (hQ : ContinuousOn (quantileFn F) (Ioo 0 1)) :
    UniformHadamardDiffAt (primEmb F) (invMap F) ⟨F, hF.isAdmissibleCDF_self⟩ (invDeriv F) := by
  intro t h hlim b s ht ht0 hb hh hs
  have hs' : ∀ n (x : EReal), prim (s n).1 x = prim (b n).1 x + t n * h n x :=
    fun n x => by
      have := congrArg (fun f : C(EReal, ℝ) => f x) (hs n)
      simpa [primEmb] using this
  have hHs0 : ∀ n, h n ⊥ = 0 := fun n => by
    have := hs' n ⊥
    simp only [prim_bot, zero_add] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (ht n).ne'
  have hpert : ∀ n (x : ℝ), intCdf (s n).1 x = intCdf (b n).1 x + t n * h n x := fun n x => by
    rw [intCdf_eq_prim (s n).2.1, intCdf_eq_prim (b n).2.1, hs' n x]
    ring
  have hGF : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : ℝ, |intCdf (b n).1 x - intCdf F x| ≤ ε := by
    intro ε hε
    filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.mp hb).eventually (Iic_mem_nhds hε)]
      with n hn x
    have h1 := (primEmb F (b n) - primEmb F ⟨F, hF.isAdmissibleCDF_self⟩).norm_coe_le_norm x
    rw [Real.norm_eq_abs] at h1
    rw [intCdf_eq_prim (b n).2.1, intCdf_eq_prim hF,
      show prim (b n).1 x + max x 0 - (prim F x + max x 0) =
        (primEmb F (b n) - primEmb F ⟨F, hF.isAdmissibleCDF_self⟩) x by simp [primEmb]]
    exact h1.trans hn
  have hunif := hadamard_inverse_moving hF hQ ht ht0 hh hHs0 (fun n => (b n).2)
    (fun n => (s n).2) hGF hpert
  rw [ContinuousMap.tendsto_iff_tendstoUniformly]
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe] at hunif
  have hfun : (fun n (u : unitInterval) =>
      ((t n)⁻¹ • (invMap F (s n) - invMap F (b n))) u) =
      fun n (u : Icc (0 : ℝ) 1) =>
        (intQuantileFn (s n).1 u - intQuantileFn (b n).1 u) / t n := by
    funext n u
    change (t n)⁻¹ * (intQuantileFnC (s n).1 u - intQuantileFnC (b n).1 u) = _
    rw [intQuantileFnC_apply (s n).2.1, intQuantileFnC_apply (b n).2.1]
    ring
  rw [hfun]
  convert hunif using 1
  funext u
  exact invDeriv_apply hF.1 hQ hlim u

end QuantileProcess.IntegratedQuantile
