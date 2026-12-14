/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.EfficiencyFunctionals
import QuantileProcess.IntegratedQuantile.ShortfallAtom
import QuantileProcess.IntegratedQuantile.BootstrapIntegral

/-!
# Efficiency: the area, comparison of the norms, and the tilt through an atom

Complements to the efficiency theorems.

* The area: for a law with a finite mean,
  `S(P) = ∫_0^1 GL_P = ∫_0^1 (1 - u) Q(u) du` (`effRemark_areaS_eq`), by Fubini's theorem on
  `∫_0^1 ∫_0^u Q` (`effRemark_integral_intervalIntegral`).
* The integral norms: the influence function `ψ_x` of `efficiency_integral_reg`
  has `|K(x)| - E|K(X₁)| ≤ ‖ψ_x‖ ≤ |K(x)| + E|K(X₁)|` both in `L¹(0, 1)` and in `A(0, 1)`
  (`effRemark_psiL1_norm_bounds`), and `0 ≤ K(x) ≤ ∫_0^∞ (1 - F)` for `x ≥ 0`, which is finite under
  a finite mean (`effRemark_intSurvivalFn_bdd`).
* The uniform norm: for `x` in the support, the influence function `ψ(x)` of
  `efficiency_uniform_reg` has `ψ(x)(1) = x - E X₁` and
  `|x| - E|X₁| ≤ ‖ψ(x)‖_∞ ≤ |x| + E|X₁|` (`effRemark_uniform_psi_norm_bounds`).
* The same influence function: for `x` in the support, the image of the
  uniform-norm influence function under `C([0, 1]) ⊆ L¹(0, 1)` is the integral-norm one
  (`effRemark_contToL1_psi`).
* The limits: for a law with a finite mean, if `GL_P` is differentiable along
  bounded tilts both in `C([0, 1])` and in `L¹(0, 1)`, the `L¹` derivative is the image of the
  uniform one, and two laws whose dual marginals are the efficient Gaussian laws are images of
  one another under the inclusion (`effRemark_limit_image`). Hence if `GL_n` is efficient in both
  spaces, the efficient limits correspond (`effRemark_efficient_limit_image`). Under `E X₁² < ∞` and
  a continuous `Q`, both efficiency theorems give the hypotheses.
* The tilt through an atom (complementing `shortfall_atom`): on the submodel
  `dP_t = (1 + t h) dP` through the two-point law with an atom at the level `α`,
  `GL_{P_t}(α) = (-tc)₊` with `c = α(1 - α)` for every `t` with `1 + t h ≥ 0`
  (`effRemark_tilt_GL`, `effRemark_tilt_GL_nhds`), so `t ↦ GL_{P_t}(α)` has right derivative `0` and left
  derivative `-c` at `0`, and is not differentiable there (`effRemark_tilt_GL_oneSided`).
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core QuantileProcess.External

/-! ### The area -/

/-- `∫_0^1 ∫_0^u f = ∫_0^1 (1 - u) f(u) du` for `f ∈ L¹(0, 1)`. -/
theorem effRemark_integral_intervalIntegral {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 1)) :
    ∫ u in Ioo 0 1, (∫ v in (0 : ℝ)..u, f v) = ∫ u in Ioo 0 1, (1 - u) * f u := by
  set g : ℝ × ℝ → ℝ := {p : ℝ × ℝ | p.2 ≤ p.1}.indicator fun p => f p.2 with hg
  have hint : Integrable (Function.uncurry fun u v => g (u, v))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
    (hf.comp_snd _).indicator (measurableSet_le measurable_snd measurable_fst)
  have h1 : ∀ u ∈ Ioo (0 : ℝ) 1, ∫ v in (0 : ℝ)..u, f v = ∫ v in Ioo 0 1, g (u, v) := by
    intro u hu
    have e : ∀ v, g (u, v) = (Iic u).indicator f v := fun v => by
      simp only [hg, indicator_apply, mem_ofPred_eq, mem_Iic]
    simp_rw [e]
    rw [setIntegral_indicator measurableSet_Iic, intervalIntegral.integral_of_le hu.1.le]
    have hs : Ioo (0 : ℝ) 1 ∩ Iic u = Ioc 0 u := by
      ext v
      simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc]
      constructor
      · rintro ⟨⟨h0, -⟩, h2⟩
        exact ⟨h0, h2⟩
      · rintro ⟨h0, h2⟩
        exact ⟨⟨h0, h2.trans_lt hu.2⟩, h2⟩
    rw [hs]
  rw [setIntegral_congr_fun measurableSet_Ioo h1, integral_integral_swap hint]
  refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
  have e : ∀ u, g (u, v) = (Ici v).indicator (fun _ => f v) u := fun u => by
    simp only [hg, indicator_apply, mem_ofPred_eq, mem_Ici]
  simp_rw [e]
  rw [setIntegral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul]
  have hs : Ioo (0 : ℝ) 1 ∩ Ici v = Ico v 1 := by
    ext u
    simp only [mem_inter_iff, mem_Ioo, mem_Ici, mem_Ico]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h2, h1⟩
      exact ⟨⟨hv.1.trans_le h2, h1⟩, h2⟩
  rw [hs, Real.volume_real_Ico_of_le hv.2.le]

/-- **The area**: for a law with a finite mean,
`S(P) = ∫_0^1 GL_P = ∫_0^1 (1 - u) Q(u) du`. -/
theorem effRemark_areaS_eq {P : Measure ℝ} [IsProbabilityMeasure P] (hP1 : Integrable id P) :
    areaS P = ∫ u in Ioo 0 1, (1 - u) * quantileFn (cdf P) u :=
  effRemark_integral_intervalIntegral (isIntegrableCDF_cdf hP1).2

/-! ### Comparison of the norms: the integral norms -/

/-- Integral norms: `‖ψ_x‖ = |K(x)| + O(1)` in `L¹(0, 1)` and in `A(0, 1)`,
with `|K(x)| - E|K(X₁)| ≤ ‖ψ_x‖ ≤ |K(x)| + E|K(X₁)|`. -/
theorem effRemark_psiL1_norm_bounds {P : Measure ℝ} [IsProbabilityMeasure P] (hP1 : Integrable id P)
    (x : ℝ) :
    |intSurvivalFn (cdf P) x| - ∫ y, |intSurvivalFn (cdf P) y| ∂P ≤
        ‖psiL1 P x‖ ∧
      ‖psiL1 P x‖ ≤
        |intSurvivalFn (cdf P) x| + ∫ y, |intSurvivalFn (cdf P) y| ∂P ∧
      |intSurvivalFn (cdf P) x| - ∫ y, |intSurvivalFn (cdf P) y| ∂P ≤
        ‖primL1 (psiL1 P x)‖ ∧
      ‖primL1 (psiL1 P x)‖ ≤
        |intSurvivalFn (cdf P) x| + ∫ y, |intSurvivalFn (cdf P) y| ∂P := by
  have hW : CondW P := condW_of_integrable hP1
  set ψ := psiL1 P x with hψ
  set K := intSurvivalFn (cdf P) with hK
  have hup : ‖ψ‖ ≤ |K x| + ∫ y, |K y| ∂P := (psiL1_props hW).2.2.2 x
  have hi : primL1 ψ 1 = K x - ∫ y, K y ∂P := by
    rw [← effFun_integral_psiL1 hP1 x, effFun_intL1_apply, primL1_apply, Set.Icc.coe_one]
  have hlow : |K x| - ∫ y, |K y| ∂P ≤ ‖primL1 ψ‖ := by
    have h1 := ContinuousMap.norm_coe_le_norm (primL1 ψ) 1
    rw [hi, Real.norm_eq_abs] at h1
    have h2 : |∫ y, K y ∂P| ≤ ∫ y, |K y| ∂P := abs_integral_le_integral_abs
    have h3 := abs_sub_abs_le_abs_sub (K x) (∫ y, K y ∂P)
    have h4 := neg_abs_le (∫ y, K y ∂P)
    have h5 : |K x| - ∫ y, |K y| ∂P ≤ |K x| - |∫ y, K y ∂P| := by linarith
    linarith [abs_sub_comm (K x) (∫ y, K y ∂P)]
  have hP := norm_primL1_apply_le ψ
  exact ⟨hlow.trans hP, hup, hlow, hP.trans hup⟩

/-- Under a finite mean, `K` is bounded on `[0, ∞)`:
`0 ≤ K(x) ≤ ∫_0^∞ (1 - F) < ∞` for `x ≥ 0`. -/
theorem effRemark_intSurvivalFn_bdd {P : Measure ℝ} [IsProbabilityMeasure P] (hP1 : Integrable id P)
    {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun t => 1 - cdf P t) (Ioi 0) ∧ 0 ≤ intSurvivalFn (cdf P) x ∧
      intSurvivalFn (cdf P) x ≤ ∫ t in Ioi 0, (1 - cdf P t) := by
  have hF := isCDF_cdf P
  have hI := integrableOn_fbar_Ioi_of_integrable hP1
  refine ⟨hI, ?_, ?_⟩
  · rw [intSurvivalFn, intervalIntegral.integral_of_le hx]
    exact setIntegral_nonneg measurableSet_Ioc fun t _ => hF.fbar_nonneg t
  · rw [intSurvivalFn, intervalIntegral.integral_of_le hx]
    exact setIntegral_mono_set hI
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ => hF.fbar_nonneg t)
      Ioc_subset_Ioi_self.eventuallyLE

/-! ### Comparison of the norms: the uniform norm -/

/-- `h_β(y) = y - c_β` for `y ≤ β`. -/
private theorem effRemark_hIdx_le (β : EReal) :
    ∃ c : ℝ, ∀ y : ℝ, (y : EReal) ≤ β → hIdx β y = y - c := by
  induction β using EReal.rec with
  | bot => exact ⟨0, fun y hy => absurd hy (by simp)⟩
  | top => exact ⟨0, fun y _ => by simp⟩
  | coe b =>
    exact ⟨if b < 0 then b else 0, fun y hy => by
      rw [hIdx_coe, min_eq_left (EReal.coe_le_coe_iff.mp hy)]⟩

/-- Uniform norm: for `x` in the support, the influence function `ψ(x)` of
`efficiency_uniform_reg` (as in `efficiency_uniform_psi`) has `ψ(x)(1) = x - E X₁` and
`|x| - E|X₁| ≤ ‖ψ(x)‖_∞ ≤ |x| + E|X₁|`, so its norm is `|x| + O(1)`. -/
theorem effRemark_uniform_psi_norm_bounds {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP1 : Integrable id P) (hP2 : MemLp id 2 P) (hF : IsIntegrableCDF (cdf P))
    (hQ : ContinuousOn (quantileFn (cdf P)) (Ioo 0 1)) {x : ℝ}
    (hx : InSupport (cdf P) x) :
    let ψ : ℝ → C(unitInterval, ℝ) := fun y =>
      invDeriv (cdf P) (-(hC y - meanC P))
    ψ x 1 = x - ∫ y, y ∂P ∧ |x| - ∫ y, |y| ∂P ≤ ‖ψ x‖ ∧ ‖ψ x‖ ≤ |x| + ∫ y, |y| ∂P := by
  intro ψ
  have hform := (efficiency_uniform_psi hP1 hP2 hF hQ).2.2.2.1
  -- the value at `1`
  have h1 : ψ x 1 = x - ∫ y, y ∂P := by
    show invDeriv (cdf P) (-(hC x - meanC P)) 1 = _
    rw [invDeriv_apply (isCDF_cdf P) hQ]
    have hq : extQuantile (cdf P) 1 = upperEnd (cdf P) := by
      simp [extQuantile, extQuantileWith]
    simp only [invDerivFun, ContinuousMap.neg_apply, ContinuousMap.sub_apply, hC_apply,
      meanC_apply hP1, Set.Icc.coe_one, hq]
    rw [hIdx_lowerEnd_eq hP1 hx]
    obtain ⟨c, hc⟩ := effRemark_hIdx_le (upperEnd (cdf P))
    have hae : ∀ᵐ y ∂P, hIdx (upperEnd (cdf P)) y = y - c :=
      (ae_inSupport hP1).mono fun y hy => hc y hy.2
    rw [integral_congr_ae hae,
      integral_sub (show Integrable (fun y : ℝ => y) P from hP1) (integrable_const c),
      integral_const, hc x hx.2]
    simp only [probReal_univ, one_smul]
    ring
  have hE : |∫ y, y ∂P| ≤ ∫ y, |y| ∂P := abs_integral_le_integral_abs
  have hEn : 0 ≤ ∫ y, |y| ∂P := integral_nonneg fun y => abs_nonneg y
  refine ⟨h1, ?_, ?_⟩
  · have h2 := ContinuousMap.norm_coe_le_norm (ψ x) 1
    rw [h1, Real.norm_eq_abs] at h2
    have h3 := abs_sub_abs_le_abs_sub x (∫ y, y ∂P)
    linarith
  · refine (ContinuousMap.norm_le _ (add_nonneg (abs_nonneg x) hEn)).mpr fun u => ?_
    rw [Real.norm_eq_abs]
    obtain ⟨hu0, hu1⟩ := u.2
    rcases hu0.eq_or_lt with h0 | h0
    · have : u = 0 := Subtype.ext h0.symm
      have hz : ψ x u = 0 := by
        show invDeriv (cdf P) (-(hC x - meanC P)) u = 0
        rw [this]
        exact invDeriv_apply_zero _ _
      rw [hz, abs_zero]
      exact add_nonneg (abs_nonneg x) hEn
    rcases hu1.eq_or_lt with h1' | h1'
    · have : u = 1 := Subtype.ext h1'
      rw [this, h1]
      have := abs_sub (x) (∫ y, y ∂P)
      linarith
    · rw [hform x u hx ⟨h0, h1'⟩]
      set q := quantileFn (cdf P) u
      have hmin : Integrable (fun y : ℝ => min y q) P := hP1.inf (integrable_const q)
      have he : min x q - ∫ y, min y q ∂P = ∫ y, (min x q - min y q) ∂P := by
        rw [integral_sub (integrable_const _) hmin, integral_const]
        simp
      rw [he]
      have hb : ∀ y : ℝ, |min x q - min y q| ≤ |x| + |y| := fun y =>
        (abs_min_sub_min_le_max x q y q).trans (by
          rw [sub_self, abs_zero]
          exact max_le ((abs_sub x y).trans le_rfl) (add_nonneg (abs_nonneg _) (abs_nonneg _)))
      refine (abs_integral_le_integral_abs).trans ?_
      refine (integral_mono ((integrable_const _).sub hmin).abs
        ((integrable_const |x|).add hP1.abs) hb).trans (le_of_eq ?_)
      simp only [Pi.add_apply, id]
      rw [integral_add (integrable_const _)
        (show Integrable (fun y : ℝ => |y|) P from hP1.abs), integral_const]
      simp

/-- The same influence function: for `x` in the support, the image of the
uniform-norm influence function under `C([0, 1]) ⊆ L¹(0, 1)` is the integral-norm one. -/
theorem effRemark_contToL1_psi {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP1 : Integrable id P) (hP2 : MemLp id 2 P) (hF : IsIntegrableCDF (cdf P))
    (hQ : ContinuousOn (quantileFn (cdf P)) (Ioo 0 1)) {x : ℝ}
    (hx : InSupport (cdf P) x) :
    contToL1 (invDeriv (cdf P) (-(hC x - meanC P))) =
      psiL1 P x := by
  have hW : CondW P := condW_of_integrable hP1
  have hform := (efficiency_uniform_psi hP1 hP2 hF hQ).2.2.2.1
  refine Lp.ext ?_
  filter_upwards [contToL1_ae_eq (invDeriv (cdf P) (-(hC x - meanC P))),
    coeFn_psiL1 hW x, ae_restrict_mem measurableSet_Ioo]
    with u h1 h2 hu
  refine h1.trans (Eq.trans ?_ h2.symm)
  rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hu)]
  rw [hform x ⟨u, Ioo_subset_Icc_self hu⟩ hx hu, psiL_of_mem hu]

/-! ### Comparison of the efficient limits -/

/-- `genLorenzL1 G = contToL1 (GL_R)` for a law `R` with a finite mean. -/
theorem effRemark_genLorenzL1_eq_contToL1 {R : Measure ℝ} (hG : IsIntegrableCDF (cdf R)) :
    genLorenzL1 (cdf R) = contToL1 (genLorenzC R) := by
  rw [genLorenzC_eq hG]
  have hae : intQuantileFn (cdf R) =ᵐ[unifP] contToL1 (intQuantileFnC (cdf R)) := by
    filter_upwards [contToL1_ae_eq (intQuantileFnC (cdf R)), ae_restrict_mem measurableSet_Ioo]
      with u h1 hu
    rw [h1, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hu), intQuantileFnC_apply hG]
  have hm : MemLp (intQuantileFn (cdf R)) 1 unifP := (Lp.memLp _).ae_eq hae.symm
  rw [effInt_genLorenzL1_of_memLp hm]
  exact Lp.ext (hm.coeFn_toLp.trans hae)

/-- The limits: if `GL_P` is differentiable along bounded tilts in
`C([0, 1])` with derivative `θ̇` and in `L¹(0, 1)` with derivative `θ̇'`, then
`θ̇' = contToL1 ∘ θ̇`; and if `L`, `L'` have the efficient Gaussian dual marginals of
`IsEfficient` for `θ̇`, `θ̇'`, then `L'` is the image of `L` under `C([0, 1]) ⊆ L¹(0, 1)`. -/
theorem effRemark_limit_image {P : Measure ℝ} [IsProbabilityMeasure P] (hP1 : Integrable id P)
    {θdot : (ℝ → ℝ) → C(unitInterval, ℝ)} {θdot' : (ℝ → ℝ) → Lp ℝ 1 unifP}
    (hd : DiffAlongTilts P genLorenzC θdot)
    (hd' : DiffAlongTilts P (fun R => genLorenzL1 (cdf R)) θdot')
    {L : Measure C(unitInterval, ℝ)} [IsProbabilityMeasure L]
    {L' : Measure (Lp ℝ 1 unifP)} [IsProbabilityMeasure L']
    (hL : ∀ b : StrongDual ℝ C(unitInterval, ℝ),
      L.map b = gaussianReal 0 (adjNormSq P θdot b).toNNReal)
    (hL' : ∀ b : StrongDual ℝ (Lp ℝ 1 unifP),
      L'.map b = gaussianReal 0 (adjNormSq P θdot' b).toNNReal) :
    (∀ h, BddScore P h → θdot' h = contToL1 (θdot h)) ∧ L' = L.map contToL1 := by
  have hθ : ∀ h, BddScore P h → θdot' h = contToL1 (θdot h) := by
    intro h hh
    refine tendsto_nhds_unique (hd'.2.2.2 h hh)
      (((contToL1.continuous.tendsto _).comp (hd.2.2.2 h hh)).congr' ?_)
    filter_upwards [eventually_tilt_ne hh] with t ⟨_, ht⟩
    have := isProbabilityMeasure_tilt hh ht
    simp only [Function.comp_apply, map_smul, map_sub,
      effRemark_genLorenzL1_eq_contToL1 (isIntegrableCDF_cdf (Core.integrable_tilt hh ht hP1)),
      effRemark_genLorenzL1_eq_contToL1 (isIntegrableCDF_cdf hP1)]
  refine ⟨hθ, ?_⟩
  have hadj : ∀ b : StrongDual ℝ (Lp ℝ 1 unifP),
      adjNormSq P θdot' b = adjNormSq P θdot (b.comp contToL1) := by
    intro b
    unfold adjNormSq
    congr 1
    funext h
    rw [hθ h.1 h.2.1]
    rfl
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  refine Measure.ext_of_charFunDual (funext fun b => ?_)
  rw [charFunDual_map, charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one, hL', hL,
    hadj]

/-- The limits: if `GL_n` is efficient for `GL_P` both in `C([0, 1])` and in
`L¹(0, 1)` (as under `E X₁² < ∞` and a continuous `Q`, by `efficiency_uniform_reg` and
`efficiency_integral_reg`), then the efficient limits are images of one another under
`C([0, 1]) ⊆ L¹(0, 1)`. -/
theorem effRemark_efficient_limit_image {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP1 : Integrable id P) {T : ∀ n, (Fin n → ℝ) → C(unitInterval, ℝ)}
    {T' : ∀ n, (Fin n → ℝ) → Lp ℝ 1 unifP} (hU : IsEfficient P genLorenzC T)
    (hI : IsEfficient P (fun R => genLorenzL1 (cdf R)) T') :
    ∃ (L : Measure C(unitInterval, ℝ)) (L' : Measure (Lp ℝ 1 unifP))
      (_ : IsProbabilityMeasure L) (_ : IsProbabilityMeasure L'),
      IsRegular P genLorenzC T L ∧ IsRegular P (fun R => genLorenzL1 (cdf R)) T' L' ∧
        L' = L.map contToL1 := by
  obtain ⟨θdot, hd, L, hL, hreg, hm⟩ := hU
  obtain ⟨θdot', hd', L', hL', hreg', hm'⟩ := hI
  exact ⟨L, L', hL, hL', hreg, hreg', (effRemark_limit_image hP1 hd hd' hm hm').2⟩

/-! ### The one-dimensional tilt submodel through an atom -/

/-- On `dP_t = (1 + t h) dP` with `P = twoPoint α`, `h = 1{x = 0} - α`, and `1 + t h ≥ 0`,
`GL_{P_t}(α) = (-tc)₊` with `c = α(1 - α)`. -/
theorem effRemark_tilt_GL {α t : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (ht1 : 0 ≤ 1 + t * (1 - α))
    (ht2 : 0 ≤ 1 - t * α) :
    intQuantileFn (cdf (tilt (twoPoint α) (atomScore α) t)) α =
      max (-(t * (α * (1 - α)))) 0 := by
  have hα0 := hα.1.le
  have hα1 := hα.2.le
  have e := shortfallAtom_tilt hα0 hα1 1 t
  rw [one_smul, mul_one] at e
  have hp0 : 0 ≤ α + t * (α * (1 - α)) := by
    have : α + t * (α * (1 - α)) = α * (1 + t * (1 - α)) := by ring
    rw [this]
    exact mul_nonneg hα0 ht1
  have hp1 : α + t * (α * (1 - α)) ≤ 1 := by
    have : 1 - (α + t * (α * (1 - α))) = (1 - α) * (1 - t * α) := by ring
    have : 0 ≤ (1 - α) * (1 - t * α) := mul_nonneg (by linarith) ht2
    linarith
  rw [e, shortfallAtom_cdf hp0 hp1, shortfallAtom_intQuantileFn hp0 hα.1 hα1]
  congr 1
  ring

/-- `GL_{P_t}(α) = (-tc)₊` for all small `|t|`. -/
theorem effRemark_tilt_GL_nhds {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) : ∀ᶠ t in 𝓝 (0 : ℝ),
    intQuantileFn (cdf (tilt (twoPoint α) (atomScore α) t)) α =
      max (-(t * (α * (1 - α)))) 0 := by
  filter_upwards [Ioo_mem_nhds (neg_one_lt_zero : (-1 : ℝ) < 0) one_pos] with t ht
  obtain ⟨ha0, ha1⟩ := hα
  obtain ⟨ht0, ht1⟩ := ht
  exact effRemark_tilt_GL ⟨ha0, ha1⟩ (by nlinarith) (by nlinarith)

/-- **The level at an atom**: `t ↦ GL_{P_t}(α)` has right derivative `0` and left derivative
`-c = -α(1 - α) ≠ 0` at `0`; the one-sided derivatives are not linear (`d⁺(-1) = c ≠ -d⁺(1)`), so
the map is not differentiable at `0`. -/
theorem effRemark_tilt_GL_oneSided {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    let f : ℝ → ℝ := fun t => intQuantileFn (cdf (tilt (twoPoint α) (atomScore α) t)) α
    f 0 = 0 ∧ HasDerivWithinAt f 0 (Ici 0) 0 ∧ HasDerivWithinAt f (-(α * (1 - α))) (Iic 0) 0 ∧
      ¬ DifferentiableAt ℝ f 0 := by
  intro f
  set c := α * (1 - α) with hcdef
  have hc : 0 < c := mul_pos hα.1 (by linarith [hα.2])
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), f t = max (-(t * c)) 0 := effRemark_tilt_GL_nhds hα
  have hf0 : f 0 = 0 := by
    rw [hev.self_of_nhds]
    simp
  have hR : HasDerivWithinAt f 0 (Ici 0) 0 := by
    refine (hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) (0 : ℝ)).congr_of_eventuallyEq ?_ hf0
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with t ht hts
    rw [ht]
    exact max_eq_right (by nlinarith [mem_Ici.mp hts])
  have hL : HasDerivWithinAt f (-c) (Iic 0) 0 := by
    have hd : HasDerivAt (fun t : ℝ => -(t * c)) (-c) 0 := by
      exact (hasDerivAt_mul_const c).neg
    refine hd.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by rw [hf0]; ring)
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with t ht hts
    rw [ht]
    exact max_eq_left (by nlinarith [mem_Iic.mp hts])
  refine ⟨hf0, hR, hL, fun hdiff => ?_⟩
  have h1 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt hR
  have h2 := (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt hL
  linarith

end QuantileProcess.IntegratedQuantile
