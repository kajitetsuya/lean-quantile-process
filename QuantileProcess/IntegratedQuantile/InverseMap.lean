/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.Derivative
import QuantileProcess.IntegratedQuantile.Duality
import QuantileProcess.IntegratedQuantile.Polya
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Hadamard differentiability of the inverse map in the Alexiewicz norm

Let `F ∈ 𝔻¹` with left quantile `Q` continuous on `(0, 1)`. For `t_n → 0` with `t_n > 0`,
directions `h_n → h` in `A`, and cdfs `G_n ∈ 𝔻¹_F` with `G̃_n = F̃ + t_n h_n`, the difference
quotients `(G_n⁻¹ - Q) / t_n` converge in `A(0, 1)` to the element whose primitive is
`u ↦ (Jh)(α_F) - (Jh)(Q(u))` (`hadamard_inverse`).

Everything is stated at the primitive level. A direction `h ∈ A` is represented by
`H = Jh ∈ C(EReal, ℝ)` with `H ⊥ = 0`, so `‖h_n - h‖_A → 0` is `H_n → H` in `C(EReal, ℝ)`; the
perturbation `G̃_n = F̃ + t_n h_n` is `JG_n = JF + t_n H_n` on `ℝ`; and convergence in `A(0, 1)`
is uniform convergence of primitives on `[0, 1]`.

The proof uses the integrated duality (`integratedDuality`) and Pólya's theorem for monotone
functions (`polyaMonotone`), both proved in this library. -/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory QuantileProcess.Core

variable {F G : ℝ → ℝ}

/-! ### The primitive `JG` -/

theorem _root_.QuantileProcess.Core.IsCDF.integrableOn_Icc (hG : IsCDF G) (a b : ℝ) : IntegrableOn G (Icc a b) :=
  hG.mono.locallyIntegrable.integrableOn_isCompact isCompact_Icc

theorem _root_.QuantileProcess.Core.IsCDF.integrableOn_Iic_of (hG : IsCDF G) {x : ℝ} (hx : IntegrableOn G (Iic x))
    (y : ℝ) : IntegrableOn G (Iic y) :=
  (hx.union (hG.integrableOn_Icc x y)).mono_set fun z hz => by
    rcases le_total z x with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hz⟩

/-- `JG` is continuous. If `G` is not integrable on a left half-line, the Bochner integral
defining `JG` vanishes identically and the claim is trivial. -/
theorem _root_.QuantileProcess.Core.IsCDF.continuous_intCdf (hG : IsCDF G) : Continuous (intCdf G) := by
  by_cases hI : IntegrableOn G (Iic 0)
  · have h : intCdf G = fun x => intCdf G 0 + ∫ t in (0 : ℝ)..x, G t := by
      funext x
      rw [← intervalIntegral.integral_Iic_sub_Iic hI (hG.integrableOn_Iic_of hI x)]
      unfold intCdf
      ring
    rw [h]
    exact continuous_const.add
      (intervalIntegral.continuous_primitive (fun _ _ => hG.mono.intervalIntegrable) 0)
  · have h : intCdf G = fun _ => 0 := funext fun x =>
      integral_undef fun hx => hI (hG.integrableOn_Iic_of hx 0)
    rw [h]
    exact continuous_const

theorem _root_.QuantileProcess.Core.IsCDF.intCdf_nonneg (hG : IsCDF G) (x : ℝ) : 0 ≤ intCdf G x :=
  setIntegral_nonneg measurableSet_Iic fun y _ => hG.nonneg y

theorem continuousOn_intQuantileFn (hG : IsIntegrableCDF G) : ContinuousOn (intQuantileFn G) (Icc 0 1) := by
  have h : IntegrableOn (quantileFn G) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioo]
    exact hG.2
  have := intervalIntegral.continuousOn_primitive_interval h
  rw [uIcc_of_le zero_le_one] at this
  exact this

/-! ### Support endpoints and the domain `𝔻¹_F` -/

theorem intCdf_eq_zero_of_lt_lowerEnd (hG : ∀ y : ℝ, (y : EReal) < lowerEnd F → G y = 0)
    {x : ℝ} (hx : (x : EReal) < lowerEnd F) : intCdf G x = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun y hy =>
    hG y (lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hy) hx)

theorem _root_.QuantileProcess.Core.IsCDF.lowerEnd_ne_top (hF : IsCDF F) : lowerEnd F ≠ ⊤ :=
  ne_top_of_le_ne_top (EReal.coe_ne_top _)
    (hF.lowerEnd_le_quantile (u := 1 / 2) ⟨by norm_num, by norm_num⟩)

theorem _root_.QuantileProcess.Core.IsCDF.lowerEnd_le_upperEnd (hF : IsCDF F) : lowerEnd F ≤ upperEnd F :=
  have h : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  (hF.lowerEnd_le_quantile h).trans (hF.quantile_le_upperEnd h)

theorem _root_.QuantileProcess.Core.IsAdmissibleCDF.lowerEnd_le_quantile (hG : IsAdmissibleCDF F G) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    lowerEnd F ≤ (quantileFn G u : EReal) := by
  by_contra h
  have h0 : G (quantileFn G u) = 0 := hG.2.1 _ (not_le.mp h)
  have := hG.1.1.le_apply_quantile hu
  linarith [hu.1]

theorem _root_.QuantileProcess.Core.IsAdmissibleCDF.quantile_le_upperEnd (hG : IsAdmissibleCDF F G) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    (quantileFn G u : EReal) ≤ upperEnd F := by
  by_contra h
  obtain ⟨y, hy1, hy2⟩ := EReal.lt_iff_exists_real_btwn.mp (not_le.mp h)
  have hGy : G y = 1 := hG.2.2 y hy1.le
  have : quantileFn G u ≤ y := (hG.1.1.quantile_le_iff hu).mpr (by rw [hGy]; exact hu.2.le)
  exact absurd (EReal.coe_lt_coe_iff.mp hy2) (not_lt.mpr this)

/-- Feasibility forces the direction to vanish at `α_F`: if `G` agrees with `F` below `α_F`
and `JG = JF + t K` with `t > 0` and `K ⊥ = 0`, then `K(α_F) = 0`. -/
theorem apply_lowerEnd_eq_zero (hF : IsCDF F)
    (hG : ∀ y : ℝ, (y : EReal) < lowerEnd F → G y = 0) {t : ℝ} (ht : 0 < t)
    (K : C(EReal, ℝ)) (hK0 : K ⊥ = 0) (hpert : ∀ x : ℝ, intCdf G x = intCdf F x + t * K x) :
    K (lowerEnd F) = 0 := by
  have hreal : ∀ x : ℝ, (x : EReal) < lowerEnd F → K x = 0 := by
    intro x hx
    have h := hpert x
    rw [intCdf_eq_zero_of_lt_lowerEnd hG hx,
      intCdf_eq_zero_of_lt_lowerEnd (fun y hy => hF.eq_zero_of_lt_lowerEnd hy) hx] at h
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

/-- Feasibility forces the direction to vanish on `[-∞, α_F]`: if `G` agrees with `F` below
`α_F` and `JG = JF + t K` with `t > 0` and `K ⊥ = 0`, then `K = 0` on `[-∞, α_F]`. -/
theorem apply_eq_zero_of_le_lowerEnd (hF : IsCDF F)
    (hG : ∀ y : ℝ, (y : EReal) < lowerEnd F → G y = 0) {t : ℝ} (ht : 0 < t)
    (K : C(EReal, ℝ)) (hK0 : K ⊥ = 0) (hpert : ∀ x : ℝ, intCdf G x = intCdf F x + t * K x) :
    ∀ x : EReal, x ≤ lowerEnd F → K x = 0 := by
  intro x hx
  rcases eq_or_lt_of_le hx with h | h
  · rw [h]
    exact apply_lowerEnd_eq_zero hF hG ht K hK0 hpert
  induction x using EReal.rec with
  | bot => exact hK0
  | top => exact absurd h (not_lt.mpr le_top)
  | coe y =>
    have h' := hpert y
    rw [intCdf_eq_zero_of_lt_lowerEnd hG h,
      intCdf_eq_zero_of_lt_lowerEnd (fun z hz => hF.eq_zero_of_lt_lowerEnd hz) h] at h'
    have : t * K y = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left ht.ne'

/-- Feasibility forces `Jh = 0` on `[-∞, α_F]`, for the directions `H_n` and their limit `H`. -/
theorem perturbation_eq_zero_of_le_lowerEnd (hF : IsIntegrableCDF F)
    {t : ℕ → ℝ} (ht : ∀ n, 0 < t n)
    {H : C(EReal, ℝ)} {Hs : ℕ → C(EReal, ℝ)} (hHs : Tendsto Hs atTop (𝓝 H))
    (hHs0 : ∀ n, Hs n ⊥ = 0)
    {G : ℕ → ℝ → ℝ} (hG : ∀ n, IsAdmissibleCDF F (G n))
    (hpert : ∀ n (x : ℝ), intCdf (G n) x = intCdf F x + t n * Hs n x) :
    (∀ n, ∀ x : EReal, x ≤ lowerEnd F → Hs n x = 0) ∧
      ∀ x : EReal, x ≤ lowerEnd F → H x = 0 := by
  have hvan : ∀ n, ∀ x : EReal, x ≤ lowerEnd F → Hs n x = 0 := fun n =>
    apply_eq_zero_of_le_lowerEnd hF.1 (hG n).2.1 (ht n) (Hs n) (hHs0 n) (hpert n)
  refine ⟨hvan, fun x hx => ?_⟩
  have hc : Tendsto (fun n => Hs n x) atTop (𝓝 (H x)) :=
    ((continuous_eval_const x).tendsto H).comp hHs
  simp only [hvan _ x hx] at hc
  exact tendsto_nhds_unique hc tendsto_const_nhds

/-! ### Envelope bounds -/

/-- The envelope bounds for the difference quotients of the inverse map: for `u ∈ (0, 1)`,
`-K(Q(u)) ≤ ((J_u G⁻¹)(u) - (J_u Q)(u)) / t ≤ -K(G⁻¹(u))`. -/
theorem envelope (hF : IsIntegrableCDF F) (hG : IsIntegrableCDF G) {t : ℝ} (ht : 0 < t)
    (K : C(EReal, ℝ)) (hpert : ∀ x : ℝ, intCdf G x = intCdf F x + t * K x) {u : ℝ}
    (hu : u ∈ Ioo 0 1) :
    -K (quantileFn F u) ≤ (intQuantileFn G u - intQuantileFn F u) / t ∧
      (intQuantileFn G u - intQuantileFn F u) / t ≤ -K (quantileFn G u) := by
  obtain ⟨hFlub, hFmax⟩ := integratedDuality F hF u (Ioo_subset_Icc_self hu)
  obtain ⟨hGlub, hGmax⟩ := integratedDuality G hG u (Ioo_subset_Icc_self hu)
  have hqF := (hFmax hu (quantileFn F u)).mpr
    ⟨fun y hy => (hF.1.apply_lt_of_lt_quantile hu hy).le, hF.1.le_apply_quantile hu⟩
  have hqG := (hGmax hu (quantileFn G u)).mpr
    ⟨fun y hy => (hG.1.apply_lt_of_lt_quantile hu hy).le, hG.1.le_apply_quantile hu⟩
  have h1 : u * quantileFn F u - intCdf G (quantileFn F u) ≤ intQuantileFn G u :=
    hGlub.1 (mem_range_self _)
  have h2 : u * quantileFn G u - intCdf F (quantileFn G u) ≤ intQuantileFn F u :=
    hFlub.1 (mem_range_self _)
  rw [hpert] at h1 hqG
  constructor
  · rw [le_div_iff₀ ht]
    linarith
  · rw [div_le_iff₀ ht]
    linarith

/-! ### Convergence of the maximizers -/

/-- Maximizers of uniformly convergent perturbations of a continuous coercive function with a
unique maximizer converge to that maximizer. -/
theorem tendsto_of_unique_max {φ : ℝ → ℝ} (hφ : Continuous φ) {q : ℝ}
    (hmax : ∀ x, φ x ≤ φ q) (huniq : ∀ x, φ q ≤ φ x → x = q)
    (hcoer : Tendsto φ (cocompact ℝ) atBot) {ψ : ℕ → ℝ → ℝ}
    (hψ : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, |ψ n x - φ x| ≤ ε) {x : ℕ → ℝ}
    (hx : ∀ n y, ψ n y ≤ ψ n (x n)) : Tendsto x atTop (𝓝 q) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨η, hη, hK⟩ : ∃ η > 0, ∀ y, δ ≤ |y - q| → φ y ≤ φ q - η := by
    obtain ⟨T, hT, hTsub⟩ := mem_cocompact.mp (hcoer.eventually (eventually_le_atBot (φ q - 1)))
    have hKc : IsCompact (T ∩ {y | δ ≤ |y - q|}) :=
      hT.inter_right (isClosed_le continuous_const (continuous_id.sub continuous_const).abs)
    by_cases hne : (T ∩ {y | δ ≤ |y - q|}).Nonempty
    · obtain ⟨y0, hy0K, hy0⟩ := hKc.exists_isMaxOn hne hφ.continuousOn
      have hlt : φ y0 < φ q := by
        refine lt_of_le_of_ne (hmax y0) fun h => ?_
        have := huniq y0 h.ge
        have h' := hy0K.2
        simp only [mem_ofPred_eq, this, sub_self, abs_zero] at h'
        linarith
      refine ⟨min 1 (φ q - φ y0), lt_min one_pos (sub_pos.mpr hlt), fun y hy => ?_⟩
      by_cases hyT : y ∈ T
      · have := isMaxOn_iff.mp hy0 y ⟨hyT, hy⟩
        linarith [min_le_right 1 (φ q - φ y0)]
      · have : φ y ≤ φ q - 1 := hTsub hyT
        linarith [min_le_left 1 (φ q - φ y0)]
    · refine ⟨1, one_pos, fun y hy => ?_⟩
      exact hTsub fun hyT => hne ⟨y, hyT, hy⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hψ (η / 3) (by positivity))
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  by_contra hcon
  have h1 := hK _ (not_lt.mp hcon)
  have h2 := abs_le.mp (hN n hn (x n))
  have h3 := abs_le.mp (hN n hn q)
  have h4 := hx n q
  linarith [h2.1, h2.2, h3.1, h3.2]

/-- The objective `x ↦ u x - (JF)(x)` tends to `-∞` at both ends when `0 < u < 1`. -/
theorem tendsto_objective_cocompact (hF : IsIntegrableCDF F) {u : ℝ}
    (hu : u ∈ Ioo 0 1) : Tendsto (fun x => u * x - intCdf F x) (cocompact ℝ) atBot := by
  rw [cocompact_eq_atBot_atTop]
  refine tendsto_sup.mpr ⟨?_, ?_⟩
  · refine tendsto_atBot_mono (fun x => ?_) (tendsto_id.const_mul_atBot hu.1)
    have := hF.1.intCdf_nonneg x
    simp only [id]
    linarith
  · have hlub := (integratedDuality F hF 1 ⟨zero_le_one, le_rfl⟩).1
    have hlim : Tendsto (fun x => (u - 1) * x + intQuantileFn F 1) atTop atBot :=
      (tendsto_id.const_mul_atTop_of_neg (by linarith [hu.2])).atBot_add tendsto_const_nhds
    refine tendsto_atBot_mono (fun x => ?_) hlim
    have : 1 * x - intCdf F x ≤ intQuantileFn F 1 := hlub.1 (mem_range_self x)
    linarith

/-- For `u ∈ (0, 1)` and `Q` continuous at `u`, `Q(u)` is the unique maximizer of
`x ↦ u x - (JF)(x)`. -/
theorem eq_quantileFn_of_max (hF : IsIntegrableCDF F)
    (hQ : ContinuousOn (quantileFn F) (Ioo 0 1)) {u : ℝ} (hu : u ∈ Ioo 0 1) {x : ℝ}
    (hx : u * quantileFn F u - intCdf F (quantileFn F u) ≤ u * x - intCdf F x) :
    x = quantileFn F u := by
  obtain ⟨hlub, hmax⟩ := integratedDuality F hF u (Ioo_subset_Icc_self hu)
  have hq := (hmax hu (quantileFn F u)).mpr
    ⟨fun y hy => (hF.1.apply_lt_of_lt_quantile hu hy).le, hF.1.le_apply_quantile hu⟩
  have hxle : u * x - intCdf F x ≤ intQuantileFn F u := hlub.1 (mem_range_self x)
  obtain ⟨hleft, hright⟩ := (hmax hu x).mp (by linarith)
  refine le_antisymm (not_lt.mp fun hlt => ?_) ((hF.1.quantile_le_iff hu).mpr hright)
  have hge : ∀ v ∈ Ioo u 1, x ≤ quantileFn F v := by
    intro v hv
    refine le_of_forall_lt fun y hy => ?_
    by_contra h
    have hv' : v ∈ Ioo (0 : ℝ) 1 := ⟨hu.1.trans hv.1, hv.2⟩
    have h1 := (hF.1.quantile_le_iff hv').mp (not_lt.mp h)
    have h2 := hleft y hy
    linarith [hv.1]
  have hc : Tendsto (quantileFn F) (𝓝[>] u) (𝓝 (quantileFn F u)) :=
    (hQ.continuousAt (Ioo_mem_nhds hu.1 hu.2)).tendsto.mono_left nhdsWithin_le_nhds
  have : x ≤ quantileFn F u := ge_of_tendsto hc (by
    filter_upwards [Ioo_mem_nhdsGT hu.2] with v hv using hge v hv)
  linarith

/-- Pointwise convergence of the maximizers of the perturbed dual objectives:
`G_n⁻¹(u) → Q(u)` for every `u ∈ (0, 1)`. -/
theorem tendsto_quantileFn (hF : IsIntegrableCDF F)
    (hQ : ContinuousOn (quantileFn F) (Ioo 0 1)) {G : ℕ → ℝ → ℝ} (hG : ∀ n, IsIntegrableCDF (G n))
    {t : ℕ → ℝ} (ht : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0))
    {Hs : ℕ → C(EReal, ℝ)} {H : C(EReal, ℝ)} (hHs : Tendsto Hs atTop (𝓝 H))
    (hpert : ∀ n (x : ℝ), intCdf (G n) x = intCdf F x + t n * Hs n x)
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
    have hprod : Tendsto (fun n => t n * ‖Hs n‖) atTop (𝓝 0) := by
      simpa using ht0.mul hHs.norm
    filter_upwards [hprod.eventually (Iic_mem_nhds hε)] with n hn x
    rw [hpert n x]
    have h1 := (Hs n).norm_coe_le_norm x
    rw [Real.norm_eq_abs] at h1
    calc |u * x - (intCdf F x + t n * Hs n x) - (u * x - intCdf F x)|
        = t n * |Hs n x| := by
          rw [show u * x - (intCdf F x + t n * Hs n x) - (u * x - intCdf F x) =
            -(t n * Hs n x) by ring, abs_neg, abs_mul, abs_of_pos (ht n)]
      _ ≤ t n * ‖Hs n‖ := mul_le_mul_of_nonneg_left h1 (ht n).le
      _ ≤ ε := hn
  · obtain ⟨hlub, hmax⟩ := integratedDuality (G n) (hG n) u (Ioo_subset_Icc_self hu)
    have hq := (hmax hu (quantileFn (G n) u)).mpr
      ⟨fun y hy => ((hG n).1.apply_lt_of_lt_quantile hu hy).le, (hG n).1.le_apply_quantile hu⟩
    show u * y - intCdf (G n) y ≤ u * quantileFn (G n) u - intCdf (G n) (quantileFn (G n) u)
    rw [hq]
    exact hlub.1 (mem_range_self y)

/-! ### Uniform convergence in `EReal` -/

/-- An order isomorphism `EReal ≃o [0, 1]`, used to measure distances in `EReal`. -/
noncomputable def erealIcc : EReal ≃o Icc (0 : ℝ) 1 :=
  EReal.expOrderIso.trans ENNReal.orderIsoUnitIntervalBirational

/-- The coordinate `EReal → [0, 1] ⊆ ℝ` given by `erealIcc`. -/
noncomputable def erealCoord (e : EReal) : ℝ := (erealIcc e : ℝ)

theorem continuous_erealCoord : Continuous erealCoord :=
  continuous_subtype_val.comp erealIcc.toHomeomorph.continuous

theorem monotone_erealCoord : Monotone erealCoord := fun _ _ h => erealIcc.monotone h

/-- A continuous function on `EReal` is uniformly continuous for the coordinate `erealCoord`. -/
theorem exists_delta (H : C(EReal, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a b : EReal, |erealCoord a - erealCoord b| < δ → |H a - H b| < ε := by
  have hK : Continuous fun y : Icc (0 : ℝ) 1 => H (erealIcc.symm y) :=
    H.continuous.comp erealIcc.symm.toHomeomorph.continuous
  obtain ⟨δ, hδ, h⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hK) ε hε
  refine ⟨δ, hδ, fun a b hab => ?_⟩
  have := h (a := erealIcc a) (b := erealIcc b) (by rw [Subtype.dist_eq, Real.dist_eq]; exact hab)
  simpa [Real.dist_eq] using this

theorem monotoneOn_extQuantileWith {a b : EReal} (hG : IsCDF G)
    (ha : ∀ u ∈ Ioo (0 : ℝ) 1, a ≤ (quantileFn G u : EReal))
    (hb : ∀ u ∈ Ioo (0 : ℝ) 1, (quantileFn G u : EReal) ≤ b) (hab : a ≤ b) :
    MonotoneOn (extQuantileWith a b G) (Icc 0 1) := by
  intro u hu v hv huv
  obtain ⟨hu0, hu1⟩ := hu
  obtain ⟨hv0, hv1⟩ := hv
  simp only [extQuantileWith]
  split_ifs <;>
    first
    | exact le_rfl
    | exact hab
    | exact ha v ⟨by linarith, by linarith⟩
    | exact hb u ⟨by linarith, by linarith⟩
    | exact EReal.coe_le_coe_iff.mpr
        (hG.monotoneOn_quantile ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ huv)
    | (exfalso; linarith)

/-! ### The theorem -/

/-- **Hadamard differentiability of the inverse map in the Alexiewicz norm**,
stated at the primitive level.

`F ∈ 𝔻¹` with `Q = F⁻¹` continuous on `(0, 1)`; `t_n > 0`, `t_n → 0`; `H_n → H` in
`C(EReal, ℝ)` with `H_n ⊥ = 0` (that is, `h_n → h` in `A` with `Jh_n = H_n`, `Jh = H`);
`G_n ∈ 𝔻¹_F` with `JG_n = JF + t_n H_n` (that is, `G̃_n = F̃ + t_n h_n`). Then the primitives of
the difference quotients `(G_n⁻¹ - Q) / t_n` converge uniformly on `[0, 1]` to
`u ↦ H(α_F) - H(Q(u))`, the primitive of the derivative (`invDeriv`). -/
theorem hadamard_inverse
    (hF : IsIntegrableCDF F) (hQ : ContinuousOn (quantileFn F) (Ioo 0 1))
    {t : ℕ → ℝ} (ht : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0))
    {H : C(EReal, ℝ)} {Hs : ℕ → C(EReal, ℝ)} (hHs : Tendsto Hs atTop (𝓝 H))
    (hHs0 : ∀ n, Hs n ⊥ = 0)
    {G : ℕ → ℝ → ℝ} (hG : ∀ n, IsAdmissibleCDF F (G n))
    (hpert : ∀ n (x : ℝ), intCdf (G n) x = intCdf F x + t n * Hs n x) :
    TendstoUniformlyOn (fun n u => (intQuantileFn (G n) u - intQuantileFn F u) / t n)
      (invDerivFun F H) atTop (Icc 0 1) := by
  -- The directions vanish at `α_F`.
  have hvan : ∀ n, Hs n (lowerEnd F) = 0 := fun n =>
    apply_lowerEnd_eq_zero hF.1 (hG n).2.1 (ht n) (Hs n) (hHs0 n) (hpert n)
  have hH0 : H (lowerEnd F) = 0 := by
    have hc : Tendsto (fun n => Hs n (lowerEnd F)) atTop (𝓝 (H (lowerEnd F))) :=
      ((continuous_eval_const (lowerEnd F)).tendsto H).comp hHs
    simp only [hvan] at hc
    exact tendsto_nhds_unique hc tendsto_const_nhds
  -- Pointwise convergence of the quantiles.
  have hconv : ∀ u ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n => quantileFn (G n) u) atTop (𝓝 (quantileFn F u)) :=
    fun u hu => tendsto_quantileFn hF hQ (fun n => (hG n).1) ht ht0 hHs hpert hu
  -- Uniform convergence in the coordinate of `EReal`, by Pólya's theorem.
  set f : ℕ → ℝ → ℝ := fun n u => erealCoord (extQuantileWith (lowerEnd F) (upperEnd F) (G n) u)
    with hf
  set g : ℝ → ℝ := fun u => erealCoord (extQuantile F u) with hg
  have hmono : ∀ n, MonotoneOn (f n) (Icc 0 1) := fun n =>
    monotone_erealCoord.comp_monotoneOn (monotoneOn_extQuantileWith (hG n).1.1
      (fun u hu => (hG n).lowerEnd_le_quantile hu) (fun u hu => (hG n).quantile_le_upperEnd hu)
      hF.1.lowerEnd_le_upperEnd)
  have hgc : ContinuousOn g (Icc 0 1) :=
    continuous_erealCoord.comp_continuousOn (hF.1.continuousOn_extQuantile hQ)
  have hfu : ∀ n, ∀ u ∈ Ioo (0 : ℝ) 1, f n u = erealCoord (quantileFn (G n) u) := fun n u hu => by
    simp [hf, extQuantileWith, not_le.mpr hu.1, not_le.mpr hu.2]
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
  -- Assemble the envelope bounds.
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hHδ⟩ := exists_delta H (by positivity : 0 < ε / 4)
  have hnorm : ∀ᶠ n in atTop, ‖Hs n - H‖ < ε / 4 :=
    (tendsto_iff_norm_sub_tendsto_zero.mp hHs).eventually (Iio_mem_nhds (by positivity))
  filter_upwards [hnorm, hunif δ hδ] with n hn hfg
  have hin : ∀ u ∈ Ioo (0 : ℝ) 1,
      |(intQuantileFn (G n) u - intQuantileFn F u) / t n - invDerivFun F H u| ≤ ε / 2 := by
    intro u hu
    obtain ⟨hlo, hhi⟩ := envelope hF (hG n).1 (ht n) (Hs n) (hpert n) hu
    have hT : invDerivFun F H u = -H (quantileFn F u) := by
      simp [invDerivFun, hH0, extQuantile_of_mem hu]
    have e1 : |Hs n (quantileFn F u) - H (quantileFn F u)| ≤ ‖Hs n - H‖ := by
      simpa [Real.norm_eq_abs] using (Hs n - H).norm_coe_le_norm (quantileFn F u)
    have e2 : |Hs n (quantileFn (G n) u) - H (quantileFn (G n) u)| ≤ ‖Hs n - H‖ := by
      simpa [Real.norm_eq_abs] using (Hs n - H).norm_coe_le_norm (quantileFn (G n) u)
    have e3 : |H (quantileFn (G n) u) - H (quantileFn F u)| < ε / 4 := by
      refine hHδ _ _ ?_
      have := hfg u (Ioo_subset_Icc_self hu)
      rw [hfu n u hu, hgu u hu, Real.dist_eq, abs_sub_comm] at this
      exact this
    rw [hT, abs_le]
    have e1' := abs_le.mp e1
    have e2' := abs_le.mp e2
    have e3' := abs_lt.mp e3
    constructor <;> linarith [e1'.1, e1'.2, e2'.1, e2'.2, e3'.1, e3'.2]
  have hcont : ContinuousOn
      (fun u => (intQuantileFn (G n) u - intQuantileFn F u) / t n - invDerivFun F H u) (Icc 0 1) := by
    have hT : ContinuousOn (invDerivFun F H) (Icc 0 1) :=
      continuous_const.continuousOn.sub
        (H.continuous.comp_continuousOn (hF.1.continuousOn_extQuantile hQ))
    exact (((continuousOn_intQuantileFn (hG n).1).sub (continuousOn_intQuantileFn hF)).div_const
      _).sub hT
  intro u hu
  have hcl : u ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact hu
  have : (𝓝[Ioo (0 : ℝ) 1] u).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hlim := ((continuous_abs.continuousAt).comp_continuousWithinAt
    ((hcont u hu).mono Ioo_subset_Icc_self)).tendsto
  have : |(intQuantileFn (G n) u - intQuantileFn F u) / t n - invDerivFun F H u| ≤ ε / 2 :=
    le_of_tendsto hlim (eventually_nhdsWithin_of_forall hin)
  rw [Real.dist_eq, abs_sub_comm]
  linarith

end QuantileProcess.IntegratedQuantile
