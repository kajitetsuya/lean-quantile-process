/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.IntegratedQuantileProcess
import QuantileProcess.IntegratedQuantile.EmpiricalCLT
import QuantileProcess.Core.Delta.FunctionalDelta
import QuantileProcess.Core.Weak.Shift
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Weak convergence of the integrated quantile process

For an i.i.d. sample with law `μ`, `E X₁² < ∞` and quantile `Q` continuous on `(0, 1)`, the
integrated quantile process `W_n = √n (GL_n - GL)` converges in distribution in `C([0, 1])` to
`V = -Z ∘ Q`, where `Z` is the centered Gaussian limit of `J𝔽_n` in `C(EReal, ℝ)` and `Q` carries
the endpoint convention `Q(0) = α_F`, `Q(1) = β_F` (`quantile_clt`).

The proof: almost surely every observation lies in `[α_F, β_F]` (`ae_all_inSupport`), so the
empirical cdf, replaced by `F` on a null set, lies in the domain `𝔻¹_F` of the inverse map
(`admEmpCdf`); the functional delta method applies to the inverse map with input `J𝔽_n`; and
`Z(α_F) = 0` almost surely identifies the limit.

* `InSupport F x`: `x ∈ [α_F, β_F]` in `EReal`.
* `extQuantileC F`: the extended quantile as an element of `C([0, 1], EReal)`.
* `negComp q`: the continuous linear map `f ↦ -f ∘ q`.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

/-- A random variable that is almost surely constant has variance zero. -/
theorem covariance_self_of_ae_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {c : ℝ} (hY : Y =ᵐ[P] fun _ => c) :
    cov[Y, Y; P] = 0 := by
  have hE : P[Y] = c := by
    rw [integral_congr_ae hY]
    simp
  unfold covariance
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hY] with ω h
  simp [h, hE]

/-! ### The sample lies in the support -/

/-- `x ∈ [α_F, β_F]` in `EReal`. -/
def InSupport (F : ℝ → ℝ) (x : ℝ) : Prop := lowerEnd F ≤ (x : EReal) ∧ (x : EReal) ≤ upperEnd F

theorem measurableSet_inSupport (F : ℝ → ℝ) : MeasurableSet {x : ℝ | InSupport F x} :=
  (measurableSet_le measurable_const measurable_coe_real_ereal).inter
    (measurableSet_le measurable_coe_real_ereal measurable_const)

/-- For a law with a finite first moment, almost every point lies in `[α_F, β_F]`. -/
theorem ae_inSupport {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable id μ) :
    ∀ᵐ x ∂μ, InSupport (cdf μ) x := by
  set F := cdf μ
  have hDF := (isIntegrableCDF_cdf hμ).isAdmissibleCDF_self
  -- below `α_F`
  have hlow : μ {x : ℝ | (x : EReal) < lowerEnd F} = 0 := by
    refine measure_mono_null (t := ⋃ q : {q : ℚ // ((q : ℝ) : EReal) < lowerEnd F},
      Iic (q.1 : ℝ)) ?_ (measure_iUnion_null fun q => ?_)
    · intro x hx
      obtain ⟨r, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.mp hx
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.mp h1)
      exact mem_iUnion.mpr ⟨⟨q, (EReal.coe_lt_coe_iff.mpr hq2).trans h2⟩, hq1.le⟩
    · have h0 : F q.1 = 0 := hDF.2.1 q.1 q.2
      rw [← measureReal_eq_zero_iff (measure_ne_top _ _)]
      rw [cdf_eq_real] at h0
      exact h0
  -- above `β_F`
  have hup : μ {x : ℝ | upperEnd F < (x : EReal)} = 0 := by
    refine measure_mono_null (t := ⋃ q : {q : ℚ // upperEnd F < ((q : ℝ) : EReal)},
      (Iic (q.1 : ℝ))ᶜ) ?_ (measure_iUnion_null fun q => ?_)
    · intro x hx
      obtain ⟨r, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.mp hx
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.mp h2)
      exact mem_iUnion.mpr ⟨⟨q, h1.trans (EReal.coe_lt_coe_iff.mpr hq1)⟩,
        fun h => absurd (lt_of_le_of_lt (show x ≤ (q : ℝ) from h) hq2) (lt_irrefl _)⟩
    · have h1 : F q.1 = 1 := hDF.2.2 q.1 q.2.le
      rw [prob_compl_eq_zero_iff measurableSet_Iic]
      rw [cdf_eq_real, measureReal_def, ENNReal.toReal_eq_one_iff] at h1
      exact h1
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) (measure_union_null hlow hup)
  simp only [InSupport, mem_ofPred_eq, not_and_or, not_le] at hx
  exact hx

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} {X : ℕ → Ω → ℝ}

/-- For an i.i.d. sample from a law with a finite first moment, almost surely every observation
lies in `[α_F, β_F]`. -/
theorem ae_all_inSupport (hX : IIDSample μ P X) (hμ : Integrable id μ) :
    ∀ᵐ ω ∂P, ∀ i, InSupport (cdf μ) (X i ω) := by
  have := hX.isProbabilityMeasure
  rw [ae_all_iff]
  intro i
  refine ae_of_ae_map (hX.measurable i).aemeasurable ?_
  rw [hX.map_eq_of i]
  exact ae_inSupport hμ

/-- An empirical cdf whose data lie in `[α_F, β_F]` lies in `𝔻¹_F`. -/
theorem isAdmissibleCDF_empCdf {F : ℝ → ℝ} {x : ℕ → ℝ} (hx : ∀ i, InSupport F (x i)) {n : ℕ}
    (hn : 0 < n) : IsAdmissibleCDF F (empCdf x n) :=
  ⟨isIntegrableCDF_empCdf x hn,
    fun _ ht => empCdf_eq_zero_of_lt fun i _ => EReal.coe_lt_coe_iff.mp (ht.trans_le (hx i).1),
    fun _ ht => empCdf_eq_one_of_le hn fun i _ => EReal.coe_le_coe_iff.mp ((hx i).2.trans ht)⟩

/-! ### The empirical cdf as an element of `𝔻¹_F` -/

open Classical in
/-- The empirical cdf of the first `n` data points as an element of `𝔻¹_F`, replaced by `F` when
some data point leaves `[α_F, β_F]` (and for `n = 0`). -/
noncomputable def admEmpCdf {F : ℝ → ℝ} (hF : IsIntegrableCDF F) (x : ℕ → ℝ) (n : ℕ) :
    AdmissibleCDF F :=
  if h : 0 < n ∧ ∀ i, InSupport F (x i) then ⟨empCdf x n, isAdmissibleCDF_empCdf h.2 h.1⟩
  else ⟨F, hF.isAdmissibleCDF_self⟩

theorem admEmpCdf_of_good {F : ℝ → ℝ} (hF : IsIntegrableCDF F) {x : ℕ → ℝ} {n : ℕ} (hn : 0 < n)
    (hx : ∀ i, InSupport F (x i)) :
    admEmpCdf hF x n = ⟨empCdf x n, isAdmissibleCDF_empCdf hx hn⟩ := by
  simp [admEmpCdf, hn, hx]

theorem admEmpCdf_of_bad {F : ℝ → ℝ} (hF : IsIntegrableCDF F) {x : ℕ → ℝ} {n : ℕ}
    (hx : ¬ ∀ i, InSupport F (x i)) :
    admEmpCdf hF x n = ⟨F, hF.isAdmissibleCDF_self⟩ := by
  simp [admEmpCdf, hx]

/-- For data in `[α_F, β_F]`, `JF̃_n - JF̃ = n^{-1/2} J𝔽_n`. -/
theorem primEmb_admEmpCdf {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable id μ)
    {x : ℕ → ℝ} {n : ℕ} (hn : 0 < n) (hx : ∀ i, InSupport (cdf μ) (x i)) :
    primEmb _ (admEmpCdf (isIntegrableCDF_cdf hμ) x n) =
      primEmb _ ⟨cdf μ, (isIntegrableCDF_cdf hμ).isAdmissibleCDF_self⟩ +
        (√(n : ℝ))⁻¹ • empPrim μ x n := by
  set hF := isIntegrableCDF_cdf hμ
  rw [admEmpCdf_of_good hF hn hx]
  have hDn : IsIntegrableCDF (empCdf x n) := isIntegrableCDF_empCdf x hn
  have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  have hsq : (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  ext e
  simp only [primEmb, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
  induction e using EReal.rec with
  | bot => simp
  | top =>
    rw [prim_top hDn, prim_top hF, intQuantileFn_empCdf_one hn,
      show intQuantileFn (cdf μ) 1 = genLorenz μ 1 from rfl, genLorenz_one hμ,
      empPrim_top hμ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hn1 : (n : ℝ)⁻¹ * n = 1 := inv_mul_cancel₀ (by exact_mod_cast hn.ne')
    linear_combination (∑ i ∈ Finset.range n, x i - n * ∫ y, y ∂μ) * hsq -
      (∫ y, y ∂μ) * hn1
  | coe t =>
    obtain ⟨hIn, hn'⟩ := prim_coe hDn t
    obtain ⟨hIF, hF'⟩ := prim_coe hF t
    set A := ∫ s in Iic t, empCdf x n s
    set B := ∫ s in Iic t, cdf μ s
    have hE : empPrim μ x n t = √(n : ℝ) * (A - B) := by
      rw [empPrim_eq_integral hμ]
      simp only [empProc]
      rw [integral_const_mul, integral_sub hIn hIF]
    simp only [modCdf] at hn' hF'
    rw [hn', hF', hE, integral_sub hIn (integrableOn_Iic_indicator t 0),
      integral_sub hIF (integrableOn_Iic_indicator t 0)]
    have h1 : (√(n : ℝ))⁻¹ * √(n : ℝ) = 1 := inv_mul_cancel₀ hs
    linear_combination -(A - B) * h1

/-- For data in `[α_F, β_F]`, the inverse map at the empirical cdf is the integrated empirical
quantile. -/
theorem invMap_admEmpCdf {F : ℝ → ℝ} (hF : IsIntegrableCDF F) {x : ℕ → ℝ} {n : ℕ} (hn : 0 < n)
    (hx : ∀ i, InSupport F (x i)) :
    invMap F (admEmpCdf hF x n) = empIntQuantileC x n := by
  rw [admEmpCdf_of_good hF hn hx]
  ext u
  rw [invMap, intQuantileFnC_apply (isIntegrableCDF_empCdf x hn), empIntQuantileC_apply]

/-! ### The limit map -/

open Classical in
/-- The quantile `Q : [0, 1] → EReal` with the endpoint convention `Q(0) = α_F`, `Q(1) = β_F`,
as a continuous map; defined when it is continuous (in particular when `Q` is continuous on
`(0, 1)`, `extQuantileC_apply`), and constant `⊥` otherwise. -/
noncomputable def extQuantileC (F : ℝ → ℝ) : C(unitInterval, EReal) :=
  if hc : ContinuousOn (extQuantile F) (Icc 0 1) then ⟨fun u => extQuantile F u, hc.domRestrict⟩
  else ContinuousMap.const _ ⊥

theorem extQuantileC_apply {F : ℝ → ℝ} (hF : IsCDF F) (hQ : ContinuousOn (quantileFn F) (Ioo 0 1))
    (u : unitInterval) : extQuantileC F u = extQuantile F u := by
  rw [extQuantileC, dite_eq_left (hF.continuousOn_extQuantile hQ)]
  rfl

/-- `f ↦ -f ∘ q`, the map taking the limit `Z` of `J𝔽_n` to `V = -Z ∘ Q`. -/
noncomputable def negComp (q : C(unitInterval, EReal)) : C(EReal, ℝ) →L[ℝ] C(unitInterval, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f => -(f.comp q)
      map_add' := fun f g => by ext u; simp; ring
      map_smul' := fun c f => by ext u; simp }
    1 fun f => (ContinuousMap.norm_le _ (by positivity)).mpr fun u => by
      simpa using f.norm_coe_le_norm (q u)

@[simp] theorem negComp_apply (q : C(unitInterval, EReal)) (f : C(EReal, ℝ)) (u : unitInterval) :
    negComp q f u = -f (q u) := rfl

/-! ### The theorem -/

/-- **Weak convergence of the integrated quantile process.** For an i.i.d. sample with law `μ`,
`E X₁² < ∞` and `Q` continuous on `(0, 1)`: with `Z ~ ν` the centered Gaussian limit of `J𝔽_n` in
`C(EReal, ℝ)`, `W_n = √n (GL_n - GL) → V = -Z ∘ Q` in distribution in `C([0, 1])`; `V` is centered
Gaussian with `Cov(V(u), V(v)) = Cov(h_{Q(u)}(X₁), h_{Q(v)}(X₁))`. Every `W_n` vanishes at `0`
and `C₀([0, 1])` is closed, so the limit is concentrated on `C₀([0, 1])` (portmanteau) and this is
convergence in `C₀([0, 1])`. -/
theorem quantile_clt
    (hX : IIDSample μ P X) (hX₀ : Integrable (X 0) P) (hX2 : MemLp (X 0) 2 P)
    (hQ : ContinuousOn (quantileFn (cdf μ)) (Ioo 0 1)) :
    ∃ ν : Measure C(EReal, ℝ), ∃ _ : IsGaussian ν,
      (∀ x, ∫ f, f x ∂ν = 0) ∧
      (∀ x y, ∫ f, f x * f y ∂ν = cov[fun ω => hIdx x (X 0 ω), fun ω => hIdx y (X 0 ω); P]) ∧
      TendstoInDistribution (fun n ω => empPrim μ (fun i => X i ω) n) atTop id
        (fun _ => P) ν ∧
      TendstoInDistribution (fun n ω => iqProcC μ (fun i => X i ω) n) atTop
        (negComp (extQuantileC (cdf μ))) (fun _ => P) ν ∧
      IsGaussian (ν.map (negComp (extQuantileC (cdf μ)))) ∧
      (∀ u, ∫ g, g u ∂(ν.map (negComp (extQuantileC (cdf μ)))) = 0) ∧
      (∀ u v, ∫ g, g u * g v ∂(ν.map (negComp (extQuantileC (cdf μ)))) =
        cov[fun ω => hIdx (extQuantile (cdf μ) u) (X 0 ω),
          fun ω => hIdx (extQuantile (cdf μ) v) (X 0 ω); P]) := by
  classical
  have := hX.isProbabilityMeasure
  have hμ : Integrable id μ := by
    rw [← hX.map_eq]
    exact (integrable_map_measure aestronglyMeasurable_id (hX.measurable 0).aemeasurable).mpr hX₀
  set F := cdf μ with hFdef
  set hF : IsIntegrableCDF F := isIntegrableCDF_cdf hμ
  set s₀ : AdmissibleCDF F := ⟨F, hF.isAdmissibleCDF_self⟩
  set q := extQuantileC F
  obtain ⟨ν, hG, hmean, hcov, -, hconv⟩ :=
    tendstoInDistribution_of_memLp_two hX hX₀ hX2
  have hgood := ae_all_inSupport hX hμ
  have hGood : MeasurableSet {ω | ∀ i, InSupport F (X i ω)} := by
    have : {ω | ∀ i, InSupport F (X i ω)} = ⋂ i, X i ⁻¹' {x | InSupport F x} := by
      ext ω
      simp
    rw [this]
    exact MeasurableSet.iInter fun i => hX.measurable i (measurableSet_inSupport F)
  -- the delta method along `n + 1`
  set T : ℕ → Ω → AdmissibleCDF F := fun n ω => admEmpCdf hF (fun i => X i ω) (n + 1)
  set r : ℕ → ℝ := fun n => √((n + 1 : ℕ) : ℝ)
  have hr : ∀ n, 0 < r n := fun n => Real.sqrt_pos.mpr (by positivity)
  have hrlim : Tendsto r atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hι : ∀ n, (fun ω => primEmb F (T n ω)) = fun ω =>
      if ω ∈ {ω | ∀ i, InSupport F (X i ω)} then
        primEmb F s₀ + (√((n + 1 : ℕ) : ℝ))⁻¹ • empPrim μ (fun i => X i ω) (n + 1)
      else primEmb F s₀ := fun n => funext fun ω => by
    by_cases hω : ∀ i, InSupport F (X i ω)
    · rw [ite_eq_left (show ω ∈ {ω | ∀ i, InSupport F (X i ω)} from hω)]
      exact primEmb_admEmpCdf hμ (Nat.succ_pos n) hω
    · rw [ite_eq_right (show ω ∉ {ω | ∀ i, InSupport F (X i ω)} from hω)]
      simp only [T, admEmpCdf_of_bad hF hω]
      rfl
  have hφ : ∀ n, (fun ω => invMap F (T n ω)) = fun ω =>
      if ω ∈ {ω | ∀ i, InSupport F (X i ω)} then empIntQuantileC (fun i => X i ω) (n + 1)
      else invMap F s₀ := fun n => funext fun ω => by
    by_cases hω : ∀ i, InSupport F (X i ω)
    · rw [ite_eq_left (show ω ∈ {ω | ∀ i, InSupport F (X i ω)} from hω)]
      exact invMap_admEmpCdf hF (Nat.succ_pos n) hω
    · rw [ite_eq_right (show ω ∉ {ω | ∀ i, InSupport F (X i ω)} from hω)]
      simp only [T, admEmpCdf_of_bad hF hω]
      rfl
  have hmι : ∀ n, Measurable fun ω => primEmb F (T n ω) := fun n => by
    rw [hι n]
    refine Measurable.ite hGood ?_ measurable_const
    exact (continuous_const.add (continuous_const_smul _)).measurable.comp
      (measurable_empPrim hX.measurable μ (n + 1))
  have hmφ : ∀ n, Measurable fun ω => invMap F (T n ω) := fun n => by
    rw [hφ n]
    exact Measurable.ite hGood ((continuous_empIntQuantileC _).measurable.comp
      (measurable_pi_iff.mpr hX.measurable)) measurable_const
  have hin : TendstoInDistribution (fun n ω => r n • (primEmb F (T n ω) - primEmb F s₀))
      atTop id (fun _ => P) ν := by
    refine TendstoInDistribution.congr (fun n => ?_) EventuallyEq.rfl (QuantileProcess.Core.TendstoInDistribution.shift hconv)
    filter_upwards [hgood] with ω hω
    have h : primEmb F (T n ω) = primEmb F s₀ +
        (√((n + 1 : ℕ) : ℝ))⁻¹ • empPrim μ (fun i => X i ω) (n + 1) :=
      primEmb_admEmpCdf hμ (Nat.succ_pos n) hω
    show empPrim μ (fun i => X i ω) (n + 1) = r n • (primEmb F (T n ω) - primEmb F s₀)
    rw [h, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ (hr n).ne', one_smul]
  have hout := functionalDeltaMethod (primEmb F) (invMap F) s₀ (invDeriv F)
    (primEmb_injective F) (hadamardDiffAt_inverse hF hQ) P T r hr hrlim hmι hmφ ν id hin
  -- `Z(α_F) = 0` almost surely
  have hα : ∀ᵐ f ∂ν, f (lowerEnd F) = 0 := by
    set a := (lowerEnd F).toReal
    have hconst : (fun ω => hIdx (lowerEnd F) (X 0 ω)) =ᵐ[P]
        fun _ => hIdx (lowerEnd F) a := by
      by_cases hb : lowerEnd F = ⊥
      · exact Eventually.of_forall fun ω => by simp [hb]
      have ha : lowerEnd F = (a : EReal) := (EReal.coe_toReal hF.1.lowerEnd_ne_top hb).symm
      filter_upwards [hgood] with ω hω
      have hle : a ≤ X 0 ω := by
        have := (hω 0).1
        rw [ha] at this
        exact EReal.coe_le_coe_iff.mp this
      show hIdx (lowerEnd F) (X 0 ω) = hIdx (lowerEnd F) a
      rw [ha, hIdx_coe_eq, hIdx_coe_eq, max_eq_right (sub_nonpos.mpr hle), sub_self, max_self]
    have h0 : ∫ f, f (lowerEnd F) * f (lowerEnd F) ∂ν = 0 := by
      rw [hcov]
      exact covariance_self_of_ae_const hconst
    have h2 : MemLp (fun f : C(EReal, ℝ) => f (lowerEnd F)) 2 ν :=
      IsGaussian.memLp_dual ν (ContinuousMap.evalCLM ℝ (lowerEnd F)) 2 (by norm_num)
    have hae := (integral_eq_zero_iff_of_nonneg (f := fun f : C(EReal, ℝ) =>
      f (lowerEnd F) * f (lowerEnd F)) (fun f => mul_self_nonneg _)
      (h2.integrable_mul h2)).mp h0
    filter_upwards [hae] with f hf
    exact mul_self_eq_zero.mp hf
  have hlim : (invDeriv F ∘ id) =ᵐ[ν] negComp q := by
    filter_upwards [hα] with f hf
    ext u
    show invDeriv F f u = -f (q u)
    rw [invDeriv_apply hF.1 hQ, extQuantileC_apply hF.1 hQ]
    simp only [invDerivFun, hf, zero_sub]
  have hout' : TendstoInDistribution (fun n ω => iqProcC μ (fun i => X i ω) (n + 1)) atTop
      (negComp q) (fun _ => P) ν := by
    refine TendstoInDistribution.congr (fun n => ?_) hlim hout
    filter_upwards [hgood] with ω hω
    have h : invMap F (T n ω) = empIntQuantileC (fun i => X i ω) (n + 1) :=
      invMap_admEmpCdf hF (Nat.succ_pos n) hω
    show r n • (invMap F (T n ω) - invMap F s₀) = iqProcC μ (fun i => X i ω) (n + 1)
    rw [h]
    rfl
  have hfinal : TendstoInDistribution (fun n ω => iqProcC μ (fun i => X i ω) n) atTop
      (negComp q) (fun _ => P) ν :=
    QuantileProcess.Core.TendstoInDistribution.of_shift (measurable_iqProcC hX.measurable μ 0).aemeasurable hout'
  refine ⟨ν, hG, hmean, hcov, hconv, hfinal, inferInstance, fun u => ?_, fun u v => ?_⟩
  · rw [integral_map (negComp q).continuous.aemeasurable
      (continuous_eval_const u).aestronglyMeasurable]
    simp only [negComp_apply, integral_neg, hmean, neg_zero]
  · rw [integral_map (f := fun g : C(unitInterval, ℝ) => g u * g v)
      (negComp q).continuous.aemeasurable
      ((continuous_eval_const u).mul (continuous_eval_const v)).aestronglyMeasurable]
    simp only [negComp_apply, neg_mul_neg, q, extQuantileC_apply hF.1 hQ]
    exact hcov _ _

end QuantileProcess.IntegratedQuantile
