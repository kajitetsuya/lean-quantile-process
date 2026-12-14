/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.BootstrapGC
import QuantileProcess.IntegratedQuantile.BootstrapMovingBase
import QuantileProcess.IntegratedQuantile.UniformExact
import QuantileProcess.Core.Delta.ConditionalDelta
import QuantileProcess.Core.Bootstrap.Defs
import QuantileProcess.External.BanachBootstrap
import QuantileProcess.External.Discharge.BanachBootstrap

/-!
# The bootstrap in the uniform norm

`J_u𝓠_n^* = √n (J_u Q_n^* - J_u Q_n)` for the resample `I` (`bootIqProcC x n I`), an element of
`C([0, 1])` vanishing at `0`.

`bootstrap_uniform`: if `E X₁² < ∞` and `Q` is continuous on `(0, 1)` (`F` may have atoms), then
`J_u𝓠_n^*` is a Borel random element of `C₀([0, 1])` for each resample, and the conditional laws
of `J_u𝓠_n^*` converge almost surely in `d_BL` to the law of the limit `V = -Z ∘ Q` of `J_u𝓠_n`.
The proof uses `quantile_clt` (through `DonskerVCContinuous`, proved as
`External.donskerVCContinuous`) for the limit, `BanachBootstrap` (proved as
`External.banachBootstrap`), and the conditional delta method (`condDeltaMethodAS`).

Proof.
* The input: `J(F̃_n^* - F̃_n) = -n⁻¹ ∑_j (h_·(X_{I_j}) - h_·(X_j))`, so with
  `ψ(z) = -(h_·(z) - E h_·(X₁)) ∈ C(EReal, ℝ)` (1-Lipschitz in `z`, `‖ψ(z)‖ ≤ |z| + E|X₁|`),
  `√n J(F̃_n^* - F̃_n) = n^{-1/2} ∑_j (ψ(X_{I_j}) - ψ(X_j))` and `n^{-1/2} ∑_i ψ(X_i) = J𝓕_n ⇝ Z`;
  `BanachBootstrap` with `B = C(EReal, ℝ)` gives display (3.10.9) of van der Vaart and Wellner
  (2023) almost surely.
* `J F̃_n → J F̃` almost surely (`ae_tendsto_primEmb_admEmpCdf`), and the inverse map satisfies
  display (3.10.12) (`uniformHadamardDiffAt_inverse`).
* `condDeltaMethodAS` with `S = 𝔻¹_F`, `ι = primEmb`, `φ = invMap` gives the conditional laws of
  `√n (J_u Q_n^* - J_u Q_n)` converging to the law of `invDeriv F Z = Z(α_F) - Z ∘ Q`, which is
  the law of `V` since `Z(α_F) = 0` almost surely.
* On the null event where some observation leaves `[α_F, β_F]` the empirical cdfs are replaced by
  `F` (`admEmpCdf`, `bootAdmEmpCdf`); this changes no conditional law almost surely.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core

/-- `J_u𝓠_n^* = √n (J_u Q_n^* - J_u Q_n)` for the resample `I`. -/
noncomputable def bootIqProcC (x : ℕ → ℝ) (n : ℕ) (I : Fin n → Fin n) : C(unitInterval, ℝ) :=
  √(n : ℝ) • (empIntQuantileC (resample x n I) n - empIntQuantileC x n)

theorem resample_coe (x : ℕ → ℝ) {n : ℕ} (I : Fin n → Fin n) (j : Fin n) :
    resample x n I j = x (I j) := by
  simp [resample]

theorem continuous_resample (n : ℕ) (I : Fin n → Fin n) :
    Continuous fun x : ℕ → ℝ => resample x n I := by
  refine continuous_pi fun j => ?_
  by_cases h : j < n
  · simp only [resample, dite_eq_left h]
    exact continuous_apply _
  · simp only [resample, dite_eq_right h]
    exact continuous_const

theorem bootIqProcC_zero (x : ℕ → ℝ) (n : ℕ) (I : Fin n → Fin n) :
    bootIqProcC x n I 0 = 0 := by
  simp [bootIqProcC, intQuantileFn]

theorem continuous_bootIqProcC (n : ℕ) (I : Fin n → Fin n) :
    Continuous fun x : ℕ → ℝ => bootIqProcC x n I :=
  (((continuous_empIntQuantileC n).comp (continuous_resample n I)).sub
    (continuous_empIntQuantileC n)).const_smul (√(n : ℝ))

theorem measurable_bootIqProcC (n : ℕ) (I : Fin n → Fin n) :
    Measurable fun x : ℕ → ℝ => bootIqProcC x n I :=
  (continuous_bootIqProcC n I).measurable

/-- `JG̃ = -n⁻¹ ∑_{i<n} h_·(y_i)` for the empirical cdf `G` of `y_0, …, y_{n-1}`. -/
theorem prim_empCdf (y : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    prim (empCdf y n) = -((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, hC (y i)) := by
  have hD := isIntegrableCDF_empCdf y hn
  ext x
  simp only [ContinuousMap.neg_apply, ContinuousMap.smul_apply, ContinuousMap.coe_sum,
    Finset.sum_apply, hC_apply, smul_eq_mul]
  induction x using EReal.rec with
  | bot => simp
  | top =>
    rw [prim_top hD, intQuantileFn_empCdf_one hn]
    simp
  | coe x =>
    rw [(prim_coe hD x).2]
    simp only [modCdf]
    have hfun : (fun t => empCdf y n t - if 0 ≤ t then (1 : ℝ) else 0) = fun t =>
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          ((if y i ≤ t then (1 : ℝ) else 0) - if 0 ≤ t then (1 : ℝ) else 0) := by
      funext t
      have hn' : (n : ℝ)⁻¹ * n = 1 := inv_mul_cancel₀ (by exact_mod_cast hn.ne')
      rw [empCdf, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_sub, ← mul_assoc, hn', one_mul]
    rw [hfun, integral_const_mul, integral_finsetSum (f := fun i t =>
      (if y i ≤ t then (1 : ℝ) else 0) - if 0 ≤ t then (1 : ℝ) else 0) _ fun i _ =>
      (integrableOn_Iic_indicator x (y i)).sub (integrableOn_Iic_indicator x 0)]
    simp_rw [integral_sub (integrableOn_Iic_indicator x _) (integrableOn_Iic_indicator x 0),
      integral_Iic_indicator, hIdx_coe_eq]
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sub_zero]
    ring

/-- An empirical cdf whose first `n` data points lie in `[α_F, β_F]` lies in `𝔻¹_F`. -/
theorem isAdmissibleCDF_empCdf_of_lt {F : ℝ → ℝ} {y : ℕ → ℝ} {n : ℕ} (hn : 0 < n)
    (hy : ∀ i < n, InSupport F (y i)) : IsAdmissibleCDF F (empCdf y n) :=
  ⟨isIntegrableCDF_empCdf y hn,
    fun _t ht => empCdf_eq_zero_of_lt fun i hi =>
      EReal.coe_lt_coe_iff.mp (ht.trans_le (hy i hi).1),
    fun _t ht => empCdf_eq_one_of_le hn fun i hi =>
      EReal.coe_le_coe_iff.mp ((hy i hi).2.trans ht)⟩

theorem inSupport_resample {F : ℝ → ℝ} {x : ℕ → ℝ} (hx : ∀ i, InSupport F (x i)) {n : ℕ}
    (I : Fin n → Fin n) : ∀ i < n, InSupport F (resample x n I i) := fun i hi => by
  simp only [resample, dite_eq_left hi]
  exact hx _

open Classical in
/-- The empirical cdf of the resample as an element of `𝔻¹_F`, replaced by `F` when some data
point leaves `[α_F, β_F]` (and for `n = 0`), as for `admEmpCdf`. -/
noncomputable def bootAdmEmpCdf {F : ℝ → ℝ} (hF : IsIntegrableCDF F) (x : ℕ → ℝ) (n : ℕ)
    (I : Fin n → Fin n) : AdmissibleCDF F :=
  if h : 0 < n ∧ ∀ i, InSupport F (x i) then
    ⟨empCdf (resample x n I) n, isAdmissibleCDF_empCdf_of_lt h.1 (inSupport_resample h.2 I)⟩
  else ⟨F, hF.isAdmissibleCDF_self⟩

theorem bootAdmEmpCdf_of_good {F : ℝ → ℝ} (hF : IsIntegrableCDF F) {x : ℕ → ℝ} {n : ℕ}
    {I : Fin n → Fin n} (h : 0 < n ∧ ∀ i, InSupport F (x i)) :
    bootAdmEmpCdf hF x n I = ⟨empCdf (resample x n I) n,
      isAdmissibleCDF_empCdf_of_lt h.1 (inSupport_resample h.2 I)⟩ := by
  simp only [bootAdmEmpCdf, dite_eq_left h]

theorem bootAdmEmpCdf_of_not {F : ℝ → ℝ} (hF : IsIntegrableCDF F) {x : ℕ → ℝ} {n : ℕ}
    {I : Fin n → Fin n} (h : ¬ (0 < n ∧ ∀ i, InSupport F (x i))) :
    bootAdmEmpCdf hF x n I = ⟨F, hF.isAdmissibleCDF_self⟩ := by
  simp only [bootAdmEmpCdf, dite_eq_right h]

theorem admEmpCdf_of_not {F : ℝ → ℝ} (hF : IsIntegrableCDF F) {x : ℕ → ℝ} {n : ℕ}
    (h : ¬ (0 < n ∧ ∀ i, InSupport F (x i))) :
    admEmpCdf hF x n = ⟨F, hF.isAdmissibleCDF_self⟩ := by
  simp only [admEmpCdf, dite_eq_right h]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} {X : ℕ → Ω → ℝ}

/-- **The bootstrap in the uniform norm**: under `E X₁² < ∞` and continuity of `Q` on `(0, 1)`,
the conditional laws of `J_u𝓠_n^*` converge almost surely in `d_BL` to the Gaussian limit of
`J_u𝓠_n`. -/
theorem bootstrap_uniform
 (hX : IIDSample μ P X) (hX₀ : Integrable (X 0) P)
    (hX2 : MemLp (X 0) 2 P) (hQ : ContinuousOn (quantileFn (cdf μ)) (Ioo 0 1)) :
    ∃ ν : Measure C(unitInterval, ℝ), ∃ _ : IsGaussian ν,
      TendstoInDistribution (fun n ω => iqProcC μ (fun i => X i ω) n) atTop id (fun _ => P) ν ∧
      ∀ᵐ ω ∂P, Tendsto (fun n => dBL (bootLaw n (bootIqProcC (fun i => X i ω) n)) ν) atTop
        (𝓝 0) := by
  classical
  have := hX.isProbabilityMeasure
  have hμ : Integrable id μ := by
    rw [← hX.map_eq]
    exact (integrable_map_measure aestronglyMeasurable_id (hX.measurable 0).aemeasurable).mpr hX₀
  have hXm := hX.measurable
  set F := cdf μ with hFdef
  set hF : IsIntegrableCDF F := isIntegrableCDF_cdf hμ
  set s₀ : AdmissibleCDF F := ⟨F, hF.isAdmissibleCDF_self⟩
  set q := extQuantileC F
  obtain ⟨νZ, hG, -, hcov, hemp, hqp, hGV, -, -⟩ := quantile_clt hX hX₀ hX2 hQ
  have hgood := ae_all_inSupport hX hμ
  -- `Z(α_F) = 0` almost surely, so `φ'(Z) = -Z ∘ Q` almost surely
  have hα : ∀ᵐ f ∂νZ, f (lowerEnd F) = 0 := by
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
    have h0 : ∫ f, f (lowerEnd F) * f (lowerEnd F) ∂νZ = 0 := by
      rw [hcov]
      exact covariance_self_of_ae_const hconst
    have h2 : MemLp (fun f : C(EReal, ℝ) => f (lowerEnd F)) 2 νZ :=
      IsGaussian.memLp_dual νZ (ContinuousMap.evalCLM ℝ (lowerEnd F)) 2 (by norm_num)
    have hae := (integral_eq_zero_iff_of_nonneg (f := fun f : C(EReal, ℝ) =>
      f (lowerEnd F) * f (lowerEnd F)) (fun f => mul_self_nonneg _)
      (h2.integrable_mul h2)).mp h0
    filter_upwards [hae] with f hf
    exact mul_self_eq_zero.mp hf
  have hlim : νZ.map (invDeriv F) = νZ.map (negComp q) := by
    refine Measure.map_congr ?_
    filter_upwards [hα] with f hf
    ext u
    rw [invDeriv_apply hF.1 hQ]
    show invDerivFun F f u = -f (q u)
    simp only [invDerivFun, hf, zero_sub, q, extQuantileC_apply hF.1 hQ]
  refine ⟨νZ.map (negComp q), hGV, Core.tendstoInDistribution_map_id hqp, ?_⟩
  rw [← hlim]
  -- the good event
  have hGood : MeasurableSet {ω | ∀ i, InSupport F (X i ω)} := by
    have : {ω | ∀ i, InSupport F (X i ω)} = ⋂ i, X i ⁻¹' {x | InSupport F x} := by
      ext ω
      simp
    rw [this]
    exact MeasurableSet.iInter fun i => hXm i (measurableSet_inSupport F)
  have hGn : ∀ n, MeasurableSet {ω | 0 < n ∧ ∀ i, InSupport F (X i ω)} := fun n =>
    (MeasurableSet.const (0 < n)).inter hGood
  have hdat : Measurable fun ω => (fun i => X i ω) := measurable_pi_iff.mpr hXm
  have hres : ∀ n (I : Fin n → Fin n), Measurable fun ω => resample (fun i => X i ω) n I :=
    fun n I => (continuous_resample n I).measurable.comp hdat
  set Φ : ℕ → (ℕ → ℝ) → C(EReal, ℝ) :=
    fun n y => -((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, hC (y i)) with hΦdef
  have hΦ : ∀ n, Continuous (Φ n) := fun n => by
    have h : Continuous fun y : ℕ → ℝ => ∑ i ∈ Finset.range n, hC (y i) :=
      continuous_finsetSum _ fun i _ => continuous_hC.comp (continuous_apply i)
    exact (h.const_smul ((n : ℝ)⁻¹)).neg
  -- `ι` and `φ` at the sample and at the resample
  have hιT : ∀ n ω, primEmb F (admEmpCdf hF (fun i => X i ω) n) =
      if ω ∈ {ω | 0 < n ∧ ∀ i, InSupport F (X i ω)} then Φ n (fun i => X i ω)
      else primEmb F s₀ := fun n ω => by
    by_cases h : 0 < n ∧ ∀ i, InSupport F (X i ω)
    · rw [ite_eq_left (show ω ∈ {ω | 0 < n ∧ ∀ i, InSupport F (X i ω)} from h),
        admEmpCdf_of_good hF h.1 h.2]
      exact prim_empCdf _ h.1
    · rw [ite_eq_right (show ω ∉ {ω | 0 < n ∧ ∀ i, InSupport F (X i ω)} from h),
        admEmpCdf_of_not hF h]
  have hιTb : ∀ n ω (I : Fin n → Fin n), primEmb F (bootAdmEmpCdf hF (fun i => X i ω) n I) =
      if ω ∈ {ω | 0 < n ∧ ∀ i, InSupport F (X i ω)} then Φ n (resample (fun i => X i ω) n I)
      else primEmb F s₀ := fun n ω I => by
    by_cases h : 0 < n ∧ ∀ i, InSupport F (X i ω)
    · rw [ite_eq_left (show ω ∈ {ω | 0 < n ∧ ∀ i, InSupport F (X i ω)} from h),
        bootAdmEmpCdf_of_good hF h]
      exact prim_empCdf _ h.1
    · rw [ite_eq_right (show ω ∉ {ω | 0 < n ∧ ∀ i, InSupport F (X i ω)} from h),
        bootAdmEmpCdf_of_not hF h]
  have hφT : ∀ n ω, invMap F (admEmpCdf hF (fun i => X i ω) n) =
      if ω ∈ {ω | 0 < n ∧ ∀ i, InSupport F (X i ω)} then empIntQuantileC (fun i => X i ω) n
      else invMap F s₀ := fun n ω => by
    by_cases h : 0 < n ∧ ∀ i, InSupport F (X i ω)
    · rw [ite_eq_left (show ω ∈ {ω | 0 < n ∧ ∀ i, InSupport F (X i ω)} from h)]
      exact invMap_admEmpCdf hF h.1 h.2
    · rw [ite_eq_right (show ω ∉ {ω | 0 < n ∧ ∀ i, InSupport F (X i ω)} from h),
        admEmpCdf_of_not hF h]
  have hφTb : ∀ n ω (I : Fin n → Fin n), invMap F (bootAdmEmpCdf hF (fun i => X i ω) n I) =
      if ω ∈ {ω | 0 < n ∧ ∀ i, InSupport F (X i ω)} then
        empIntQuantileC (resample (fun i => X i ω) n I) n
      else invMap F s₀ := fun n ω I => by
    by_cases h : 0 < n ∧ ∀ i, InSupport F (X i ω)
    · rw [ite_eq_left (show ω ∈ {ω | 0 < n ∧ ∀ i, InSupport F (X i ω)} from h),
        bootAdmEmpCdf_of_good hF h]
      ext u
      rw [invMap, intQuantileFnC_apply (isIntegrableCDF_empCdf _ h.1), empIntQuantileC_apply]
    · rw [ite_eq_right (show ω ∉ {ω | 0 < n ∧ ∀ i, InSupport F (X i ω)} from h),
        bootAdmEmpCdf_of_not hF h]
  have hmιT : ∀ n, Measurable fun ω => primEmb F (admEmpCdf hF (fun i => X i ω) n) := fun n => by
    simp_rw [hιT n]
    exact Measurable.ite (hGn n) ((hΦ n).measurable.comp hdat) measurable_const
  have hmιTb : ∀ n (I : Fin n → Fin n), Measurable fun ω => primEmb F (bootAdmEmpCdf hF (fun i => X i ω) n I) :=
    fun n I => by
      simp_rw [hιTb n _ I]
      exact Measurable.ite (hGn n) ((hΦ n).measurable.comp (hres n I)) measurable_const
  have hmφT : ∀ n, Measurable fun ω => invMap F (admEmpCdf hF (fun i => X i ω) n) := fun n => by
    simp_rw [hφT n]
    exact Measurable.ite (hGn n) ((continuous_empIntQuantileC n).measurable.comp hdat)
      measurable_const
  have hmφTb : ∀ n (I : Fin n → Fin n), Measurable fun ω => invMap F (bootAdmEmpCdf hF (fun i => X i ω) n I) :=
    fun n I => by
      simp_rw [hφTb n _ I]
      exact Measurable.ite (hGn n) ((continuous_empIntQuantileC n).measurable.comp (hres n I))
        measurable_const
  -- the input: `√n (J F̃_n - J F̃) = J𝓕_n` on the good event
  have hin : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
      (primEmb F (admEmpCdf hF (fun i => X i ω) n) - primEmb F s₀)) atTop id (fun _ => P) νZ := by
    refine TendstoInDistribution.congr (fun n => ?_) EventuallyEq.rfl hemp
    filter_upwards [hgood] with ω hω
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [empPrim]
    · have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
      show empPrim μ (fun i => X i ω) n = √(n : ℝ) • (primEmb F (admEmpCdf hF (fun i => X i ω) n) - primEmb F s₀)
      rw [primEmb_admEmpCdf hμ hn hω, add_sub_cancel_left, smul_smul,
        mul_inv_cancel₀ hs, one_smul]
  -- the input bootstrap
  set m := meanC μ with hmdef
  set ψ : ℝ → C(EReal, ℝ) := fun z => -(hC z - m) with hψdef
  have hψc : Continuous ψ := (continuous_hC.sub continuous_const).neg
  have hnorm_hC : ∀ z, ‖hC z‖ ≤ |z| := fun z =>
    (ContinuousMap.norm_le _ (abs_nonneg z)).mpr fun x => by
      rw [hC_apply, Real.norm_eq_abs]
      exact abs_hIdx_le x z
  have hψL2 : MemLp (fun ω => ψ (X 0 ω)) 2 P := by
    refine MemLp.of_le (hX2.norm.add (memLp_const ‖m‖))
      (hψc.measurable.comp (hXm 0)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    have h1 : ‖ψ (X 0 ω)‖ ≤ ‖X 0 ω‖ + ‖m‖ := by
      rw [hψdef, norm_neg]
      refine (norm_sub_le _ _).trans ?_
      rw [Real.norm_eq_abs]
      linarith [hnorm_hC (X 0 ω)]
    refine h1.trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    exact (Real.norm_of_nonneg (add_nonneg (norm_nonneg (X 0 ω)) (norm_nonneg m))).symm
  have hψ0 : ∫ ω, ψ (X 0 ω) ∂P = 0 := by
    have hint : Integrable (fun ω => ψ (X 0 ω)) P := hψL2.integrable (by norm_num)
    ext x
    have hcomm := (ContinuousMap.evalCLM ℝ x).integral_comp_comm hint
    have hix : Integrable (fun ω => hIdx x (X 0 ω)) P :=
      hX₀.abs.mono' ((continuous_hIdx_right x).measurable.comp (hXm 0)).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs]
          exact abs_hIdx_le x _)
    change (ContinuousMap.evalCLM ℝ x) (∫ ω, ψ (X 0 ω) ∂P) = 0
    rw [← hcomm]
    have hm : m x = ∫ ω, hIdx x (X 0 ω) ∂P := by
      rw [hmdef, ← hX.map_eq]
      exact meanC_map hX₀ (hXm 0) x
    simp only [ContinuousMap.evalCLM_apply, hψdef, ContinuousMap.neg_apply,
      ContinuousMap.sub_apply, hC_apply, hm]
    rw [integral_neg, integral_sub hix (integrable_const _), integral_const]
    simp
  have hsum : (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, ψ (X i ω)) =
      fun n ω => empPrim μ (fun i => X i ω) n := by
    funext n ω
    simp only [empPrim, hψdef, Finset.sum_neg_distrib, smul_neg]
    rfl
  have hBB' := External.banachBootstrap P μ X hX ψ hψc.measurable hψL2 hψ0 νZ (hsum ▸ hemp)
  have hboot : ∀ᵐ ω ∂P, Tendsto (fun (n : ℕ) => dBL (unifLaw fun I : Fin n → Fin n =>
      √(n : ℝ) • (primEmb F (bootAdmEmpCdf hF (fun i => X i ω) n I) - primEmb F (admEmpCdf hF (fun i => X i ω) n))) νZ)
      atTop (𝓝 0) := by
    filter_upwards [hBB', hgood] with ω h hω
    refine h.congr fun n => ?_
    congr 2
    funext I
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hgn : ω ∈ {ω | 0 < n ∧ ∀ i, InSupport F (X i ω)} := ⟨hn, hω⟩
      rw [hιTb, hιT, ite_eq_left hgn, ite_eq_left hgn]
      have hs : √(n : ℝ) * (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ := by
        have hsq : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
        have hs0 : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
        calc √(n : ℝ) * (n : ℝ)⁻¹ = √(n : ℝ) * (√(n : ℝ) * √(n : ℝ))⁻¹ := by rw [hsq]
          _ = (√(n : ℝ))⁻¹ := by rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hs0, one_mul]
      have hA : ∑ i ∈ Finset.range n, hC (resample (fun i => X i ω) n I i) =
          ∑ j : Fin n, hC (X (I j) ω) := by
        rw [Finset.sum_range]
        exact Finset.sum_congr rfl fun j _ => by rw [resample_coe]
      have hB : ∑ i ∈ Finset.range n, hC (X i ω) = ∑ j : Fin n, hC (X j ω) :=
        Finset.sum_range _
      have hC' : ∑ j : Fin n, (ψ (X (I j) ω) - ψ (X j ω)) =
          ∑ j : Fin n, hC (X j ω) - ∑ j : Fin n, hC (X (I j) ω) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hψdef]
        abel
      simp only [hΦdef]
      rw [hA, hB, hC', ← hs]
      module
  -- the conditional delta method
  have : ∀ n, Nonempty (Fin n → Fin n) := fun n => ⟨id⟩
  have hCD' := condDeltaMethodAS (primEmb F) (invMap F) s₀ (invDeriv F) (primEmb_injective F)
    (uniformHadamardDiffAt_inverse hF hQ) P (fun n => Fin n → Fin n)
    (fun n ω => admEmpCdf hF (fun i => X i ω) n)
    (fun n ω I => bootAdmEmpCdf hF (fun i => X i ω) n I) hmιT hmιTb hmφTb hmφT νZ hin (ae_tendsto_primEmb_admEmpCdf hX hμ) hboot
  filter_upwards [hCD', hgood] with ω h hω
  refine h.congr fun n => ?_
  congr 2
  funext I
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [bootIqProcC]
  · have hgn : ω ∈ {ω | 0 < n ∧ ∀ i, InSupport F (X i ω)} := ⟨hn, hω⟩
    rw [hφTb, hφT, ite_eq_left hgn, ite_eq_left hgn]
    rfl

end QuantileProcess.IntegratedQuantile
