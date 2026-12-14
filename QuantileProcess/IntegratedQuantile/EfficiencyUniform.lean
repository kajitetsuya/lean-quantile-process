/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.EfficiencyAL

/-!
# Efficiency in the uniform norm

Assume `E X₁² < ∞` and that `Q` is continuous on `(0, 1)`. Then `GL_n = J_u Q_n` is an efficient
estimator of `GL_P` in `C([0, 1])`, with the influence function
`ψ(x)(u) = h_{Q(u)}(x) - E h_{Q(u)}(X₁)`, which for `u ∈ (0, 1)` and `x` in the support is
`x ∧ Q(u) - E[X₁ ∧ Q(u)]`, and `√n (GL_n - GL_P) = n^{-1/2} ∑_i ψ(X_i) + o_P(1)`. Equivalently,
`Q_n` is an efficient estimator of `Q` in `A(0, 1)`, which is represented by primitives in
`C₀([0, 1])`. Every `GL_n` and `GL_P` vanish at `0`.

This file proves the three inputs of the asymptotically linear criterion; the theorem is
`efficiency_uniform_reg` (`EfficiencyWReg`), and `efficiency_uniform_convolution`
(`EfficiencyUniformConvolution`) adds the convolution representation. Both use the quantile
central limit theorem `quantile_clt`, which rests on the Donsker theorem for VC classes
(`DonskerVCContinuous`, proved as `External.donskerVCContinuous`). The functional delta method and
Le Cam's third lemma are used through their proofs `functionalDeltaMethod` and `leCamThird`.

Proof, through `al_regular_efficient` with `B = C([0, 1])`.
* (i): on the canonical i.i.d. sequence `canonP P`, the second assertion of the delta
  method gives `√n (J_u Q_n - J_u Q) - φ'(J𝓕_n) → 0` in probability; it follows from
  `functionalDeltaMethod` applied to `s ↦ φ(s) - φ'(ι s - ι s₀)`, whose derivative at `s₀` is
  `0`. And `φ'(J𝓕_n) = J𝓕_n(α_F) - J𝓕_n ∘ Q = n^{-1/2} ∑ ψ(X_i)` almost surely.
* (ii): `quantile_clt` and Slutsky's lemma. The limit is the `V` of `quantile_clt`;
  `efficiency_uniform_reg` states its Gaussian marginals.
* (iii): `J(F̃_t - F̃) = t L_h` with `L_h(x) = -P[h(X) h_x(X)]`, and the Hadamard
  differentiability of the inverse map along the fixed direction gives
  `(GL_{P_{t,h}} - GL_P)/t → L_h(α_F) - L_h ∘ Q = P[hψ]` as `t ↓ 0`, and oddness in `h` gives `t → 0`.

In the formalization `ψ(x) = φ'(-(h_·(x) - E h_·(X₁)))` for every real `x`
(`φ' = invDeriv`), so `ψ(x)(u) = h_{α_F}(x) - E h_{α_F}(X₁) - (h_{Q(u)}(x) - E h_{Q(u)}(X₁))`;
the first difference vanishes for `x` in the support. Then `n^{-1/2} ∑ ψ(X_i) = φ'(J𝓕_n)`
exactly, so (ii) is the continuous mapping theorem applied to `J𝓕_n ⇝ Z`. For (iii),
`J F̃_R = -R h_·` for every law `R` with a finite mean (`prim_cdf`), so
`J(F̃_t - F̃) = -t P[h h_·] = t L_h` with the Bochner integral `L_h = -P[h h_·]`.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core QuantileProcess.External

/-! ### Convergence in distribution to `0` is convergence in probability -/

theorem tendsto_measure_le_norm_of_tendstoInDistribution_zero {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : ℕ → Ω → E} {Z : Ω' → E} (hZ : ∀ ω, Z ω = 0)
    (hY : TendstoInDistribution Y atTop Z (fun _ => P) P') {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => P {ω | ε ≤ ‖Y n ω‖}) atTop (𝓝 0) := by
  set C : Set E := {y | ε ≤ ‖y‖}
  have hC : IsClosed C := isClosed_le continuous_const continuous_norm
  have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hY.tendsto hC
  have hZC : (P'.map Z) C = 0 := by
    rw [Measure.map_apply_of_aemeasurable hY.aemeasurable_limit hC.measurableSet]
    have : Z ⁻¹' C = ∅ := by
      ext ω
      simp [C, hZ ω, not_le.mpr hε]
    rw [this, measure_empty]
  have hn : ∀ n, (P.map (Y n)) C = P {ω | ε ≤ ‖Y n ω‖} := fun n =>
    Measure.map_apply_of_aemeasurable (hY.forall_aemeasurable n) hC.measurableSet
  simp only [ProbabilityMeasure.coe_mk, hn, hZC] at h
  exact tendsto_of_le_liminf_of_limsup_le bot_le h

/-! ### The canonical sequence: the linear representation -/

/-- The empirical integrated quantile function depends only on the first `n` data points. -/
theorem empIntQuantileC_congr {n : ℕ} {x y : ℕ → ℝ} (h : ∀ i < n, x i = y i) :
    empIntQuantileC x n = empIntQuantileC y n := by
  have hc : empCdf x n = empCdf y n := by
    funext t
    simp only [empCdf]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]
  ext u
  simp [hc]

/-- (i) and (ii) for an i.i.d. sequence with law `μ`: with `ψ(x) = φ'(-(h_·(x) - m))`,
`m = E h_·(X₀)`, `√n (J_u Q_n - J_u Q) - n^{-1/2} ∑ ψ(X_i) → 0` in probability, and
`n^{-1/2} ∑ ψ(X_i)` converges in distribution. -/
theorem linear_repr
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ}
    {X : ℕ → Ω → ℝ} (hX : IIDSample μ P X) (hX₀ : Integrable (X 0) P)
    (hX2 : MemLp (X 0) 2 P) (hQ : ContinuousOn (quantileFn (cdf μ)) (Ioo 0 1)) (m : C(EReal, ℝ))
    (hm : ∀ x, m x = ∫ ω, hIdx x (X 0 ω) ∂P) :
    (∀ ε > 0, Tendsto (fun n : ℕ => P {ω | ε ≤ ‖√(n : ℝ) •
      (empIntQuantileC (fun i => X i ω) n - intQuantileFnC (cdf μ)) - (√(n : ℝ))⁻¹ •
        ∑ i ∈ Finset.range n, invDeriv (cdf μ) (-(hC (X i ω) - m))‖}) atTop (𝓝 0)) ∧
    ∃ V : Measure C(unitInterval, ℝ), ∃ _ : IsProbabilityMeasure V,
      TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n,
        invDeriv (cdf μ) (-(hC (X i ω) - m))) atTop id (fun _ => P) V := by
  classical
  have := hX.isProbabilityMeasure
  have hμ : Integrable id μ := by
    rw [← hX.map_eq]
    exact (integrable_map_measure aestronglyMeasurable_id (hX.measurable 0).aemeasurable).mpr hX₀
  obtain rfl : m = meanC μ := ContinuousMap.ext fun x => by
    rw [hm x, ← hX.map_eq, meanC_map hX₀ (hX.measurable 0)]
  set F := cdf μ with hFdef
  have hF : IsIntegrableCDF F := isIntegrableCDF_cdf hμ
  set D := invDeriv F with hDdef
  set s₀ : AdmissibleCDF F := ⟨F, hF.isAdmissibleCDF_self⟩
  have hsum : ∀ (n : ℕ) ω, (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n,
      D (-(hC (X i ω) - meanC μ)) = D (empPrim μ (fun i => X i ω) n) := by
    intro n ω
    simp only [empPrim, map_neg, map_smul, map_sum, Finset.sum_neg_distrib, smul_neg]
  simp_rw [hsum]
  obtain ⟨ν, hG, -, -, hemp, -, -, -, -⟩ := quantile_clt hX hX₀ hX2 hQ
  refine ⟨?_, ν.map (⇑D ∘ id), inferInstance,
    Core.tendstoInDistribution_map_id (hemp.continuous_comp D.continuous)⟩
  intro ε hε
  have hgood := ae_all_inSupport hX hμ
  have hGood : MeasurableSet {ω | ∀ i, InSupport F (X i ω)} := by
    have : {ω | ∀ i, InSupport F (X i ω)} = ⋂ i, X i ⁻¹' {x | InSupport F x} := by
      ext ω
      simp
    rw [this]
    exact MeasurableSet.iInter fun i => hX.measurable i (measurableSet_inSupport F)
  -- `φ̃(s) = φ(s) - φ'(ι s - ι s₀)` has derivative `0`
  set φt : AdmissibleCDF F → C(unitInterval, ℝ) := fun s =>
    invMap F s - D (primEmb F s - primEmb F s₀) with hφt
  have hφt0 : φt s₀ = invMap F s₀ := by simp [hφt]
  have hHad : HadamardDiffAt (primEmb F) φt s₀ 0 := by
    intro t h hlim s ht ht0 hh hs
    have h1 := hadamardDiffAt_inverse hF hQ t h hlim s ht ht0 hh hs
    have h2 : Tendsto (fun n => D (h n)) atTop (𝓝 (D hlim)) :=
      (D.continuous.tendsto hlim).comp hh
    have heq : ∀ n, (t n)⁻¹ • (invMap F (s n) - invMap F s₀) - D (h n) =
        (t n)⁻¹ • (φt (s n) - φt s₀) := by
      intro n
      rw [hφt0]
      simp only [hφt, hs n, add_sub_cancel_left, map_smul]
      rw [sub_right_comm, smul_sub ((t n)⁻¹) (invMap F (s n) - invMap F s₀), smul_smul,
        inv_mul_cancel₀ (ht n).ne', one_smul]
    have h3 := h1.sub h2
    rw [sub_self] at h3
    simpa only [zero_apply] using h3.congr heq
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
  have hmφt : ∀ n, Measurable fun ω => φt (T n ω) := fun n =>
    (hmφ n).sub (D.continuous.measurable.comp ((hmι n).sub measurable_const))
  have hin : TendstoInDistribution (fun n ω => r n • (primEmb F (T n ω) - primEmb F s₀))
      atTop id (fun _ => P) ν := by
    refine TendstoInDistribution.congr (fun n => ?_) EventuallyEq.rfl
      (QuantileProcess.Core.TendstoInDistribution.shift hemp)
    filter_upwards [hgood] with ω hω
    have h : primEmb F (T n ω) = primEmb F s₀ +
        (√((n + 1 : ℕ) : ℝ))⁻¹ • empPrim μ (fun i => X i ω) (n + 1) :=
      primEmb_admEmpCdf hμ (Nat.succ_pos n) hω
    show empPrim μ (fun i => X i ω) (n + 1) = r n • (primEmb F (T n ω) - primEmb F s₀)
    rw [h, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ (hr n).ne', one_smul]
  have hout := functionalDeltaMethod (primEmb F) φt s₀ 0 (primEmb_injective F) hHad P T r hr
    hrlim hmι hmφt ν id hin
  have hprob := tendsto_measure_le_norm_of_tendstoInDistribution_zero (fun _ => rfl) hout hε
  -- on the good event, `r_n (φ̃(T_n) - φ̃(s₀)) = √n (J_u Q_n - J_u Q) - φ'(J𝓕_n)`
  have hkey : ∀ n ω, (∀ i, InSupport F (X i ω)) → r n • (φt (T n ω) - φt s₀) =
      √((n + 1 : ℕ) : ℝ) • (empIntQuantileC (fun i => X i ω) (n + 1) - intQuantileFnC F) -
        D (empPrim μ (fun i => X i ω) (n + 1)) := by
    intro n ω hω
    have h1 : invMap F (T n ω) = empIntQuantileC (fun i => X i ω) (n + 1) :=
      invMap_admEmpCdf hF (Nat.succ_pos n) hω
    have h2 : primEmb F (T n ω) = primEmb F s₀ +
        (√((n + 1 : ℕ) : ℝ))⁻¹ • empPrim μ (fun i => X i ω) (n + 1) :=
      primEmb_admEmpCdf hμ (Nat.succ_pos n) hω
    have hr1 : r n • ((√((n + 1 : ℕ) : ℝ))⁻¹ • D (empPrim μ (fun i => X i ω) (n + 1))) =
        D (empPrim μ (fun i => X i ω) (n + 1)) := by
      rw [smul_smul, mul_inv_cancel₀ (hr n).ne', one_smul]
    rw [hφt0]
    simp only [hφt, h1, h2, add_sub_cancel_left, map_smul]
    rw [smul_sub, smul_sub, hr1, sub_right_comm, ← smul_sub]
    rfl
  refine (tendsto_add_atTop_iff_nat 1).mp (hprob.congr fun n => measure_congr ?_)
  filter_upwards [hgood] with ω hω
  show (ε ≤ ‖r n • (φt (T n ω) - φt s₀)‖) = _
  rw [hkey n ω hω]

/-! ### The tilts -/

section Tilt

variable {P : Measure ℝ} [IsProbabilityMeasure P] {h : ℝ → ℝ}

/-- `J F̃_R = -R h_·` for a law `R` with a finite mean. -/
theorem prim_cdf {R : Measure ℝ} [IsProbabilityMeasure R] (hG : IsIntegrableCDF (cdf R))
    (x : EReal) : prim (cdf R) x = -∫ y, hIdx x y ∂R := by
  rw [prim_apply hG x, ← integral_map (measurable_quantileMk _).aemeasurable
    (continuous_hIdx_right x).aestronglyMeasurable, map_quantileMk_cdf]

theorem genLorenzC_eq {R : Measure ℝ} (hG : IsIntegrableCDF (cdf R)) :
    genLorenzC R = intQuantileFnC (cdf R) := by
  unfold genLorenzC
  rw [ite_eq_left hG]

omit [IsProbabilityMeasure P] in
theorem integral_tilt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hh : BddScore P h)
    {t : ℝ} (ht : |t| * supNorm h < 1) (g : ℝ → E) :
    ∫ x, g x ∂(tilt P h t) = ∫ x, (1 + t * h x) • g x ∂P := by
  unfold tilt
  rw [integral_withDensity_eq_integral_toReal_smul (Core.measurable_tilt_density hh t)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [ENNReal.toReal_ofReal (tilt_density_pos hh ht x).le]

/-- The tilted cdf lies in `𝔻¹_F`. -/
theorem isAdmissibleCDF_cdf_tilt (hP1 : Integrable id P) (hh : BddScore P h) {t : ℝ}
    (ht : |t| * supNorm h < 1) : IsAdmissibleCDF (cdf P) (cdf (tilt P h t)) := by
  have := isProbabilityMeasure_tilt hh ht
  have hac : tilt P h t ≪ P := withDensity_absolutelyContinuous _ _
  have hF := (isIntegrableCDF_cdf hP1).isAdmissibleCDF_self
  have hS : ∀ x : ℝ, MeasurableSet (Iic x) := fun x => measurableSet_Iic
  refine ⟨isIntegrableCDF_cdf (Core.integrable_tilt hh ht hP1), fun x hx => ?_, fun x hx => ?_⟩
  · have h0 : cdf P x = 0 := hF.2.1 x hx
    rw [cdf_eq_real] at h0 ⊢
    have h0' : P (Iic x) = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h0
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr (hac h0')
  · have h1 : cdf P x = 1 := hF.2.2 x hx
    rw [cdf_eq_real] at h1 ⊢
    have h1' : P (Iic x) = 1 := by
      rwa [measureReal_def, ENNReal.toReal_eq_one_iff] at h1
    have h2 : tilt P h t (Iic x) = 1 :=
      (prob_compl_eq_zero_iff (hS x)).mp (hac ((prob_compl_eq_zero_iff (hS x)).mpr h1'))
    rw [measureReal_def, h2, ENNReal.toReal_one]

omit [IsProbabilityMeasure P] in
theorem integrable_hIdx (hP1 : Integrable id P) (x : EReal) :
    Integrable (fun y => hIdx x y) P :=
  hP1.abs.mono' (continuous_hIdx_right x).aestronglyMeasurable
    (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]
      exact abs_hIdx_le x y)

theorem norm_hC_le (y : ℝ) : ‖hC y‖ ≤ |y| :=
  (ContinuousMap.norm_le _ (abs_nonneg y)).mpr fun x => by
    rw [hC_apply, Real.norm_eq_abs]
    exact abs_hIdx_le x y

omit [IsProbabilityMeasure P] in
theorem integrable_smul_hC (hP1 : Integrable id P) (hh : BddScore P h) :
    Integrable (fun y => h y • hC y) P := by
  obtain ⟨C, hC'⟩ := hh.2.1
  refine (hP1.abs.const_mul C).mono'
    (hh.1.aestronglyMeasurable.smul continuous_hC.aestronglyMeasurable)
    (ae_of_all _ fun y => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hC' y) (norm_hC_le y) (norm_nonneg _) ((abs_nonneg _).trans (hC' y))

/-- `L_h = -P[h h_·] ∈ C(EReal, ℝ)`. -/
noncomputable def tiltDir (P : Measure ℝ) (h : ℝ → ℝ) : C(EReal, ℝ) := -∫ y, h y • hC y ∂P

omit [IsProbabilityMeasure P] in
theorem tiltDir_apply (hP1 : Integrable id P) (hh : BddScore P h) (x : EReal) :
    tiltDir P h x = -∫ y, h y * hIdx x y ∂P := by
  have hcomm := (ContinuousMap.evalCLM ℝ x).integral_comp_comm (integrable_smul_hC hP1 hh)
  simp only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, hC_apply,
    smul_eq_mul] at hcomm
  rw [tiltDir, ContinuousMap.neg_apply, hcomm]

/-- `J(F̃_t - F̃) = t L_h`. -/
theorem prim_cdf_tilt (hP1 : Integrable id P) (hh : BddScore P h) {t : ℝ}
    (ht : |t| * supNorm h < 1) (hF : IsIntegrableCDF (cdf P)) (hG : IsIntegrableCDF (cdf (tilt P h t))) :
    prim (cdf (tilt P h t)) = prim (cdf P) + t • tiltDir P h := by
  have := isProbabilityMeasure_tilt hh ht
  ext x
  rw [ContinuousMap.add_apply, ContinuousMap.smul_apply, prim_cdf hG, prim_cdf hF,
    tiltDir_apply hP1 hh, integral_tilt hh ht]
  obtain ⟨C, hC'⟩ := hh.2.1
  have hix := integrable_hIdx hP1 x
  have hhx : Integrable (fun y => h y * hIdx x y) P :=
    (hP1.abs.const_mul C).mono'
      (hh.1.mul (continuous_hIdx_right x).measurable).aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hC' y) (abs_hIdx_le x y) (abs_nonneg _)
          ((abs_nonneg _).trans (hC' y)))
  have hsplit : (fun y => (1 + t * h y) • hIdx x y) =
      fun y => hIdx x y + t * (h y * hIdx x y) := by
    funext y
    rw [smul_eq_mul]
    ring
  rw [hsplit, integral_add hix (hhx.const_mul t), integral_const_mul, smul_eq_mul]
  ring

/-- `(GL_{P_{t,h}} - GL_P)/t → φ'_F(Λ_h)` as `t ↓ 0`, by Hadamard differentiability of the inverse
map along every sequence `t_k ↓ 0`. -/
theorem tendsto_genLorenzC_tilt_pos (hP1 : Integrable id P) (hF : IsIntegrableCDF (cdf P))
    (hQ : ContinuousOn (quantileFn (cdf P)) (Ioo 0 1)) (hh : BddScore P h) :
    Tendsto (fun t : ℝ => t⁻¹ • (genLorenzC (tilt P h t) - genLorenzC P)) (𝓝[>] 0)
      (𝓝 (invDeriv (cdf P) (tiltDir P h))) := by
  rw [tendsto_iff_seq_tendsto]
  intro x hx
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hx.eventually (eventually_tilt_small hh))
  set t : ℕ → ℝ := fun k => x (k + N) with htdef
  have htpos : ∀ k, 0 < t k := fun k => (hN (k + N) (Nat.le_add_left N k)).1
  have ht : ∀ k, |t k| * supNorm h < 1 := fun k => (hN (k + N) (Nat.le_add_left N k)).2
  have httend : Tendsto t atTop (𝓝 0) :=
    (tendsto_nhdsWithin_iff.mp hx).1.comp (tendsto_add_atTop_nat N)
  set s : ℕ → AdmissibleCDF (cdf P) := fun k =>
    ⟨cdf (tilt P h (t k)), isAdmissibleCDF_cdf_tilt hP1 hh (ht k)⟩
  have hs : ∀ k, primEmb _ (s k) =
      primEmb _ ⟨cdf P, hF.isAdmissibleCDF_self⟩ + t k • tiltDir P h :=
    fun k => prim_cdf_tilt hP1 hh (ht k) hF.isAdmissibleCDF_self.1 (s k).2.1
  have hlim := hadamardDiffAt_inverse hF hQ t (fun _ => tiltDir P h) (tiltDir P h)
    s htpos httend tendsto_const_nhds hs
  refine (tendsto_add_atTop_iff_nat N).mp (hlim.congr fun k => ?_)
  simp only [Function.comp_apply]
  rw [genLorenzC_eq (s k).2.1, genLorenzC_eq hF]
  rfl

omit [IsProbabilityMeasure P] in
theorem tiltDir_neg (h : ℝ → ℝ) : tiltDir P ((-1 : ℝ) • h) = (-1 : ℝ) • tiltDir P h := by
  simp only [tiltDir, Pi.smul_apply, smul_eq_mul, neg_one_mul, neg_smul, integral_neg, one_smul]

/-- (iii): `(GL_{P_{t,h}} - GL_P)/t → φ'_F(Λ_h)` as `t → 0`. -/
theorem tendsto_genLorenzC_tilt (hP1 : Integrable id P) (hF : IsIntegrableCDF (cdf P))
    (hQ : ContinuousOn (quantileFn (cdf P)) (Ioo 0 1)) (hh : BddScore P h) :
    Tendsto (fun t : ℝ => t⁻¹ • (genLorenzC (tilt P h t) - genLorenzC P)) (𝓝[≠] 0)
      (𝓝 (invDeriv (cdf P) (tiltDir P h))) :=
  tendsto_tiltPaths_of_pos (θ := genLorenzC) (θdot := fun g => invDeriv (cdf P) (tiltDir P g))
    (fun g _ => by simp only [tiltDir_neg, map_smul])
    (fun g hg => tendsto_genLorenzC_tilt_pos hP1 hF hQ hg) hh

end Tilt

/-! ### The influence function -/

/-- `h_{α_F}` is constant on the support. -/
theorem hIdx_lowerEnd_eq {P : Measure ℝ} [IsProbabilityMeasure P] (hP1 : Integrable id P)
    {x : ℝ} (hx : InSupport (cdf P) x) :
    hIdx (lowerEnd (cdf P)) x = ∫ y, hIdx (lowerEnd (cdf P)) y ∂P := by
  set F := cdf P
  have hF : IsIntegrableCDF F := isIntegrableCDF_cdf hP1
  by_cases hb : lowerEnd F = ⊥
  · simp [hb]
  set a := (lowerEnd F).toReal
  have ha : lowerEnd F = (a : EReal) := (EReal.coe_toReal hF.1.lowerEnd_ne_top hb).symm
  have hconst : ∀ z : ℝ, InSupport F z → hIdx (lowerEnd F) z = max a 0 := fun z hz => by
    have hle : a ≤ z := by
      have := hz.1
      rw [ha] at this
      exact EReal.coe_le_coe_iff.mp this
    rw [ha, hIdx_coe_eq, max_eq_right (sub_nonpos.mpr hle), sub_zero]
  rw [hconst x hx, integral_congr_ae (g := fun _ => max a 0)
    ((ae_inSupport hP1).mono fun y hy => hconst y hy)]
  simp

theorem efficiency_uniform_psi {P : Measure ℝ} [IsProbabilityMeasure P] (hP1 : Integrable id P)
    (hP2 : MemLp id 2 P) (hF : IsIntegrableCDF (cdf P))
    (hQ : ContinuousOn (quantileFn (cdf P)) (Ioo 0 1)) :
    let ψ : ℝ → C(unitInterval, ℝ) := fun y =>
      invDeriv (cdf P) (-(hC y - meanC P))
    Continuous ψ ∧ MemLp ψ 2 P ∧ ∫ x, ψ x ∂P = 0 ∧
      (∀ x (u : unitInterval), InSupport (cdf P) x → (u : ℝ) ∈ Ioo 0 1 →
        ψ x u = min x (quantileFn (cdf P) u) - ∫ y, min y (quantileFn (cdf P) u) ∂P) ∧
      ∀ h, BddScore P h → invDeriv (cdf P) (tiltDir P h) = ∫ x, h x • ψ x ∂P := by
  intro ψ
  set m := meanC P with hmdef
  set D := invDeriv (cdf P) with hDdef
  set ψ₀ : ℝ → C(EReal, ℝ) := fun y => -(hC y - m) with hψ₀def
  have hψ₀c : Continuous ψ₀ := (continuous_hC.sub continuous_const).neg
  have hψc : Continuous ψ := D.continuous.comp hψ₀c
  have hψ₀n : ∀ y, ‖ψ₀ y‖ ≤ ‖y‖ + ‖m‖ := fun y => by
    rw [hψ₀def, norm_neg, Real.norm_eq_abs]
    refine (norm_sub_le _ _).trans ?_
    linarith [norm_hC_le y]
  have hψ₀L2 : MemLp ψ₀ 2 P := by
    refine MemLp.of_le (hP2.norm.add (memLp_const ‖m‖)) hψ₀c.aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    refine (hψ₀n y).trans (le_of_eq ?_)
    simp only [Pi.add_apply, id]
    exact (Real.norm_of_nonneg (add_nonneg (norm_nonneg y) (norm_nonneg m))).symm
  have hψ₀int : Integrable ψ₀ P := hψ₀L2.integrable one_le_two
  have hψ₀0 : ∫ y, ψ₀ y ∂P = 0 := by
    ext x
    have hcomm := (ContinuousMap.evalCLM ℝ x).integral_comp_comm hψ₀int
    change (ContinuousMap.evalCLM ℝ x) (∫ y, ψ₀ y ∂P) = 0
    rw [← hcomm]
    simp only [ContinuousMap.evalCLM_apply, hψ₀def, ContinuousMap.neg_apply,
      ContinuousMap.sub_apply, hC_apply, hmdef, meanC_apply hP1]
    rw [integral_neg, integral_sub (integrable_hIdx hP1 x) (integrable_const _), integral_const]
    simp
  refine ⟨hψc, ?_, ?_, ?_, ?_⟩
  · refine MemLp.of_le (hψ₀L2.norm.const_mul 2) hψc.aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    have h1 : ‖ψ y‖ ≤ 2 * ‖ψ₀ y‖ :=
      (D.le_opNorm _).trans (mul_le_mul_of_nonneg_right (norm_invDeriv_le _) (norm_nonneg _))
    refine h1.trans (le_of_eq ?_)
    show 2 * ‖ψ₀ y‖ = ‖2 * ‖ψ₀ y‖‖
    rw [Real.norm_of_nonneg (by positivity)]
  · show ∫ y, D (ψ₀ y) ∂P = 0
    rw [D.integral_comp_comm hψ₀int, hψ₀0, map_zero]
  · intro x u hx hu
    show invDeriv (cdf P) (ψ₀ x) u = _
    rw [invDeriv_apply hF.1 hQ]
    simp only [invDerivFun, hψ₀def, ContinuousMap.neg_apply, ContinuousMap.sub_apply, hC_apply,
      hmdef, meanC_apply hP1, extQuantile_of_mem hu]
    rw [← hIdx_lowerEnd_eq hP1 hx, hIdx_coe]
    set q := quantileFn (cdf P) u
    have hmin : Integrable (fun y : ℝ => min y q) P := hP1.inf (integrable_const q)
    have he : (fun y => hIdx (q : EReal) y) = fun y => min y q - if q < 0 then q else 0 := by
      funext y
      exact hIdx_coe q y
    rw [he, integral_sub hmin (integrable_const _), integral_const]
    simp
  · intro h hh
    obtain ⟨C, hC'⟩ := hh.2.1
    have hhint : Integrable h P := Integrable.of_bound hh.1.aestronglyMeasurable C
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hC' y)
    have hsplit : (fun y => h y • ψ₀ y) = fun y => -(h y • hC y) + h y • m := by
      funext y
      simp only [hψ₀def, smul_neg, smul_sub]
      abel
    have hsm : Integrable (fun y => h y • ψ₀ y) P := by
      rw [hsplit]
      exact (integrable_smul_hC hP1 hh).neg.add (hhint.smul_const m)
    have hcomm := D.integral_comp_comm hsm
    simp only [map_smul] at hcomm
    show D (tiltDir P h) = ∫ y, h y • D (ψ₀ y) ∂P
    rw [hcomm]
    congr 1
    rw [hsplit, integral_add (f := fun y => -(h y • hC y)) (g := fun y => h y • m)
      (integrable_smul_hC hP1 hh).neg (hhint.smul_const m), integral_neg,
      integral_smul_const, hh.2.2, zero_smul, add_zero, tiltDir]

/-! ### Transfer from the canonical sequence to the samples -/

section Transfer

variable {R : Measure ℝ} [IsProbabilityMeasure R] {ψ : ℝ → C(unitInterval, ℝ)}

omit [IsProbabilityMeasure R] in
theorem continuous_scaledSum (hψc : Continuous ψ) (n : ℕ) :
    Continuous fun x : Fin n → ℝ => (√(n : ℝ))⁻¹ • ∑ i, ψ (x i) := by
  have h1 : Continuous fun x : Fin n → ℝ => ∑ i, ψ (x i) :=
    continuous_finsetSum _ fun i _ => hψc.comp (continuous_apply i)
  exact (continuous_const (y := (√(n : ℝ))⁻¹)).smul h1

omit [IsProbabilityMeasure R] in
theorem continuous_remainder (hψc : Continuous ψ) (c : C(unitInterval, ℝ)) (n : ℕ) :
    Continuous fun x : Fin n → ℝ =>
      √(n : ℝ) • (empIntQuantileC (finSeq x) n - c) - (√(n : ℝ))⁻¹ • ∑ i, ψ (x i) := by
  have h1 : Continuous fun x : Fin n → ℝ => empIntQuantileC (finSeq x) n - c :=
    ((continuous_empIntQuantileC n).comp (Core.continuous_finSeq n)).sub continuous_const
  exact ((continuous_const (y := √(n : ℝ))).smul h1).sub (continuous_scaledSum hψc n)

theorem sampleLaw_remainder_eq (hψc : Continuous ψ) (c : C(unitInterval, ℝ)) (ε : ℝ) (n : ℕ) :
    sampleLaw R n {x | ε ≤
      ‖√(n : ℝ) • (empIntQuantileC (finSeq x) n - c) - (√(n : ℝ))⁻¹ • ∑ i, ψ (x i)‖} =
    canonP R {ω | ε ≤ ‖√(n : ℝ) • (empIntQuantileC (fun i => ω i) n - c) -
      (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, ψ (ω i)‖} := by
  have hS := (isClosed_le (continuous_const (y := ε))
    (continuous_remainder hψc c n).norm).measurableSet
  rw [← measure_restrictN_preimage R n hS]
  congr 1
  ext ω
  simp only [mem_preimage, mem_ofPred_eq]
  rw [empIntQuantileC_congr (fun i hi => finSeq_restrictN n ω hi)]
  rw [show ∑ i : Fin n, ψ (restrictN n ω i) = ∑ i ∈ Finset.range n, ψ (ω i) from
    (Finset.sum_range fun i => ψ (ω i)).symm]

theorem tendstoInDistribution_scaledSum (hψc : Continuous ψ) (V : Measure C(unitInterval, ℝ))
    [IsProbabilityMeasure V]
    (h : TendstoInDistribution (fun (n : ℕ) (ω : ℕ → ℝ) =>
      (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, ψ (ω i)) atTop id (fun _ => canonP R) V) :
    TendstoInDistribution (fun (n : ℕ) (x : Fin n → ℝ) => (√(n : ℝ))⁻¹ • ∑ i, ψ (x i))
      atTop id (fun n => sampleLaw R n) V := by
  refine (tendstoInDistribution_canon_iff R _
    (fun n => (continuous_scaledSum hψc n).measurable) V).mp ?_
  have heq : (fun (n : ℕ) (ω : ℕ → ℝ) => (√(n : ℝ))⁻¹ • ∑ i : Fin n, ψ (restrictN n ω i)) =
      fun (n : ℕ) (ω : ℕ → ℝ) => (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, ψ (ω i) := by
    funext n ω
    rw [Finset.sum_range]
    rfl
  rw [heq]
  exact h

/-- The moments of the canonical first coordinate. -/
theorem canon_moments (hP2 : MemLp id 2 R) :
    Integrable (fun ω : ℕ → ℝ => ω 0) (canonP R) ∧ MemLp (fun ω : ℕ → ℝ => ω 0) 2 (canonP R) ∧
      ∀ x, ∫ y, hIdx x y ∂R = ∫ ω, hIdx x (ω 0) ∂(canonP R) := by
  have hc0 : (canonP R).map (fun ω : ℕ → ℝ => ω 0) = R := map_coord_canonP R 0
  have hm0 : AEMeasurable (fun ω : ℕ → ℝ => ω 0) (canonP R) :=
    (measurable_pi_apply 0).aemeasurable
  refine ⟨?_, ?_, fun x => ?_⟩
  · have : Integrable id ((canonP R).map fun ω : ℕ → ℝ => ω 0) := by
      rw [hc0]
      exact hP2.integrable one_le_two
    exact (integrable_map_measure aestronglyMeasurable_id hm0).mp this
  · have : MemLp id 2 ((canonP R).map fun ω : ℕ → ℝ => ω 0) := by
      rw [hc0]
      exact hP2
    exact (memLp_map_measure_iff aestronglyMeasurable_id hm0).mp this
  · rw [← integral_map hm0 (continuous_hIdx_right x).aestronglyMeasurable, hc0]

end Transfer

end QuantileProcess.IntegratedQuantile
