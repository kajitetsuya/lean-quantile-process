/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.LorenzL1

/-!
# Joint convergence of the integrated quantile process and the sample mean in `L¹(0, 1) × ℝ`

For an i.i.d. sample with law `μ`, let `W_n = √n (GL_n - GL)` (`iqProcL1`) and
`V_n = √n (X̄_n - E X)` (`normSum X (E X)`). The Lorenz limit is the image of the joint limit of
`(W_n, V_n)` in `L¹(0, 1) × ℝ` under `Φ(w, v) = (w - v L)/E X`: `𝕃 = (W - L V)/E X`.

* `jointKernel μ`: the kernel `x ↦ (ψ_x, x - E X)` realized as one function on `ℝ`, equal to `ψ_x`
  on `(0, 1)` and to `x - E X` on `(2, 3)` (and `0` elsewhere), so that the `L¹` central limit
  theorem (`l1PregaussianCLT`, for Lebesgue measure on `ℝ`) gives a joint central limit theorem;
  `jointDecode : L¹(ℝ) → L¹(0, 1) × ℝ`, `f ↦ (f|_{(0,1)}, ∫_2^3 f)`, decodes it.
* `lorenz_joint_l1`: under `E X² < ∞` (no sign condition), `(W_n, V_n)` and its linear part
  `(n^{-1/2} ∑ ψ_{X_i}, V_n)` converge in distribution in `L¹(0, 1) × ℝ` to a centered Gaussian
  law `ρ`, the law of `(W, V)`, with one-dimensional marginals: for every continuous linear `Λ`
  on `L¹(0, 1)` and `c ∈ ℝ`, `Λ W + c V ∼ N(0, Var(Λ ψ_X + c (X - E X)))`.
* `lorenz_joint_l1_image`: if moreover `E X ≠ 0`, the image of `ρ` under
  `Φ(w, v) = (w - v L)/E X` (`jointLorenzMap`) is the law of the Lorenz limit (`IsLorenzLawL1`),
  and `𝕃_n ⇝ ρ ∘ Φ⁻¹` in `L¹(0, 1)`.

In `L¹(0, 1)` the Gaussian primitive `Z` of the empirical process is not used (its existence rests
on the Donsker theorem for VC classes, `DonskerVCContinuous`); the joint limit is identified by
its marginals instead. When such a `Z` exists, these marginals agree with those of
`(-Z ∘ Q, -Z(∞))`, and the joint limit is the law of `(-Z ∘ Q, -Z(∞))`
(`LorenzJointRep`).
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal NNReal

section Kernel

variable {μ : Measure ℝ}

/-- The joint kernel: `ψ_x` on `(0, 1)` and `x - E X` on `(2, 3)`, `0` elsewhere. -/
noncomputable def jointKernel (μ : Measure ℝ) (x s : ℝ) : ℝ :=
  psiL μ x s + if s ∈ Ioo (2 : ℝ) 3 then x - ∫ y, y ∂μ else 0

theorem jointKernel_of_mem_Ioo_zero_one {x s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    jointKernel μ x s = psiL μ x s := by
  have : s ∉ Ioo (2 : ℝ) 3 := fun h => by linarith [hs.2, h.1]
  simp [jointKernel, this]

theorem jointKernel_of_mem_Ioo_two_three {x s : ℝ} (hs : s ∈ Ioo (2 : ℝ) 3) :
    jointKernel μ x s = x - ∫ y, y ∂μ := by
  have : s ∉ Ioo (0 : ℝ) 1 := fun h => by linarith [hs.1, h.2]
  simp [jointKernel, psiL, this, hs]

theorem jointKernel_of_not_mem {x s : ℝ} (h1 : s ∉ Ioo (0 : ℝ) 1) (h2 : s ∉ Ioo (2 : ℝ) 3) :
    jointKernel μ x s = 0 := by
  simp [jointKernel, psiL, h1, h2]

variable [IsProbabilityMeasure μ]

theorem measurable_uncurry_jointKernel : Measurable (Function.uncurry (jointKernel μ)) := by
  have e : Function.uncurry (jointKernel μ) = fun p : ℝ × ℝ =>
      Function.uncurry (psiL μ) p +
        if p.2 ∈ Ioo (2 : ℝ) 3 then p.1 - ∫ y, y ∂μ else 0 := rfl
  rw [e]
  exact (measurable_uncurry_psiL μ).add (Measurable.ite (measurable_snd measurableSet_Ioo)
    (measurable_fst.sub_const _) measurable_const)

theorem measurable_jointKernel : Measurable (jointKernel μ) :=
  Measurable.of_eval fun _ =>
    measurable_uncurry_jointKernel.comp (measurable_id.prodMk measurable_const)

theorem memLp_jointKernel (hint : Integrable id μ) (x : ℝ) :
    MemLp (jointKernel μ x) 1 volume := by
  have e : jointKernel μ x = (Ioo (0 : ℝ) 1).indicator (psiL μ x) +
      (Ioo (2 : ℝ) 3).indicator (fun _ => x - ∫ y, y ∂μ) := by
    funext s
    by_cases h1 : s ∈ Ioo (0 : ℝ) 1
    · have h2 : s ∉ Ioo (2 : ℝ) 3 := fun h => by linarith [h1.2, h.1]
      simp [jointKernel, h1, h2]
    · simp [jointKernel, psiL, Set.indicator_apply, h1]
  have h1 : MemLp ((Ioo (0 : ℝ) 1).indicator (psiL μ x)) 1 volume :=
    (memLp_indicator_iff_restrict (μ := (volume : Measure ℝ)) (p := 1)
      (measurableSet_Ioo (a := (0 : ℝ)) (b := 1)).nullMeasurableSet).mpr
      (memLp_psiL (condW_of_integrable hint) x)
  have h2 : MemLp ((Ioo (2 : ℝ) 3).indicator (fun _ => x - ∫ y, y ∂μ)) 1 volume :=
    memLp_indicator_const (μ := (volume : Measure ℝ)) 1
      (measurableSet_Ioo (a := (2 : ℝ)) (b := 3)).nullMeasurableSet (x - ∫ y, y ∂μ)
      (Or.inr measure_Ioo_lt_top.ne)
  rw [e]
  exact h1.add h2

/-- Pointwise mean zero of the joint kernel. -/
theorem integrable_jointKernel_and_integral_eq_zero (hint : Integrable id μ) (s : ℝ) :
    Integrable (fun y => jointKernel μ y s) μ ∧ ∫ y, jointKernel μ y s ∂μ = 0 := by
  have hint' : Integrable (fun y : ℝ => y) μ := hint
  by_cases h1 : s ∈ Ioo (0 : ℝ) 1
  · simp only [jointKernel_of_mem_Ioo_zero_one h1]
    exact integrable_psiL_and_integral_eq_zero (condW_of_integrable hint).1 h1
  by_cases h2 : s ∈ Ioo (2 : ℝ) 3
  · simp only [jointKernel_of_mem_Ioo_two_three h2]
    refine ⟨hint'.sub (integrable_const _), ?_⟩
    rw [integral_sub hint' (integrable_const _), integral_const]
    simp
  · simp only [jointKernel_of_not_mem h1 h2]
    simp

/-- The pregaussian condition for the joint kernel under `E X² < ∞`. -/
theorem lintegral_sqrt_jointKernel_lt_top (h2 : MemLp id 2 μ) :
    ∫⁻ s, (∫⁻ y, ENNReal.ofReal (jointKernel μ y s ^ 2) ∂μ) ^ ((1 : ℝ) / 2) < ∞ := by
  have hint : Integrable id μ := h2.integrable one_le_two
  set m := ∫ y, y ∂μ
  have h2' : LeftSecondMoment μ :=
    h2.of_le (measurable_neg.max measurable_const).aestronglyMeasurable (ae_of_all _ fun y => by
      simp only [Real.norm_eq_abs, id]
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (neg_le_abs _) (abs_nonneg _))
  have hψ := lintegral_sqrt_psiL_lt_top h2' (condC2_of_integrable hint)
  set Fψ : ℝ → ℝ≥0∞ := fun s =>
    (∫⁻ y, ENNReal.ofReal (psiL μ y s ^ 2) ∂μ) ^ ((1 : ℝ) / 2)
  set c : ℝ≥0∞ := (∫⁻ y, ENNReal.ofReal ((y - m) ^ 2) ∂μ) ^ ((1 : ℝ) / 2)
  have hc : c < ∞ := by
    simp only [c]
    rw [lintegral_sq_rpow_half_eq (f := fun y : ℝ => y - m)
      (measurable_id'.sub_const m).aestronglyMeasurable]
    exact (h2.sub (memLp_const m)).eLpNorm_lt_top
  have hpt : (fun s => (∫⁻ y, ENNReal.ofReal (jointKernel μ y s ^ 2) ∂μ) ^ ((1 : ℝ) / 2))
      = fun s => (Ioo (0 : ℝ) 1).indicator Fψ s + (Ioo (2 : ℝ) 3).indicator (fun _ => c) s := by
    funext s
    by_cases h1 : s ∈ Ioo (0 : ℝ) 1
    · have h2 : s ∉ Ioo (2 : ℝ) 3 := fun h => by linarith [h1.2, h.1]
      simp only [jointKernel_of_mem_Ioo_zero_one h1, indicator_of_mem h1,
        indicator_of_notMem h2, add_zero, Fψ]
    by_cases h2 : s ∈ Ioo (2 : ℝ) 3
    · simp only [jointKernel_of_mem_Ioo_two_three h2, indicator_of_mem h2,
        indicator_of_notMem h1, zero_add, c, m]
    · simp only [jointKernel_of_not_mem h1 h2, indicator_of_notMem h1, indicator_of_notMem h2,
        add_zero]
      simp [ENNReal.zero_rpow_of_pos]
  rw [hpt, lintegral_add_right _ (measurable_const.indicator measurableSet_Ioo),
    lintegral_indicator measurableSet_Ioo, lintegral_indicator_const measurableSet_Ioo]
  exact ENNReal.add_lt_top.mpr ⟨hψ, ENNReal.mul_lt_top hc measure_Ioo_lt_top⟩

end Kernel

/-! ### Decoding `L¹(ℝ)` into `L¹(0, 1) × ℝ` -/

/-- `f ↦ (f|_{(0, 1)}, ∫_2^3 f)`. -/
noncomputable def jointDecode : Lp ℝ 1 (volume : Measure ℝ) →L[ℝ] Lp ℝ 1 unifP × ℝ :=
  (LpToLpRestrictCLM ℝ ℝ ℝ volume 1 (Ioo (0 : ℝ) 1)).prod
    ((L1.integralCLM (μ := volume.restrict (Ioo (2 : ℝ) 3))).comp
      (LpToLpRestrictCLM ℝ ℝ ℝ volume 1 (Ioo (2 : ℝ) 3)))

theorem jointDecode_snd (f : Lp ℝ 1 (volume : Measure ℝ)) :
    (jointDecode f).2 = ∫ s in Ioo (2 : ℝ) 3, f s := by
  show L1.integralCLM (LpToLpRestrictCLM ℝ ℝ ℝ volume 1 (Ioo (2 : ℝ) 3) f) = _
  rw [← L1.integral_eq, L1.integral_eq_integral]
  exact integral_congr_ae (LpToLpRestrictCLM_coeFn ℝ (Ioo (2 : ℝ) 3) f)

theorem jointDecode_toLp {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (x : ℝ) :
    jointDecode ((memLp_jointKernel hint x).toLp (jointKernel μ x)) =
      (psiL1 μ x, x - ∫ y, y ∂μ) := by
  have hW := condW_of_integrable hint
  set f := (memLp_jointKernel hint x).toLp (jointKernel μ x)
  refine Prod.ext ?_ ?_
  · show LpToLpRestrictCLM ℝ ℝ ℝ volume 1 (Ioo (0 : ℝ) 1) f = _
    rw [psiL1_eq hW]
    refine Lp.ext ?_
    filter_upwards [LpToLpRestrictCLM_coeFn ℝ (Ioo (0 : ℝ) 1) f,
      ae_restrict_of_ae (MemLp.coeFn_toLp (memLp_jointKernel hint x)),
      (memLp_psiL hW x).coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with s h1 h2 h3 hs
    rw [h1, h2, h3, jointKernel_of_mem_Ioo_zero_one hs]
  · rw [jointDecode_snd, setIntegral_congr_ae measurableSet_Ioo
      ((MemLp.coeFn_toLp (memLp_jointKernel hint x)).mono fun s hs _ => hs),
      setIntegral_congr_fun measurableSet_Ioo fun s hs => jointKernel_of_mem_Ioo_two_three hs,
      setIntegral_const]
    simp only [Measure.real, Real.volume_Ioo, smul_eq_mul]
    norm_num

/-! ### The joint central limit theorem -/

section Process

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} {X : ℕ → Ω → ℝ}

/-- **Joint convergence in `L¹(0, 1) × ℝ`.** Under `E X² < ∞`, the pair
`(W_n, V_n) = (√n (GL_n - GL), √n (X̄_n - E X))`, and its linear part `(n^{-1/2} ∑ ψ_{X_i}, V_n)`,
converge in distribution in `L¹(0, 1) × ℝ` to a centered Gaussian law `ρ` (the law of `(W, V)`),
whose one-dimensional marginals are `Λ W + c V ∼ N(0, Var(Λ ψ_X + c (X - E X)))` for every
continuous linear `Λ` on `L¹(0, 1)` and `c ∈ ℝ`; these determine `ρ` (`lorenz_joint_l1_unique`). -/
theorem lorenz_joint_l1 (hX : IIDSample μ P X) (h2 : MemLp id 2 μ) :
    ∃ ρ : Measure (Lp ℝ 1 unifP × ℝ), ∃ _ : IsGaussian ρ,
      TendstoInDistribution (fun n ω => (linL1 μ (fun i => X i ω) n,
        normSum X (∫ x, x ∂μ) n ω)) atTop id (fun _ => P) ρ ∧
      TendstoInDistribution (fun n ω => (iqProcL1 μ (fun i => X i ω) n,
        normSum X (∫ x, x ∂μ) n ω)) atTop id (fun _ => P) ρ ∧
      ∀ (Λ : StrongDual ℝ (Lp ℝ 1 unifP)) (c : ℝ),
        ρ.map (fun p => Λ p.1 + c * p.2) = gaussianReal 0
          (Var[fun y => Λ (psiL1 μ y) + c * (y - ∫ x, x ∂μ); μ]).toNNReal := by
  have := hX.isProbabilityMeasure
  have hint : Integrable id μ := h2.integrable one_le_two
  have hint' : Integrable (fun y : ℝ => y) μ := hint
  set m := ∫ x, x ∂μ with hmdef
  have hW := condW_of_integrable hint
  have hkm := measurable_uncurry_jointKernel (μ := μ)
  have hk1 := measurable_jointKernel (μ := μ)
  -- the pointwise mean and the pregaussian condition on `Ω`
  have hmeanP : ∀ᵐ s ∂(volume : Measure ℝ), Integrable (fun ω => jointKernel μ (X 0 ω) s) P ∧
      ∫ ω, jointKernel μ (X 0 ω) s ∂P = 0 := by
    refine ae_of_all _ fun s => ?_
    obtain ⟨hi, hz⟩ := integrable_jointKernel_and_integral_eq_zero hint s
    have hφm : Measurable fun y => jointKernel μ y s :=
      hkm.comp (measurable_id.prodMk measurable_const)
    have hi' : Integrable (fun y => jointKernel μ y s) (P.map (X 0)) := by
      rw [hX.map_eq]; exact hi
    have hz' : ∫ y, jointKernel μ y s ∂(P.map (X 0)) = 0 := by
      rw [hX.map_eq]; exact hz
    refine ⟨(integrable_map_measure hφm.aestronglyMeasurable
      (hX.measurable 0).aemeasurable).mp hi', ?_⟩
    rw [← integral_map (hX.measurable 0).aemeasurable hφm.aestronglyMeasurable]
    exact hz'
  have hpgP : ∫⁻ s, (∫⁻ ω, ENNReal.ofReal (jointKernel μ (X 0 ω) s ^ 2) ∂P) ^ ((1 : ℝ) / 2) <
      ∞ := by
    have e : ∀ s, ∫⁻ ω, ENNReal.ofReal (jointKernel μ (X 0 ω) s ^ 2) ∂P =
        ∫⁻ y, ENNReal.ofReal (jointKernel μ y s ^ 2) ∂μ := fun s => by
      have hφ : Measurable fun y => ENNReal.ofReal (jointKernel μ y s ^ 2) :=
        ENNReal.measurable_ofReal.comp
          ((hkm.comp (measurable_id.prodMk measurable_const)).pow_const 2)
      exact (lintegral_map hφ (hX.measurable 0)).symm.trans (by rw [hX.map_eq])
    simp_rw [e]
    exact lintegral_sqrt_jointKernel_lt_top h2
  obtain ⟨ν', hG', -, hS'⟩ := l1PregaussianCLT P volume (fun i ω => jointKernel μ (X i ω))
    (fun i => hkm.comp (((hX.measurable i).comp measurable_fst).prodMk measurable_snd))
    (hX.indep.comp (fun _ => jointKernel μ) fun _ => hk1)
    (fun i => (hX.identDistrib i).comp hk1) hmeanP hpgP
    (fun i ω => memLp_jointKernel hint (X i ω))
  set ρ := ν'.map jointDecode with hρ
  -- the decoded sums are the linear pair
  have hdec : ∀ (n : ℕ) (ω : Ω), jointDecode ((√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n,
      (memLp_jointKernel hint (X i ω)).toLp (jointKernel μ (X i ω))) =
      (linL1 μ (fun i => X i ω) n, normSum X m n ω) := by
    intro n ω
    rw [map_smul, map_sum]
    simp only [jointDecode_toLp hint]
    refine Prod.ext ?_ ?_
    · simp only [Prod.smul_fst, Prod.fst_sum, linL1]
    · simp only [Prod.smul_snd, Prod.snd_sum, normSum, smul_eq_mul, hmdef]
  have hlin : TendstoInDistribution (fun n ω => (linL1 μ (fun i => X i ω) n, normSum X m n ω))
      atTop id (fun _ => P) ρ := by
    have h : TendstoInDistribution (fun (n : ℕ) ω => jointDecode ((√(n : ℝ))⁻¹ •
        ∑ i ∈ Finset.range n, (memLp_jointKernel hint (X i ω)).toLp (jointKernel μ (X i ω))))
        atTop id (fun _ => P) ρ :=
      tendstoInDistribution_id_of rfl (hS'.continuous_comp jointDecode.continuous)
    exact h.congr (fun n => ae_of_all _ fun ω => hdec n ω) (ae_of_all _ fun _ => rfl)
  have hiq : TendstoInDistribution (fun n ω => (iqProcL1 μ (fun i => X i ω) n, normSum X m n ω))
      atTop id (fun _ => P) ρ := by
    refine tendstoInDistribution_of_sub_tendstoInMeasure hlin ?_ fun n =>
      ((measurable_iqProcL1 μ hX.measurable n).prodMk
        (measurable_normSum hX.measurable m n)).aemeasurable
    have hD := tendstoInMeasure_iqProcL1_sub_linL1 hX hW (condC2_of_integrable hint)
    rw [tendstoInMeasure_iff_norm] at hD ⊢
    intro ε hε
    refine (hD ε hε).congr fun n => ?_
    congr 1
    ext ω
    simp only [mem_ofPred_eq, sub_zero, Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero]
    rw [max_eq_left (norm_nonneg _), norm_sub_rev]
  refine ⟨ρ, inferInstance, hlin, hiq, fun Λ c => ?_⟩
  -- the one-dimensional marginals
  set f : Lp ℝ 1 unifP × ℝ → ℝ := fun p => Λ p.1 + c * p.2 with hf
  have hfc : Continuous f :=
    (Λ.continuous.comp continuous_fst).add (continuous_const.mul continuous_snd)
  obtain ⟨hψc, hψi, hψ0, hψb⟩ := psiL1_props hW
  have hgm : Measurable fun x => Λ (psiL1 μ x) + c * (x - m) :=
    (Λ.continuous.comp hψc).measurable.add (measurable_const.mul (measurable_id.sub_const _))
  have hψ2 : MemLp (psiL1 μ) 2 μ :=
    memLp_two_of_norm_le hψc.aestronglyMeasurable h2
      (∫ y, |intSurvivalFn (cdf μ) y| ∂μ) fun y =>
        (hψb y).trans (add_le_add ((isCDF_cdf μ).abs_intSurvivalFn_le_abs y) le_rfl)
  have hg2 : MemLp (fun y => Λ (psiL1 μ y) + c * (y - m)) 2 μ :=
    (Λ.comp_memLp' hψ2).add ((h2.sub (memLp_const m)).const_mul c)
  have hgmean : ∫ y, (Λ (psiL1 μ y) + c * (y - m)) ∂μ = 0 := by
    have hci : Integrable (fun y => c * (y - m)) μ :=
      (hint'.sub (integrable_const m)).const_mul c
    rw [integral_add (Λ.integrable_comp hψi) hci,
      Λ.integral_comp_comm hψi, hψ0, map_zero, integral_const_mul,
      integral_sub hint' (integrable_const m), integral_const]
    simp [m]
  set ξ : ℕ → Ω → ℝ := fun i ω => Λ (psiL1 μ (X i ω)) + c * (X i ω - m) with hξdef
  have hξ2 : MemLp (ξ 0) 2 P := by
    have h : MemLp (fun y => Λ (psiL1 μ y) + c * (y - m)) 2 (P.map (X 0)) := by
      rw [hX.map_eq]; exact hg2
    exact (memLp_map_measure_iff hgm.aestronglyMeasurable (hX.measurable 0).aemeasurable).mp h
  have hmean : P[ξ 0] = 0 := by
    have h := integral_map (μ := P) (f := fun y => Λ (psiL1 μ y) + c * (y - m))
      (hX.measurable 0).aemeasurable hgm.aestronglyMeasurable
    rw [hX.map_eq] at h
    change ∫ ω, (Λ (psiL1 μ (X 0 ω)) + c * (X 0 ω - m)) ∂P = 0
    rw [← h, hgmean]
  have hξind : iIndepFun ξ P := hX.indep.comp _ fun _ => hgm
  have hξid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P := fun i => (hX.identDistrib i).comp hgm
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (P' := gaussianReal 0 Var[ξ 0; P].toNNReal) (Y := id) HasLaw.id hξ2 hξind hξid
  have e : (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, ξ k ω - n * P[ξ 0])) =
      fun (n : ℕ) ω => f (linL1 μ (fun i => X i ω) n, normSum X m n ω) := by
    funext n ω
    rw [hmean, mul_zero, sub_zero]
    simp only [hf, hξdef, linL1, map_smul, map_sum, smul_eq_mul, normSum,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [e] at hclt
  have hY : TendstoInDistribution (fun (n : ℕ) ω => f (linL1 μ (fun i => X i ω) n,
      normSum X m n ω)) atTop id (fun _ => P) (ρ.map f) :=
    tendstoInDistribution_id_of rfl (hlin.continuous_comp hfc)
  have e1 := tendsto_nhds_unique hY.tendsto hclt.tendsto
  have e2 := congrArg Subtype.val e1
  rw [← variance_comp_eq hX hgm]
  simpa [Measure.map_id] using e2

/-- The map `Φ(w, v) = (w - v L)/E X` from `L¹(0, 1) × ℝ` to `L¹(0, 1)`. -/
noncomputable def jointLorenzMap (μ : Measure ℝ) : Lp ℝ 1 unifP × ℝ →L[ℝ] Lp ℝ 1 unifP :=
  (∫ x, x ∂μ)⁻¹ • (ContinuousLinearMap.fst ℝ (Lp ℝ 1 unifP) ℝ -
    (ContinuousLinearMap.snd ℝ (Lp ℝ 1 unifP) ℝ).smulRight (lorenzL1 μ))

theorem jointLorenzMap_apply (μ : Measure ℝ) (p : Lp ℝ 1 unifP × ℝ) :
    jointLorenzMap μ p = (∫ x, x ∂μ)⁻¹ • (p.1 - p.2 • lorenzL1 μ) := rfl

/-- **The Lorenz limit as an image of the joint limit in `L¹(0, 1)`.** Under `E X² < ∞` and
`E X ≠ 0` (no sign condition), let `ρ` be the joint limit law of `(W_n, V_n)` in `L¹(0, 1) × ℝ`
(`lorenz_joint_l1`). Then `𝕃_n ⇝ ρ ∘ Φ⁻¹` in `L¹(0, 1)`, with `Φ(w, v) = (w - v L)/E X`, and
`ρ ∘ Φ⁻¹` is the law of the Lorenz limit (`IsLorenzLawL1`): `𝕃 = (W - L V)/E X`. -/
theorem lorenz_joint_l1_image (hX : IIDSample μ P X) (hμ : ∫ x, x ∂μ ≠ 0)
    (h2 : MemLp id 2 μ) :
    ∃ ρ : Measure (Lp ℝ 1 unifP × ℝ), ∃ _ : IsGaussian ρ,
      TendstoInDistribution (fun n ω => (iqProcL1 μ (fun i => X i ω) n,
        normSum X (∫ x, x ∂μ) n ω)) atTop id (fun _ => P) ρ ∧
      (∀ (Λ : StrongDual ℝ (Lp ℝ 1 unifP)) (c : ℝ),
        ρ.map (fun p => Λ p.1 + c * p.2) = gaussianReal 0
          (Var[fun y => Λ (psiL1 μ y) + c * (y - ∫ x, x ∂μ); μ]).toNNReal) ∧
      IsLorenzLawL1 μ (ρ.map (jointLorenzMap μ)) ∧
      TendstoInDistribution (fun n ω => lorenzProcL1 μ (fun i => X i ω) n) atTop id
        (fun _ => P) (ρ.map (jointLorenzMap μ)) := by
  obtain ⟨ρ, hG, hlin, hiq, hmarg⟩ := lorenz_joint_l1 hX h2
  obtain ⟨ν, hGν, -, hS, hconv⟩ := lorenz_l1_clt hX hμ h2
  set Φ := jointLorenzMap μ with hΦdef
  have hΦ : TendstoInDistribution (fun (n : ℕ) ω => Φ (linL1 μ (fun i => X i ω) n,
      normSum X (∫ x, x ∂μ) n ω)) atTop id (fun _ => P) (ρ.map Φ) :=
    tendstoInDistribution_id_of rfl (hlin.continuous_comp Φ.continuous)
  have hΦ' : TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ •
      ∑ i ∈ Finset.range n, ellL1 μ (X i ω)) atTop id (fun _ => P) (ρ.map Φ) :=
    hΦ.congr (fun n => ae_of_all _ fun ω => by
      dsimp only
      rw [hΦdef, jointLorenzMap_apply, sum_ellL1_eq, sqrt_mul_sampleMean_sub_eq_normSum])
      (ae_of_all _ fun _ => rfl)
  have e1 := tendsto_nhds_unique hΦ'.tendsto hS.tendsto
  have e : ρ.map Φ = ν := by simpa [Measure.map_id] using congrArg Subtype.val e1
  have hL : TendstoInDistribution (fun n ω => lorenzProcL1 μ (fun i => X i ω) n) atTop id
      (fun _ => P) (ρ.map Φ) := by
    subst e; exact hconv
  exact ⟨ρ, hG, hiq, hmarg, (lorenz_limit_l1 hX hμ h2).2 _ inferInstance hL, hL⟩

end Process

end QuantileProcess.IntegratedQuantile
