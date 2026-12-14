/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.TailsL1
import QuantileProcess.IntegratedQuantile.TailsAlexLinear
import QuantileProcess.IntegratedQuantile.TailsKMoment
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# One-dimensional marginals of the limit in `L¹(0, 1)`

For a bounded measurable `φ`, integration against `φ` is a continuous linear functional on
`L¹(0, 1)` (`intAgainst φ`, with junk value `0` when `φ` is not bounded and measurable). Let
`X₁, X₂, …` be i.i.d. with law `μ`, cdf `F`, quantile function `Q`, and let `W_n` be the
integrated quantile process in `L¹(0, 1)`. Under `E[X₋²] < ∞` and (R2), if `W_n ⇝ ν` in
`L¹(0, 1)`, then the law of `f ↦ ∫ φ f` under `ν` is `N(0, Var ∫_0^1 φ ψ_{X_1})` with
`ψ_x(u) = x ∧ Q(u) - E[X_1 ∧ Q(u)]` (`map_intAgainst_eq_gaussianReal`).

Proof: `∫ φ W_n = n^{-1/2} ∑_{i<n} ∫ φ ψ_{X_i} + ∫ φ R_n`, with `|∫ φ R_n| ≤ C ‖R_n‖_{L¹} → 0`
in probability under (R2). The variables `∫ φ ψ_{X_i}` are i.i.d., centered (Fubini and
`E ψ_{X_1}(u) = 0`), and square integrable, since `|∫_0^1 φ ψ_x| ≤ C (|K(x)| + ∫_0^1 |ψ_0|)`
with `K(x) = ∫_0^x (1 - F)` and `E[K(X_1)²] < ∞` under these conditions. The central limit
theorem, Slutsky's lemma and uniqueness of limits conclude.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core

/-- `φ f` is integrable on `(0, 1)` for bounded measurable `φ` and `f ∈ L¹(0, 1)`. -/
private theorem integrable_mul_of_bdd {φ : ℝ → ℝ} (hφm : Measurable φ) {C : ℝ}
    (hφ : ∀ u, |φ u| ≤ C) {f : ℝ → ℝ} (hf : Integrable f unifP) :
    Integrable (fun u => φ u * f u) unifP :=
  hf.bdd_mul hφm.aestronglyMeasurable (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hφ u)

/-- `|∫ φ f| ≤ C ‖f‖_{L¹(0,1)}`. -/
private theorem norm_integral_mul_le {φ : ℝ → ℝ} {C : ℝ} (hφ : ∀ u, |φ u| ≤ C)
    (f : Lp ℝ 1 unifP) : ‖∫ u, φ u * f u ∂unifP‖ ≤ C * ‖f‖ := by
  rw [L1.norm_eq_integral_norm, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((L1.integrable_coeFn f).norm.const_mul C)
    (ae_of_all _ fun u => ?_)
  rw [norm_mul, Real.norm_eq_abs (φ u)]
  exact mul_le_mul_of_nonneg_right (hφ u) (norm_nonneg _)

open Classical in
/-- Integration against `φ`, `f ↦ ∫_0^1 φ f`, a continuous linear functional on `L¹(0, 1)` when
`φ` is measurable and bounded; `0` otherwise. -/
noncomputable def intAgainst (φ : ℝ → ℝ) : StrongDual ℝ (Lp ℝ 1 unifP) :=
  if h : Measurable φ ∧ ∃ C, ∀ u, |φ u| ≤ C then
    LinearMap.mkContinuous
      { toFun := fun f => ∫ u, φ u * f u ∂unifP
        map_add' := by
          intro f g
          rw [← integral_add
            (integrable_mul_of_bdd h.1 h.2.choose_spec (L1.integrable_coeFn f))
            (integrable_mul_of_bdd h.1 h.2.choose_spec (L1.integrable_coeFn g))]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add f g] with u hu
          rw [hu, Pi.add_apply, mul_add]
        map_smul' := by
          intro c f
          rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul c f] with u hu
          rw [hu, Pi.smul_apply, smul_eq_mul]
          ring } h.2.choose (norm_integral_mul_le h.2.choose_spec)
  else 0

theorem intAgainst_apply {φ : ℝ → ℝ} (hφm : Measurable φ) {C : ℝ} (hφ : ∀ u, |φ u| ≤ C)
    (f : Lp ℝ 1 unifP) : intAgainst φ f = ∫ u, φ u * f u ∂unifP := by
  rw [intAgainst, dite_eq_left ⟨hφm, C, hφ⟩]
  rfl

theorem abs_intAgainst_le {φ : ℝ → ℝ} (hφm : Measurable φ) {C : ℝ} (hφ : ∀ u, |φ u| ≤ C)
    (f : Lp ℝ 1 unifP) : |intAgainst φ f| ≤ C * ‖f‖ := by
  rw [intAgainst_apply hφm hφ, ← Real.norm_eq_abs]
  exact norm_integral_mul_le hφ f

section Law

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- `∫_0^1 |ψ_x - ψ_0| = |K(x)|`: on `(0, 1)`, `ψ_x - ψ_0 = x ∧ Q - 0 ∧ Q` has the sign of `x`,
and its integral is `∫_0^x (1 - F) = K(x)`. -/
private theorem integral_abs_psiL_sub_psiL_zero (x : ℝ) :
    ∫ u, |psiL μ x u - psiL μ 0 u| ∂unifP = |intSurvivalFn (cdf μ) x| := by
  have hF := isCDF_cdf μ
  have hK : ∫ u in Ioo 0 1, (min x (quantileFn (cdf μ) u) -
      min 0 (quantileFn (cdf μ) u)) = intSurvivalFn (cdf μ) x := by
    rw [integral_min_quantile_eq hF x le_rfl, intSurvivalFn]
    exact intervalIntegral.integral_congr fun t _ => max_eq_left (sub_nonneg.mpr (hF.le_one t))
  have hcongr : ∫ u, |psiL μ x u - psiL μ 0 u| ∂unifP =
      ∫ u in Ioo 0 1, |min x (quantileFn (cdf μ) u) - min 0 (quantileFn (cdf μ) u)| :=
    setIntegral_congr_fun measurableSet_Ioo fun u hu => by
      rw [psiL_of_mem hu, psiL_of_mem hu, sub_sub_sub_cancel_right]
  rw [hcongr, ← hK]
  rcases le_total 0 x with hx | hx
  · have hnn : ∀ u, 0 ≤ min x (quantileFn (cdf μ) u) - min 0 (quantileFn (cdf μ) u) :=
      fun u => sub_nonneg.mpr (min_le_min hx le_rfl)
    simp_rw [abs_of_nonneg (hnn _)]
    exact (abs_of_nonneg (integral_nonneg hnn)).symm
  · have hnp : ∀ u, min x (quantileFn (cdf μ) u) - min 0 (quantileFn (cdf μ) u) ≤ 0 :=
      fun u => sub_nonpos.mpr (min_le_min hx le_rfl)
    simp_rw [abs_of_nonpos (hnp _)]
    rw [integral_neg, abs_of_nonpos (integral_nonpos hnp)]

/-- `∫_0^1 |φ ψ_x| ≤ C (|K(x)| + ∫_0^1 |ψ_0|)`. -/
private theorem integral_abs_mul_psiL_le (hW : CondW μ) {φ : ℝ → ℝ} (hφm : Measurable φ)
    {C : ℝ} (hφ : ∀ u, |φ u| ≤ C) (x : ℝ) :
    ∫ u, |φ u * psiL μ x u| ∂unifP ≤
      C * (|intSurvivalFn (cdf μ) x| + ∫ u, |psiL μ 0 u| ∂unifP) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hφ 0)
  have hx := memLp_one_iff_integrable.mp (memLp_psiL hW x)
  have h0 := memLp_one_iff_integrable.mp (memLp_psiL hW 0)
  have hsub : Integrable (fun u => |psiL μ x u - psiL μ 0 u|) unifP :=
    (hx.sub h0).abs
  rw [← integral_abs_psiL_sub_psiL_zero x, ← integral_add hsub h0.abs,
    ← integral_const_mul]
  refine integral_mono (integrable_mul_of_bdd hφm hφ hx).abs
    (((hx.sub h0).abs.add h0.abs).const_mul C) fun u => ?_
  have h1 := abs_add_le (psiL μ x u - psiL μ 0 u) (psiL μ 0 u)
  rw [sub_add_cancel] at h1
  calc |φ u * psiL μ x u| = |φ u| * |psiL μ x u| := abs_mul _ _
    _ ≤ C * |psiL μ x u| := mul_le_mul_of_nonneg_right (hφ u) (abs_nonneg _)
    _ ≤ C * (|psiL μ x u - psiL μ 0 u| + |psiL μ 0 u|) :=
        mul_le_mul_of_nonneg_left h1 hC

/-- `x ↦ ∫_0^1 φ ψ_x` is measurable. -/
private theorem measurable_integral_mul_psiL {φ : ℝ → ℝ} (hφm : Measurable φ) :
    Measurable fun x => ∫ u, φ u * psiL μ x u ∂unifP := by
  have hj : StronglyMeasurable fun p : ℝ × ℝ => φ p.2 * psiL μ p.1 p.2 :=
    ((hφm.comp measurable_snd).mul (measurable_uncurry_psiL μ)).stronglyMeasurable
  exact (hj.integral_prod_right' (ν := unifP)).measurable

end Law

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} {X : ℕ → Ω → ℝ}

/-- **The one-dimensional marginals of the limit in `L¹(0, 1)`.** For an i.i.d. sample with law
`μ` satisfying `E[X₋²] < ∞` and (R2), if `W_n ⇝ ν` in `L¹(0, 1)`, then for every bounded
measurable `φ` the law of `f ↦ ∫_0^1 φ f` under `ν` is `N(0, Var ∫_0^1 φ ψ_{X_1})`. -/
theorem map_intAgainst_eq_gaussianReal (hX : IIDSample μ P X) (h2 : LeftSecondMoment μ)
    (hC2 : CondC2 μ) {ν : Measure (Lp ℝ 1 unifP)} [IsProbabilityMeasure ν]
    (hconv : TendstoInDistribution (fun n ω => iqProcL1 μ (fun i => X i ω) n) atTop id
      (fun _ => P) ν)
    {φ : ℝ → ℝ} (hφm : Measurable φ) {C : ℝ} (hφ : ∀ u, |φ u| ≤ C) :
    ν.map (intAgainst φ) =
      gaussianReal 0
        (Var[fun ω => ∫ u in Ioo 0 1, φ u * psiL μ (X 0 ω) u; P]).toNNReal := by
  classical
  have := hX.isProbabilityMeasure
  have hW : CondW μ := condW_of_condC2 h2 hC2
  obtain ⟨hXm, hind, hid, hmap⟩ := hX
  subst hmap
  have hX : IIDSample (P.map (X 0)) P X := ⟨hXm, hind, hid, rfl⟩
  set μ := P.map (X 0) with hμdef
  have hC : 0 ≤ C := (abs_nonneg _).trans (hφ 0)
  have hK : MemLp (fun ω => intSurvivalFn (cdf μ) (X 0 ω)) 2 P :=
    (memLp_intSurvivalFn_iff (hXm 0)).mpr ⟨h2, condC2_imp_condC3 hC2⟩
  have hKint : Integrable (fun ω => intSurvivalFn (cdf μ) (X 0 ω)) P := hK.integrable one_le_two
  -- the variables `ξ_i = ∫_0^1 φ ψ_{X_i}`
  set c₀ := ∫ u, |psiL μ 0 u| ∂unifP with hc₀
  have hgm := measurable_integral_mul_psiL (μ := μ) hφm
  set ξ : ℕ → Ω → ℝ := fun i ω => ∫ u, φ u * psiL μ (X i ω) u ∂unifP with hξdef
  have hξind : iIndepFun ξ P := hind.comp _ fun _ => hgm
  have hξid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P := fun i => (hid i).comp hgm
  have hξb : ∀ i ω, |ξ i ω| ≤ C * (|intSurvivalFn (cdf μ) (X i ω)| + c₀) := fun i ω =>
    abs_integral_le_integral_abs.trans (integral_abs_mul_psiL_le hW hφm hφ (X i ω))
  have hξ2 : MemLp (ξ 0) 2 P := by
    refine ((hK.norm.add (memLp_const c₀)).const_mul C).mono'
      (hgm.comp (hXm 0)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    exact hξb 0 ω
  -- centering, by Fubini and `E ψ_{X₀}(u) = 0`
  have hmean : P[ξ 0] = 0 := by
    have hfm : AEStronglyMeasurable (fun p : Ω × ℝ => φ p.2 * psiL μ (X 0 p.1) p.2)
        (P.prod unifP) :=
      ((hφm.comp measurable_snd).mul (measurable_uncurry_psiL_comp hXm 0)).aestronglyMeasurable
    have hint : Integrable (fun p : Ω × ℝ => φ p.2 * psiL μ (X 0 p.1) p.2)
        (P.prod unifP) := by
      rw [integrable_prod_iff hfm]
      refine ⟨ae_of_all _ fun ω => integrable_mul_of_bdd hφm hφ
        (memLp_one_iff_integrable.mp (memLp_psiL hW (X 0 ω))), ?_⟩
      refine ((hKint.abs.add (integrable_const c₀)).const_mul C).mono'
        hfm.norm.integral_prod_right' (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      simp only [Real.norm_eq_abs, Pi.add_apply]
      exact integral_abs_mul_psiL_le hW hφm hφ (X 0 ω)
    have hswap := integral_integral_swap (f := fun ω u => φ u * psiL μ (X 0 ω) u) hint
    simp only [hξdef]
    rw [hswap]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hz : ∫ ω, psiL μ (X 0 ω) u ∂P = 0 := by
      have hmψ : Measurable fun y => psiL μ y u :=
        (measurable_uncurry_psiL μ).comp (measurable_id.prodMk measurable_const)
      have hmap := integral_map (μ := P) (hXm 0).aemeasurable hmψ.aestronglyMeasurable
      rw [← hmap]
      exact (integrable_psiL_and_integral_eq_zero hW.1 hu).2
    rw [Pi.zero_apply, integral_const_mul, hz, mul_zero]
  set γ := gaussianReal 0 Var[ξ 0; P].toNNReal with hγdef
  -- the central limit theorem for the linear part
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub (P' := γ) (Y := id) HasLaw.id hξ2
    hξind hξid
  have hlin : ∀ n ω, intAgainst φ (linL1 μ (fun i => X i ω) n) =
      (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, ξ i ω := by
    intro n ω
    rw [linL1, map_smul, map_sum, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intAgainst_apply hφm hφ, psiL1_eq hW]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_psiL hW (X i ω)).coeFn_toLp] with u hu
    rw [hu]
  -- the functional applied to `W_n`
  set Y : ℕ → Ω → ℝ := fun n ω => intAgainst φ (iqProcL1 μ (fun i => X i ω) n) with hYdef
  have hYm : ∀ n, AEMeasurable (Y n) P := fun n =>
    ((intAgainst φ).continuous.measurable.comp (measurable_iqProcL1 μ hXm n)).aemeasurable
  -- the remainder is small
  have h3 := tendstoInMeasure_iqProcL1_sub_linL1 hX hW hC2
  have hsmall : TendstoInMeasure P (Y - fun (n : ℕ) ω =>
      (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, ξ k ω - n * P[ξ 0])) atTop 0 := by
    rw [tendstoInMeasure_iff_norm] at h3 ⊢
    intro ε hε
    have hε' : 0 < ε / (C + 1) := div_pos hε (by linarith)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h3 (ε / (C + 1)) hε') (fun n => bot_le) (fun n => measure_mono fun ω hω => ?_)
    simp only [mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply, sub_zero] at hω ⊢
    set D := iqProcL1 μ (fun i => X i ω) n - linL1 μ (fun i => X i ω) n
    have hD : Y n ω - (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, ξ k ω - n * P[ξ 0]) =
        intAgainst φ D := by
      rw [map_sub, hlin n ω, hmean, mul_zero, sub_zero]
    rw [hD, Real.norm_eq_abs] at hω
    have h := abs_intAgainst_le hφm hφ D
    rw [div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg D]
  -- Slutsky's lemma
  have hY := tendstoInDistribution_of_tendstoInMeasure_sub Y id hclt hsmall hYm
  -- the continuous mapping theorem
  have hY' := hconv.continuous_comp (intAgainst φ).continuous
  have e := tendsto_nhds_unique hY'.tendsto hY.tendsto
  have e' := congrArg Subtype.val e
  simpa [Measure.map_id] using e'

end QuantileProcess.IntegratedQuantile
