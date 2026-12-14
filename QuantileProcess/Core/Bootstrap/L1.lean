/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.Core.CLT.L1Pregaussian
import QuantileProcess.Core.Bootstrap.Mean
import QuantileProcess.Core.Empirical.Sample
import QuantileProcess.External.Discharge.BanachBootstrap

/-!
# The bootstrap of normalized sums in `L¹(μ)` for pregaussian kernels

This file proves the `L¹(μ)` case of `BanachBootstrap` (`banachBootstrap_l1`) for random
elements `ψ(X_i) = [k(X_i, ·)]` given by a jointly measurable pregaussian kernel, the setting of
`L1PregaussianCLT`, together with resampling moment bounds and `d_BL` bounds under Lipschitz
maps used elsewhere.

Proof of `banachBootstrap_l1`. The rescaled kernels `k(x, s) σ(s)^{-1/2}`,
`σ(s) = (E k(X₁, s)²)^{1/2}`, define a measurable `w : ℝ → L²(μ)` with `E‖w(X₁)‖² < ∞` and
weak mean zero, and `ψ(X_i) = M w(X_i)` a.s. for the bounded linear map `M h = σ^{1/2} h`
(`Core/CLT/L1Pregaussian.lean`). Hence `Z_i = M w(X_i)` is an i.i.d. sequence of measurable
random elements of the separable Banach space `L¹(μ)` with `E‖Z₁‖² < ∞` and `E Z₁ = 0`, whose
normalized sums converge in distribution to `ν` (they agree a.s. with those of `ψ(X_i)`). The
almost sure bootstrap central limit theorem in a separable Banach space (Giné and Zinn 1990,
*Ann. Probab.* 18, Thm 2.4, p. 857, and Remark 2.5, p. 860), proved as
`EmpiricalProcess.ae_tendsto_dBL_banachBootLaw` in the empirical-process package, applies to
the `Z_i`; the bootstrap sums of `Z_i` and `ψ(X_i)` coincide outside one null set, and Efron's
bootstrap law of the package is `bootLaw` (`External.core_bootLaw_eq_banachBootLaw`).
-/

namespace QuantileProcess.Core

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

/-! ### Resampling moments in a Hilbert space -/

section HilbertMoments

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The bootstrap sum `n^{-1/2} ∑_{j<n} (y_{I_j} - y_j)`. -/
noncomputable def BootstrapL1.sum {E : Type*} [AddCommGroup E] [Module ℝ E] (y : ℕ → E) (n : ℕ)
    (I : Fin n → Fin n) : E :=
  (√(n : ℝ))⁻¹ • ∑ j : Fin n, (y (I j) - y j)

theorem BootstrapL1.map_unifLaw {W B C : Type*} [Fintype W] [MeasurableSpace B] [MeasurableSpace C]
    (f : W → B) {S : B → C} (hS : Measurable S) :
    (unifLaw f).map S = unifLaw (S ∘ f) := by
  ext s hs
  rw [Measure.map_apply hS hs]
  simp only [unifLaw, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ (hS hs), Function.comp_apply]
  rfl

theorem BootstrapL1.bootMean_inner_eq_zero {n : ℕ} {j j' : Fin n} (h : j' ≠ j) (u : Fin n → H)
    (hu : ∑ i, u i = 0) : bootMean n (fun I => ⟪u (I j), u (I j')⟫_ℝ) = 0 := by
  have hs : ∑ I : Fin n → Fin n, ⟪u (I j), u (I j')⟫_ℝ = 0 := by
    rw [← (Equiv.funSplitAt j (Fin n)).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_eq_zero fun I' _ => ?_
    simp only [Equiv.funSplitAt_symm_apply, h, dite_false, dite_true]
    rw [← sum_inner, hu, inner_zero_left]
  rw [bootMean, hs, mul_zero]

theorem BootstrapL1.bootMean_norm_sq {n : ℕ} (hn : 0 < n) (u : Fin n → H) (hu : ∑ i, u i = 0) :
    bootMean n (fun I => ‖(√(n : ℝ))⁻¹ • ∑ j, u (I j)‖ ^ 2) = (n : ℝ)⁻¹ * ∑ i, ‖u i‖ ^ 2 := by
  have e : ∀ I : Fin n → Fin n, ‖(√(n : ℝ))⁻¹ • ∑ j, u (I j)‖ ^ 2 =
      (n : ℝ)⁻¹ * ∑ j, ∑ j', ⟪u (I j), u (I j')⟫_ℝ := by
    intro I
    rw [norm_smul, mul_pow, ← real_inner_self_eq_norm_sq (∑ j, u (I j)), sum_inner]
    simp_rw [inner_sum]
    rw [Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp_rw [e]
  rw [bootMean_const_mul, bootMean_finsetSum]
  have hdiag : ∀ j : Fin n, bootMean n (fun I => ∑ j', ⟪u (I j), u (I j')⟫_ℝ) =
      (n : ℝ)⁻¹ * ∑ i, ‖u i‖ ^ 2 := by
    intro j
    rw [bootMean_finsetSum, Finset.sum_eq_single j
      (fun j' _ hj' => BootstrapL1.bootMean_inner_eq_zero hj' u hu)
      (fun h => absurd (Finset.mem_univ j) h)]
    simp_rw [real_inner_self_eq_norm_sq]
    exact bootMean_apply hn j (fun i => ‖u i‖ ^ 2)
  simp only [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

theorem BootstrapL1.sum_norm_sub_mean_le {n : ℕ} (b : Fin n → H) :
    ∑ i, ‖b i - (n : ℝ)⁻¹ • ∑ k, b k‖ ^ 2 ≤ ∑ i, ‖b i‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set c := (n : ℝ)⁻¹ • ∑ k, b k with hc
  have hsum : ∑ k, b k = (n : ℝ) • c := by
    rw [hc, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_smul]
  have h2 : ∑ i, ⟪b i, c⟫_ℝ = n * ‖c‖ ^ 2 := by
    rw [← sum_inner, hsum, real_inner_smul_left, real_inner_self_eq_norm_sq]
  calc ∑ i, ‖b i - c‖ ^ 2 = ∑ i, (‖b i‖ ^ 2 - 2 * ⟪b i, c⟫_ℝ + ‖c‖ ^ 2) := by
        simp_rw [norm_sub_sq_real]
    _ = ∑ i, ‖b i‖ ^ 2 - 2 * ∑ i, ⟪b i, c⟫_ℝ + n * ‖c‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ _ := by
        rw [h2]
        have : (0 : ℝ) ≤ n * ‖c‖ ^ 2 := by positivity
        linarith

/-- `E*‖A S_n^*‖² ≤ n⁻¹ ∑_{i<n} ‖A y_i‖²`. -/
theorem BootstrapL1.bootMean_norm_sq_le {n : ℕ} (hn : 0 < n) (y : ℕ → H) (A : H →L[ℝ] H) :
    bootMean n (fun I => ‖A (BootstrapL1.sum y n I)‖ ^ 2) ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖A (y i)‖ ^ 2 := by
  set b : Fin n → H := fun i => A (y i) with hb
  set c := (n : ℝ)⁻¹ • ∑ k, b k with hc
  set u : Fin n → H := fun i => b i - c with hu
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnc : (n : ℝ) • c = ∑ k, b k := by rw [hc, smul_smul, mul_inv_cancel₀ hn', one_smul]
  have hu0 : ∑ i, u i = 0 := by
    simp only [hu, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, hnc, sub_self]
  have hrepr : ∀ I : Fin n → Fin n, A (BootstrapL1.sum y n I) = (√(n : ℝ))⁻¹ • ∑ j, u (I j) := by
    intro I
    simp only [BootstrapL1.sum, map_smul, map_sum, map_sub]
    congr 1
    simp only [hu, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, hnc]
  simp_rw [hrepr]
  rw [BootstrapL1.bootMean_norm_sq hn u hu0]
  exact mul_le_mul_of_nonneg_left (BootstrapL1.sum_norm_sub_mean_le b)
    (inv_nonneg.2 (Nat.cast_nonneg _))

theorem BootstrapL1.integral_bootLaw {n : ℕ} {B : Type*} [TopologicalSpace B] [MeasurableSpace B]
    [OpensMeasurableSpace B] (T : (Fin n → Fin n) → B) {g : B → ℝ} (hg : Continuous g) :
    ∫ x, g x ∂(bootLaw n T) = bootMean n (fun I => g (T I)) :=
  integral_unifLaw T hg

end HilbertMoments

/-! ### The case `L¹(μ)` -/

section L1

attribute [local instance] L1CLT.l2Borel L1CLT.l2BorelSpace L1CLT.fact_two_ne_top

attribute [local instance] fact_one_ne_top

/-- **`BanachBootstrap` in `L¹(μ)` for pregaussian kernels.** Let `X_i` be i.i.d. real random
variables and `k : ℝ → ℝ → ℝ` jointly measurable with `k(x, ·) ∈ L¹(μ)`, pointwise mean zero
`E k(X₁, s) = 0` for `μ`-a.e. `s`, and the pregaussian condition
`∫ (E k(X₁, s)²)^{1/2} dμ(s) < ∞`. If the normalized sums of `ψ(X_i) = [k(X_i, ·)] ∈ L¹(μ)`
converge in distribution to `ν`, then almost surely the bootstrap laws of
`n^{-1/2} ∑_{j<n} (ψ(X_{I_j}) - ψ(X_j))` converge to `ν` in `d_BL`. -/
theorem banachBootstrap_l1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (μ : Measure ℝ) [SigmaFinite μ] {law : Measure ℝ}
    (X : ℕ → Ω → ℝ) (hS : IIDSample law P X) (k : ℝ → ℝ → ℝ)
    (hk : Measurable (Function.uncurry k)) (hkL : ∀ x, MemLp (k x) 1 μ)
    (hmean : ∀ᵐ s ∂μ, Integrable (fun ω => k (X 0 ω) s) P ∧ ∫ ω, k (X 0 ω) s ∂P = 0)
    (hpg : ∫⁻ s, (∫⁻ ω, ENNReal.ofReal (k (X 0 ω) s ^ 2) ∂P) ^ ((1 : ℝ) / 2) ∂μ < ∞)
    (ν : Measure (Lp ℝ 1 μ)) [IsProbabilityMeasure ν]
    (hclt : TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ •
      ∑ i ∈ Finset.range n, (hkL (X i ω)).toLp (k (X i ω))) atTop id (fun _ => P) ν) :
    ∀ᵐ ω ∂P, Tendsto (fun n => dBL (bootLaw n fun I : Fin n → Fin n => (√(n : ℝ))⁻¹ •
      ∑ j : Fin n, ((hkL (X (I j) ω)).toLp (k (X (I j) ω)) - (hkL (X j ω)).toLp (k (X j ω)))) ν)
      atTop (𝓝 0) := by
  obtain ⟨hX, hind, hid, -⟩ := hS
  set P' : Measure ℝ := P.map (X 0) with hP'
  have : IsProbabilityMeasure P' := inferInstance
  set g' : ℕ → ℝ → ℝ → ℝ := fun _ x => k x with hg'
  have hgm : ∀ i, Measurable (Function.uncurry (g' i)) := fun _ => hk
  have hks : ∀ s, Measurable fun x => k x s := fun s =>
    hk.comp (measurable_id.prodMk measurable_const)
  have hkm : Measurable k := measurable_pi_iff.2 hks
  have hid' : ∀ i, IdentDistrib (g' i) (g' 0) P' P' := fun _ => IdentDistrib.refl hkm.aemeasurable
  have hpg' : ∫⁻ s, (∫⁻ x, ENNReal.ofReal (g' 0 x s ^ 2) ∂P') ^ ((1 : ℝ) / 2) ∂μ < ∞ := by
    refine lt_of_eq_of_lt ?_ hpg
    congr 1
    funext s
    congr 1
    exact lintegral_map ((hks s).pow_const 2).ennreal_ofReal (hX 0)
  have hmean' : ∀ᵐ s ∂μ, Integrable (fun x => g' 0 x s) P' ∧ ∫ x, g' 0 x s ∂P' = 0 := by
    filter_upwards [hmean] with s hs
    refine ⟨(integrable_map_measure (hks s).aestronglyMeasurable (hX 0).aemeasurable).2 hs.1, ?_⟩
    rw [hP', integral_map (hX 0).aemeasurable (hks s).aestronglyMeasurable]
    exact hs.2
  set w : ℝ → Lp ℝ 2 μ := L1CLT.psiLp P' μ g' 0 with hw
  have hwm : Measurable w := L1CLT.measurable_psiLp hgm 0
  set Y : ℕ → Ω → Lp ℝ 2 μ := fun i ω => w (X i ω) with hY
  have hYm : ∀ i, Measurable (Y i) := fun i => hwm.comp (hX i)
  have hindY : iIndepFun Y P := hind.comp (fun _ => w) (fun _ => hwm)
  have hidY : ∀ i, IdentDistrib (Y i) (Y 0) P P := fun i => (hid i).comp hwm
  have h2 : MemLp (Y 0) 2 P :=
    (memLp_map_measure_iff hwm.aestronglyMeasurable (hX 0).aemeasurable).1
      (L1CLT.memLp_psiLp hgm hid' hpg' 0)
  have h0 : ∀ h, ∫ ω, ⟪h, Y 0 ω⟫_ℝ ∂P = 0 := by
    intro h
    have := L1CLT.psi_mean hgm hid' hmean' hpg' h
    have e := integral_map (μ := P) (hX 0).aemeasurable
      (((continuous_const.inner continuous_id).measurable.comp hwm).aestronglyMeasurable :
        AEStronglyMeasurable (fun x => ⟪h, w x⟫_ℝ) P')
    exact e.symm.trans this
  set Mop : Lp ℝ 2 μ →L[ℝ] Lp ℝ 1 μ := (ContinuousLinearMap.mul ℝ ℝ).holderL μ 2 2 1
    ((L1CLT.memLp_sqrt_sd hgm hpg').toLp _) with hMop
  have hZ : ∀ i, ∀ᵐ ω ∂P, (hkL (X i ω)).toLp (k (X i ω)) = Mop (Y i ω) := by
    intro i
    have h1 := L1CLT.toLp_eq hgm hid' hpg' (fun _ x => hkL x) 0
    have h1' : ∀ᵐ x ∂(P.map (X i)), (hkL x).toLp (k x) = Mop (w x) := by
      rw [(hid i).map_eq]; exact h1
    exact ae_of_ae_map (hX i).aemeasurable h1'
  set Z : ℕ → Ω → Lp ℝ 1 μ := fun i ω => Mop (Y i ω) with hZdef
  have hZm : ∀ i, Measurable (Z i) := fun i => Mop.continuous.measurable.comp (hYm i)
  have hZind : iIndepFun Z P := hindY.comp (fun _ => Mop) fun _ => Mop.continuous.measurable
  have hZid : ∀ i, IdentDistrib (Z i) (Z 0) P P :=
    fun i => (hidY i).comp Mop.continuous.measurable
  have hZ2 : MemLp (Z 0) 2 P := Mop.comp_memLp' h2
  have hZ0 : ∫ ω, Z 0 ω ∂P = 0 := by
    have hint1 : Integrable (Y 0) P := h2.integrable one_le_two
    have hY0 : ∫ ω, Y 0 ω ∂P = 0 := by
      have := h0 (∫ ω, Y 0 ω ∂P)
      rw [integral_inner hint1] at this
      exact inner_self_eq_zero.1 this
    simp only [hZdef]
    rw [ContinuousLinearMap.integral_comp_comm _ hint1, hY0, map_zero]
  -- the normalized sums of the `Z_i` converge in distribution to `ν`
  have hsum : ∀ n ω, EmpiricalProcess.banachSum (∫ ω, Z 0 ω ∂P) (fun i : Fin n => Z i ω) =
      (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, Z i ω := by
    intro n ω
    rw [EmpiricalProcess.banachSum, hZ0, Finset.sum_range]
    simp only [sub_zero]
  have hSm : ∀ n : ℕ, Measurable fun ω => (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, Z i ω :=
    fun n => (measurable_const_smul _).comp (Finset.measurable_fun_sum _ fun i _ => hZm i)
  have hclt' : TendstoInDistribution
      (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, Z i ω) atTop id (fun _ => P) ν := by
    refine hclt.congr (fun n => ?_) (Filter.EventuallyEq.refl _ _)
    filter_upwards [ae_all_iff.2 hZ] with ω hω
    simp only [hω, hZdef]
  have hweak : EmpiricalProcess.WeakConv (fun _ : ℕ => P)
      (fun n ω => EmpiricalProcess.banachSum (∫ ω, Z 0 ω ∂P) (fun i : Fin n => Z i ω)) atTop
      ν := by
    simp only [hsum]
    have h := (EmpiricalProcess.weakConv_iff_tendstoInDistribution (l := atTop)
      (μ := fun _ : ℕ => P) hSm (μ' := ν) measurable_id).2 hclt'
    rwa [Measure.map_id] at h
  filter_upwards [EmpiricalProcess.ae_tendsto_dBL_banachBootLaw hZm hZind hZid hZ2 hweak,
    ae_all_iff.2 hZ] with ω hω hZω
  refine hω.congr fun n => ?_
  rw [← External.core_bootLaw_eq_banachBootLaw]
  simp only [hZω, hZdef]

end L1

/-! ### `d_BL` under Lipschitz maps -/

section DBL

variable {B C : Type*} [PseudoMetricSpace B] [MeasurableSpace B] [OpensMeasurableSpace B]
  [PseudoMetricSpace C] [MeasurableSpace C] [BorelSpace C]

/-- For a `K`-Lipschitz map `g`, `d_BL(μ ∘ g⁻¹, ν ∘ g⁻¹) ≤ max 1 K · d_BL(μ, ν)`. -/
theorem dBL_map_le {g : B → C} {K : ℝ≥0} (hg : LipschitzWith K g) (μ ν : Measure B)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    dBL (μ.map g) (ν.map g) ≤ max 1 (K : ℝ) * dBL μ ν := by
  have hgm : Measurable g := hg.continuous.measurable
  have hM : 0 < max 1 (K : ℝ) := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine Real.iSup_le (fun f => ?_) (mul_nonneg hM.le (dBL_nonneg _ _))
  obtain ⟨hb, hl⟩ := f.2
  have hfc : Continuous (f : C → ℝ) := hl.continuous
  have hh : (fun x => (max 1 (K : ℝ))⁻¹ * (f : C → ℝ) (g x)) ∈ BL1 B := by
    refine ⟨fun x => ?_, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    · rw [abs_mul, abs_inv, abs_of_pos hM]
      calc (max 1 (K : ℝ))⁻¹ * |(f : C → ℝ) (g x)| ≤ 1 * 1 :=
            mul_le_mul (inv_le_one_of_one_le₀ (le_max_left _ _)) (hb _) (abs_nonneg _)
              zero_le_one
        _ = 1 := one_mul 1
    · rw [Real.dist_eq, ← mul_sub, abs_mul, abs_inv, abs_of_pos hM, ← Real.dist_eq,
        NNReal.coe_one, one_mul]
      have h1 := hl.dist_le_mul (g x) (g y)
      have h2 := hg.dist_le_mul x y
      rw [NNReal.coe_one, one_mul] at h1
      rw [inv_mul_le_iff₀ hM]
      calc dist ((f : C → ℝ) (g x)) ((f : C → ℝ) (g y)) ≤ K * dist x y := h1.trans h2
        _ ≤ max 1 (K : ℝ) * dist x y :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
  have e1 : ∫ y, (f : C → ℝ) y ∂(μ.map g) = ∫ x, (f : C → ℝ) (g x) ∂μ :=
    integral_map hgm.aemeasurable hfc.aestronglyMeasurable
  have e2 : ∫ y, (f : C → ℝ) y ∂(ν.map g) = ∫ x, (f : C → ℝ) (g x) ∂ν :=
    integral_map hgm.aemeasurable hfc.aestronglyMeasurable
  have h := abs_integral_sub_le_dBL (μ := μ) (ν := ν) hh
  rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul, abs_inv, abs_of_pos hM,
    inv_mul_le_iff₀ hM] at h
  rw [e1, e2]
  exact h

/-- `d_BL` of bootstrap laws under a Lipschitz map. -/
theorem dBL_bootLaw_map_le {g : B → C} {K : ℝ≥0} (hg : LipschitzWith K g) (n : ℕ)
    (T : (Fin n → Fin n) → B) (ν : Measure B) [IsProbabilityMeasure ν] :
    dBL (bootLaw n fun I => g (T I)) (ν.map g) ≤ max 1 (K : ℝ) * dBL (bootLaw n T) ν := by
  have e : (bootLaw n fun I => g (T I)) = (bootLaw n T).map g :=
    (BootstrapL1.map_unifLaw T hg.continuous.measurable).symm
  rw [e]
  exact dBL_map_le hg _ _

end DBL

end QuantileProcess.Core
