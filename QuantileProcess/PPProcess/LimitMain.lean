/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.PPProcess.LimitIdent
import QuantileProcess.PPProcess.Main
import QuantileProcess.External.Discharge.TiedDownSheet

/-!
# The limit of the P–P process as `B₁ ∘ R - r B₂` (Theorem 2, explicit form)

Let `C` be a copula for `(X_i, Y_i)`: `P(X_i ≤ x, Y_i ≤ y) = C(F(x), G(y))`. Let `S` be a tied-down
Brownian sheet with intensity `C`, and `B₁(u) = S(u, 1)`, `B₂(v) = S(1, v)`. If `R` is absolutely
continuous, then

  `√n (R_n - R) → B₁ ∘ R - r B₂` in distribution in `L¹(0, 1)` (`tendstoInDistribution_ppProcN_sheet`).

The bootstrap is consistent for the same limit (`tendstoInMeasure_dBL_ppBoot_sheet`).

`B₁` and `B₂` have the covariance of Brownian bridges (`IsLimitPair`); a version tied down at
every path is `sheetBridge`. This holds for every copula of `(X_i, Y_i)` and every such sheet, so the law of the limit does not
depend on these choices even when the copula is not unique (`map_limitL1_sheet_eq`).
`exists_tendstoInDistribution_ppProcN_sheet` obtains a sheet from the existence of tied-down
Brownian sheets (`TiedDownSheetExists`, proved as `External.tiedDownSheetExists`).

The proof identifies the Gaussian limit `ν` of Theorem 2: for every `L ∈ L¹(0, 1)*`,
`ν ∘ L⁻¹ = N(0, E L(ψ(X₁, Y₁))²)` by the scalar central limit theorem (`map_dual_eq_gaussianReal`),
and the law of `B₁ ∘ R - r B₂` has the same projections (`map_limitL1_eq`). The Brownian bridge
needed by Theorem 2 is built from the sheet (`isBrownianBridge_of_sheet`), so no separate
bridge is needed.
-/

namespace QuantileProcess.PPProcess

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
  QuantileProcess.QuantileL1 Complex
open scoped ENNReal

/-! ### A Brownian bridge from a tied-down sheet -/

section SheetBridge

variable {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {C : ℝ → ℝ → ℝ} (hCop : External.IsCopula C) {S : ℝ → ℝ → Ω' → ℝ}
  (hS : External.IsTiedDownSheet C S P')

include hS in
theorem sheet_memLp_two {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) : MemLp (S u v) 2 P' :=
  (hS.gaussian.hasGaussianLaw_eval (t := (⟨u, hu⟩, ⟨v, hv⟩))).memLp_two

include hS in
theorem sheet_ae_eq_zero {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (h : C u v - C u v * C u v = 0) : S u v =ᵐ[P'] 0 := by
  have h2 := sheet_memLp_two hS hu hv
  have hsq : ∫ ω, S u v ω ^ 2 ∂P' = 0 := by
    simp_rw [sq]; rw [hS.integral_mul u hu v hv u hu v hv, min_self, min_self, h]
  rw [integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) h2.integrable_sq] at hsq
  filter_upwards [hsq] with ω hω
  exact pow_eq_zero_iff (n := 2) two_ne_zero |>.mp hω

/-- `B(t) = S(t, 1) - (1 - t) S(0, 1) - t S(1, 1)`, a version of `S(·, 1)` tied down pathwise. -/
noncomputable def sheetBridge (S : ℝ → ℝ → Ω' → ℝ) (t : ℝ) (ω : Ω') : ℝ :=
  S t 1 ω - (1 - t) * S 0 1 ω - t * S 1 1 ω

include hCop hS in
theorem sheetBridge_ae_eq (t : ℝ) : sheetBridge S t =ᵐ[P'] S t 1 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e0 := sheet_ae_eq_zero hS h0 h1 (by rw [isCopula_apply_one_right hCop h0]; ring)
  have e1 := sheet_ae_eq_zero hS h1 h1 (by rw [isCopula_apply_one_right hCop h1]; ring)
  filter_upwards [e0, e1] with ω a0 a1
  simp only [sheetBridge, a0, a1, Pi.zero_apply]
  ring

include hCop hS in
/-- A tied-down Brownian sheet yields a Brownian bridge (tied down at every path). -/
theorem isBrownianBridge_of_sheet : IsBrownianBridge (sheetBridge S) P' := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨fun t => ((hS.measurable t 1).sub (measurable_const.mul (hS.measurable 0 1))).sub
      (measurable_const.mul (hS.measurable 1 1)), ?_, fun t ht => ?_, fun s hs t ht => ?_,
    fun ω => ?_, fun ω => by simp [sheetBridge], fun ω => by simp [sheetBridge]⟩
  · exact (hS.gaussian.comp_right fun t : Icc (0 : ℝ) 1 => (t, (⟨1, h1⟩ : Icc (0 : ℝ) 1))).congr
      fun t => (sheetBridge_ae_eq hCop hS t).symm
  · rw [integral_congr_ae (sheetBridge_ae_eq hCop hS t)]
    exact hS.integral_eq_zero t ht 1 h1
  · have hm : (fun ω => sheetBridge S s ω * sheetBridge S t ω) =ᵐ[P']
        fun ω => S s 1 ω * S t 1 ω := by
      filter_upwards [sheetBridge_ae_eq hCop hS s, sheetBridge_ae_eq hCop hS t] with ω a b
      rw [a, b]
    rw [integral_congr_ae hm, hS.integral_mul s hs 1 h1 t ht 1 h1, min_self,
      isCopula_apply_one_right hCop ⟨le_min hs.1 ht.1, (min_le_left _ _).trans hs.2⟩,
      isCopula_apply_one_right hCop hs, isCopula_apply_one_right hCop ht]
  · have hc := (hS.continuousOn ω).comp (continuous_id.prodMk continuous_const).continuousOn
      fun t ht => (⟨ht, h1⟩ : (t, (1 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    exact (hc.sub ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)).sub
      (continuousOn_id.mul continuousOn_const)

end SheetBridge

/-! ### The projections of the Gaussian limit of Theorem 2 -/

section Projections

variable {μX μY : Measure ℝ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
  (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1)

theorem toLp_psi_eq_psiAL (x y : ℝ) :
    (memLp_psi hR x y).toLp (psi μX μY x y) = psiAL hR 1 (x, y) :=
  MemLp.toLp_congr _ _ (ae_of_all _ fun u => psi_eq_psiA μX μY x y u)

theorem dual_linN (L : StrongDual ℝ L1Unit) (x y : ℕ → ℝ) (n : ℕ) :
    L (linN hR x y n) = (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, L (psiAL hR 1 (x i, y i)) := by
  simp only [linN, map_smul, map_sum, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [toLp_psi_eq_psiAL]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] [IsProbabilityMeasure P] in
theorem IIDPairSample.map_pair_fst (h : IIDPairSample μX μY P X Y) :
    (P.map fun ω => (X 0 ω, Y 0 ω)).map Prod.fst = μX := by
  rw [Measure.map_map measurable_fst (h.measurable_pair 0)]; exact h.map_fst

omit [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] [IsProbabilityMeasure P] in
theorem IIDPairSample.map_pair_snd (h : IIDPairSample μX μY P X Y) :
    (P.map fun ω => (X 0 ω, Y 0 ω)).map Prod.snd = μY := by
  rw [Measure.map_map measurable_snd (h.measurable_pair 0)]; exact h.map_snd

/-- **The projections of the Gaussian limit**: if `L_n = n^{-1/2} ∑ ψ(X_i, Y_i) → ν`, then
`ν ∘ L⁻¹ = N(0, E L(ψ(X₁, Y₁))²)` for every `L ∈ L¹(0, 1)*`. -/
theorem map_dual_eq_gaussianReal (h : IIDPairSample μX μY P X Y) {ν : Measure L1Unit}
    [IsProbabilityMeasure ν]
    (hlin : TendstoInDistribution (fun n ω => linN hR (fun i => X i ω) (fun i => Y i ω) n)
      atTop id (fun _ => P) ν) (L : StrongDual ℝ L1Unit) :
    ν.map L = gaussianReal 0
      (∫ q, L (psiAL hR 1 q) ^ 2 ∂(P.map fun ω => (X 0 ω, Y 0 ω))).toNNReal := by
  set π := P.map fun ω => (X 0 ω, Y 0 ω)
  set g : ℝ × ℝ → ℝ := fun q => L (psiAL hR 1 q)
  have hg : Measurable g := measurable_dual_psiAL hR L 1
  set ξ : ℕ → Ω → ℝ := fun i ω => g (X i ω, Y i ω) with hξ
  have hξm : ∀ i, Measurable (ξ i) := fun i => hg.comp (h.measurable_pair i)
  have hind : iIndepFun ξ P := h.indep.comp (fun _ => g) fun _ => hg
  have hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P := fun i => (h.identDistrib i).comp hg
  have hbd : ∀ q, |g q| ≤ ‖L‖ * (|(1 : ℝ)| + 1) := fun q =>
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_psiAL_le hR 1 q) (norm_nonneg _))
  have h2 : MemLp (ξ 0) 2 P := MemLp.of_bound (hξm 0).aestronglyMeasurable _
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hbd _)
  have hmean : ∫ ω, ξ 0 ω ∂P = 0 := by
    rw [show ∫ ω, ξ 0 ω ∂P = ∫ q, g q ∂π from
      (integral_map (h.measurable_pair 0).aemeasurable hg.aestronglyMeasurable).symm]
    exact (tendsto_integral_sq_dual_psiK hR L π h.map_pair_fst h.map_pair_snd 1).2
  have hvar : Var[ξ 0; P] = ∫ q, g q ^ 2 ∂π := by
    rw [variance_of_integral_eq_zero (hξm 0).aemeasurable hmean]
    exact (integral_map (h.measurable_pair 0).aemeasurable
      (hg.pow_const 2).aestronglyMeasurable).symm
  set v := (Var[ξ 0; P]).toNNReal
  have hY : HasLaw (id : ℝ → ℝ) (gaussianReal 0 v) (gaussianReal 0 v) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub hY h2 hind hid
  simp only [hmean, mul_zero, sub_zero] at hclt
  have hcmt := hlin.continuous_comp L.continuous
  have heq : (fun n => ⇑L ∘ fun ω => linN hR (fun i => X i ω) (fun i => Y i ω) n) =
      fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, ξ k ω := by
    funext n ω
    exact dual_linN hR L _ _ n
  rw [heq] at hcmt
  have := tendstoInDistribution_unique _ hcmt hclt
  rw [← hvar]
  simpa using this

end Projections

/-! ### Theorem 2 with the explicit limit -/

section Explicit

variable {μX μY : Measure ℝ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ}

theorem tendstoInDistribution_of_map_eq {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Xn : ℕ → Ω → E} {Z : Ω' → E} (hZ : AEMeasurable Z P')
    {ν : Measure E} [IsProbabilityMeasure ν] (hν : P'.map Z = ν)
    (h : TendstoInDistribution Xn atTop id (fun _ => P) ν) :
    TendstoInDistribution Xn atTop Z (fun _ => P) P' := by
  refine ⟨h.forall_aemeasurable, hZ, ?_⟩
  have e : (⟨P'.map Z, inferInstance⟩ : ProbabilityMeasure E) = ⟨ν.map id, inferInstance⟩ :=
    Subtype.ext (by simp [hν])
  rw [e]
  exact h.tendsto

/-- **Theorem 2, explicit limit**: let `C` be a copula for `(X_i, Y_i)` and `S` a tied-down
Brownian sheet with intensity `C`. If `R` is absolutely continuous, then
`√n (R_n - R) → B₁ ∘ R - r B₂` in distribution in `L¹(0, 1)`, where `B₁(u) = S(u, 1)` and
`B₂(v) = S(1, v)`. -/
theorem tendstoInDistribution_ppProcN_sheet (h : IIDPairSample μX μY P X Y)
    (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1) {C : ℝ → ℝ → ℝ}
    (hCop : External.IsCopula C)
    (hC : ∀ x y, P.real {ω | X 0 ω ≤ x ∧ Y 0 ω ≤ y} = C (cdf μX x) (cdf μY y))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {S : ℝ → ℝ → Ω' → ℝ} (hS : External.IsTiedDownSheet C S P') :
    TendstoInDistribution (fun n ω => ppProcN μX μY (fun i => X i ω) (fun i => Y i ω) n) atTop
      (limitL1 μX μY (isLimitPair_of_sheet hCop hS).continuousOn₁
        (isLimitPair_of_sheet hCop hS).continuousOn₂ 1) (fun _ => P) P' := by
  have hP := isLimitPair_of_sheet hCop hS
  obtain ⟨ν, _, -, hlin, hconv⟩ :=
    tendstoInDistribution_ppProcN h (isBrownianBridge_of_sheet hCop hS) hR
  set π := P.map fun ω => (X 0 ω, Y 0 ω)
  have hCπ : ∀ x y, π.real (Iic x ×ˢ Iic y) = C (cdf μX x) (cdf μY y) := fun x y => by
    rw [map_measureReal_apply (h.measurable_pair 0) (measurableSet_Iic.prod measurableSet_Iic)]
    exact hC x y
  have hν := map_limitL1_eq hR π h.map_pair_fst h.map_pair_snd hCπ hP 1
    (fun L => map_dual_eq_gaussianReal hR h hlin L)
  exact tendstoInDistribution_of_map_eq
    (measurable_limitL1 hR _ _ hP.measurable₁ hP.measurable₂ 1).aemeasurable hν hconv

/-- **Theorem 2, bootstrap assertion with the explicit limit**: under the hypotheses of
`tendstoInDistribution_ppProcN_sheet`, `d_BL(𝓛*(√n (R_n^* - R_n)), 𝓛(B₁ ∘ R - r B₂)) → 0` in
probability. -/
theorem tendstoInMeasure_dBL_ppBoot_sheet (h : IIDPairSample μX μY P X Y)
    (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1) {C : ℝ → ℝ → ℝ}
    (hCop : External.IsCopula C)
    (hC : ∀ x y, P.real {ω | X 0 ω ≤ x ∧ Y 0 ω ≤ y} = C (cdf μX x) (cdf μY y))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {S : ℝ → ℝ → Ω' → ℝ} (hS : External.IsTiedDownSheet C S P') :
    TendstoInMeasure P (fun n ω => dBL (bootLaw n fun I =>
      ppBoot μX μY (fun i => X i ω) (fun i => Y i ω) n I)
      (P'.map (limitL1 μX μY (isLimitPair_of_sheet hCop hS).continuousOn₁
        (isLimitPair_of_sheet hCop hS).continuousOn₂ 1))) atTop (fun _ => 0) := by
  have hP := isLimitPair_of_sheet hCop hS
  have hBs := isBrownianBridge_of_sheet hCop hS
  obtain ⟨ν, _, -, hlin, -⟩ := tendstoInDistribution_ppProcN h hBs hR
  set π := P.map fun ω => (X 0 ω, Y 0 ω)
  have hCπ : ∀ x y, π.real (Iic x ×ˢ Iic y) = C (cdf μX x) (cdf μY y) := fun x y => by
    rw [map_measureReal_apply (h.measurable_pair 0) (measurableSet_Iic.prod measurableSet_Iic)]
    exact hC x y
  have hν := map_limitL1_eq hR π h.map_pair_fst h.map_pair_snd hCπ hP 1
    (fun L => map_dual_eq_gaussianReal hR h hlin L)
  rw [hν]
  exact tendstoInMeasure_dBL_ppBoot h hBs hR hlin

/-- The law of `B₁ ∘ R - r B₂` does not depend on the choice of the copula of `(X_i, Y_i)` or of
the sheet. -/
theorem map_limitL1_sheet_eq (h : IIDPairSample μX μY P X Y)
    (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1) {C C' : ℝ → ℝ → ℝ}
    (hCop : External.IsCopula C) (hCop' : External.IsCopula C')
    (hC : ∀ x y, P.real {ω | X 0 ω ≤ x ∧ Y 0 ω ≤ y} = C (cdf μX x) (cdf μY y))
    (hC' : ∀ x y, P.real {ω | X 0 ω ≤ x ∧ Y 0 ω ≤ y} = C' (cdf μX x) (cdf μY y))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {S : ℝ → ℝ → Ω' → ℝ} (hS : External.IsTiedDownSheet C S P')
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {S' : ℝ → ℝ → Ω'' → ℝ} (hS' : External.IsTiedDownSheet C' S' P'') :
    P'.map (limitL1 μX μY (isLimitPair_of_sheet hCop hS).continuousOn₁
        (isLimitPair_of_sheet hCop hS).continuousOn₂ 1) =
      P''.map (limitL1 μX μY (isLimitPair_of_sheet hCop' hS').continuousOn₁
        (isLimitPair_of_sheet hCop' hS').continuousOn₂ 1) := by
  have h1 := tendstoInDistribution_ppProcN_sheet h hR hCop hC hS
  have h2 := tendstoInDistribution_ppProcN_sheet h hR hCop' hC' hS'
  exact tendstoInDistribution_unique _ h1 h2

/-- **Theorem 2, explicit limit**, with the sheet supplied by `External.tiedDownSheetExists`. -/
theorem exists_tendstoInDistribution_ppProcN_sheet
    (h : IIDPairSample μX μY P X Y) (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1)
    {C : ℝ → ℝ → ℝ} (hCop : External.IsCopula C)
    (hC : ∀ x y, P.real {ω | X 0 ω ≤ x ∧ Y 0 ω ≤ y} = C (cdf μX x) (cdf μY y)) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (S : ℝ → ℝ → Ω' → ℝ) (hS : External.IsTiedDownSheet C S P'),
      TendstoInDistribution (fun n ω => ppProcN μX μY (fun i => X i ω) (fun i => Y i ω) n) atTop
        (limitL1 μX μY (isLimitPair_of_sheet hCop hS).continuousOn₁
          (isLimitPair_of_sheet hCop hS).continuousOn₂ 1) (fun _ => P) P' := by
  obtain ⟨Ω', _, P', _, S, hS⟩ := External.tiedDownSheetExists C hCop
  exact ⟨Ω', _, P', _, S, hS, tendstoInDistribution_ppProcN_sheet h hR hCop hC hS⟩

end Explicit

end QuantileProcess.PPProcess
