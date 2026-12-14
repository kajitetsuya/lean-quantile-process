/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.TailsAlexiewicz
import QuantileProcess.IntegratedQuantile.TailsFiniteMean
import QuantileProcess.IntegratedQuantile.BootstrapPathwise

/-!
# The linear term and the remainder: moment bounds

* `E|K(X)| ≤ E X₋ + ∫_0^∞ F̄²`, in `[0, ∞]` for every law (`lintegral_abs_intSurvivalFn_le`) and
  as real integrals under (W) (`integral_abs_intSurvivalFn_le`); the identity
  `E K(X₊) = ∫_0^∞ F̄²` in `[0, ∞]` (`lintegral_intSurvivalFn_pos_eq`).
* Under (W), `∫_0^1 ψ_x = K(x) - E K(X)` (`integral_psiL_eq_intSurvivalFn`).
* `E‖R_n‖₁ = (2√n)⁻¹ ∫ F F̄` in `[0, ∞]` (`lintegral_lintegral_remainderProc`,
  `lintegral_norm_remainderProc`), and `E‖R_n‖₁ ≤ E|X| / (2√n)`
  (`lintegral_norm_remainderProc_le`, and `integral_norm_remainderProc_le` as real integrals
  when `E|X| < ∞`).
* `R_n ≥ 0`, so `‖R_n‖_A = ‖R_n‖₁ = ∫_0^1 R_n` (`norm_primL1_iqProcL1_sub_linL1`), and under (W)
  and (R3) `W_n - L_n → 0` in probability in `A(0, 1)`
  (`tendstoInMeasure_primL1_iqProcL1_sub_linL1_of_C3`).
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X₀ : Ω → ℝ}

/-- `E K(X₊) = ∫_0^∞ F̄²` in `[0, ∞]`, for every law. -/
theorem lintegral_intSurvivalFn_pos_eq (hm : Measurable X₀) :
    ∫⁻ ω, ENNReal.ofReal (intSurvivalFn (cdf (P.map X₀)) (max (X₀ ω) 0)) ∂P =
      ∫⁻ x in Ioi 0, ENNReal.ofReal ((1 - cdf (P.map X₀) x) ^ 2) := by
  have hF := isCDF_cdf (P.map X₀)
  have hlc := lintegral_comp_eq_lintegral_meas_lt_mul P (f := fun ω => max (X₀ ω) 0)
    (g := fun t => 1 - cdf (P.map X₀) t)
    (ae_of_all _ fun ω => le_max_right _ _) (hm.max measurable_const).aemeasurable
    (fun t _ => hF.intervalIntegrable_fbar 0 t)
    (ae_of_all _ fun t => hF.fbar_nonneg t)
  calc ∫⁻ ω, ENNReal.ofReal (intSurvivalFn (cdf (P.map X₀)) (max (X₀ ω) 0)) ∂P
      = ∫⁻ ω, ENNReal.ofReal (∫ t in (0 : ℝ)..max (X₀ ω) 0, (1 - cdf (P.map X₀) t)) ∂P := rfl
    _ = ∫⁻ t in Ioi 0, P {a | t < max (X₀ a) 0} * ENNReal.ofReal (1 - cdf (P.map X₀) t) := hlc
    _ = ∫⁻ x in Ioi 0, ENNReal.ofReal ((1 - cdf (P.map X₀) x) ^ 2) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        rw [measure_lt_max_eq_ofReal_fbar hm ht, ← ENNReal.ofReal_mul (hF.fbar_nonneg t), sq]

/-- `E|K(X)| ≤ E X₋ + ∫_0^∞ F̄²` in `[0, ∞]`, for every law. -/
theorem lintegral_abs_intSurvivalFn_le (hm : Measurable X₀) :
    ∫⁻ ω, ENNReal.ofReal |intSurvivalFn (cdf (P.map X₀)) (X₀ ω)| ∂P ≤
      ∫⁻ ω, ENNReal.ofReal (max (-X₀ ω) 0) ∂P +
        ∫⁻ x in Ioi 0, ENNReal.ofReal ((1 - cdf (P.map X₀) x) ^ 2) := by
  have hF := isCDF_cdf (P.map X₀)
  rw [← lintegral_intSurvivalFn_pos_eq hm, ← lintegral_add_left
    (f := fun ω => ENNReal.ofReal (max (-X₀ ω) 0))
    (ENNReal.measurable_ofReal.comp (hm.neg.max measurable_const))]
  refine lintegral_mono fun ω => ?_
  rw [← ENNReal.ofReal_add (le_max_right _ _) (hF.intSurvivalFn_nonneg (le_max_right _ _))]
  exact ENNReal.ofReal_le_ofReal (abs_intSurvivalFn_le hF (X₀ ω))

end Moments

section LawMoments

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Under (W), `E|K(X)| ≤ E X₋ + ∫_0^∞ F̄² < ∞`. -/
theorem integral_abs_intSurvivalFn_le (hW : CondW μ) :
    Integrable (intSurvivalFn (cdf μ)) μ ∧
      ∫ y, |intSurvivalFn (cdf μ) y| ∂μ ≤
        ∫ y, max (-y) 0 ∂μ + ∫ x in Ioi 0, (1 - cdf μ x) ^ 2 := by
  have hK := (integrable_intSurvivalFn_and_endpointPhi_eq hW).1
  refine ⟨hK, ?_⟩
  have h0 : 0 ≤ ∫ y, max (-y) 0 ∂μ := integral_nonneg fun y => le_max_right _ _
  have h1 : 0 ≤ ∫ x in Ioi 0, (1 - cdf μ x) ^ 2 := integral_nonneg fun x => sq_nonneg _
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg h0 h1), ENNReal.ofReal_add h0 h1,
    ofReal_integral_eq_lintegral_ofReal hK.abs (ae_of_all _ fun y => abs_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hW.1 (ae_of_all _ fun y => le_max_right _ _),
    ofReal_integral_eq_lintegral_ofReal hW.2 (ae_of_all _ fun x => sq_nonneg _)]
  have h := lintegral_abs_intSurvivalFn_le (P := μ) measurable_id
  simp only [Measure.map_id, id] at h
  exact h

/-- `∫_0^1 |φ_x| = |K(x)|`. -/
theorem integral_norm_phiL {F : ℝ → ℝ} (hF : IsCDF F) (x : ℝ) :
    ∫ u, ‖phiL F x u‖ ∂unifP = |intSurvivalFn F x| := by
  have h0 : ∀ u, phiL F 0 u = 0 := fun u => by simp [phiL]
  have hK0 : intSurvivalFn F 0 = 0 := by rw [intSurvivalFn, intervalIntegral.integral_same]
  have h := (integral_abs_phiL_sub hF x 0).1
  simp only [h0, sub_zero, hK0] at h
  simpa only [Real.norm_eq_abs] using h

/-- Under (W), `∫_0^1 ψ_x = K(x) - E K(X)`. -/
theorem integral_psiL_eq_intSurvivalFn (hW : CondW μ) (x : ℝ) :
    ∫ u in Ioo 0 1, psiL μ x u = intSurvivalFn (cdf μ) x - ∫ y, intSurvivalFn (cdf μ) y ∂μ := by
  set F := cdf μ
  have hF := isCDF_cdf μ
  have hKi := (integrable_intSurvivalFn_and_endpointPhi_eq hW).1
  have hmeas : Measurable (Function.uncurry fun (u : ℝ) (y : ℝ) => phiL F y u) :=
    (measurable_uncurry_phiL hF).comp (measurable_snd.prodMk measurable_fst)
  have hprod : Integrable (Function.uncurry fun (u : ℝ) (y : ℝ) => phiL F y u)
      (unifP.prod μ) := by
    rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun y => (memLp_phiL hF y).integrable le_rfl, ?_⟩
    refine hKi.abs.congr (ae_of_all _ fun y => ?_)
    exact (integral_norm_phiL hF y).symm
  have hmean : ∀ u ∈ Ioo (0 : ℝ) 1,
      psiL μ x u = phiL F x u - ∫ y, phiL F y u ∂μ := fun u hu => by
    obtain ⟨-, -, h3, h4⟩ := meanL_eq_integral hW.1 hu
    rw [h4 x, h3]
  calc ∫ u in Ioo 0 1, psiL μ x u
      = ∫ u in Ioo 0 1, (phiL F x u - ∫ y, phiL F y u ∂μ) :=
        setIntegral_congr_fun measurableSet_Ioo hmean
    _ = intSurvivalFn F x - ∫ u in Ioo 0 1, ∫ y, phiL F y u ∂μ := by
        have hI2 : Integrable (fun u => ∫ y, phiL F y u ∂μ) unifP :=
          hprod.integral_prod_left
        rw [integral_sub ((memLp_phiL hF x).integrable le_rfl) hI2, integral_phiL hF]
    _ = intSurvivalFn F x - ∫ y, intSurvivalFn F y ∂μ := by
        rw [integral_integral_swap hprod]
        congr 1
        exact integral_congr_ae (ae_of_all _ fun y => integral_phiL hF y)

/-- Under `E|X| < ∞`, `∫_0^1 ψ_x = K(x) - E K(X)`. -/
theorem integral_psiL_eq_of_integrable (hμ : Integrable id μ) (x : ℝ) :
    ∫ u, psiL μ x u ∂unifP = intSurvivalFn (cdf μ) x - ∫ y, intSurvivalFn (cdf μ) y ∂μ :=
  integral_psiL_eq_intSurvivalFn (condW_of_integrable hμ) x

/-- `∫ F F̄ ≤ E|X|` in `[0, ∞]`, for every law. -/
theorem lintegral_cdf_mul_fbar_le :
    ∫⁻ x, ENNReal.ofReal (cdf μ x * (1 - cdf μ x)) ≤ ∫⁻ y, ENNReal.ofReal |y| ∂μ := by
  have hF := isCDF_cdf μ
  have hpos : ∫⁻ x in Ioi 0, ENNReal.ofReal (1 - cdf μ x) =
      ∫⁻ y, ENNReal.ofReal (max y 0) ∂μ := by
    have h := lintegral_rpow_pos_part (P := μ) measurable_id one_pos
    simp only [Real.rpow_one, sub_self, Real.rpow_zero, one_mul, ENNReal.ofReal_one,
      Measure.map_id, id] at h
    exact h.symm
  have habs : ∫⁻ y, ENNReal.ofReal |y| ∂μ =
      ∫⁻ y, ENNReal.ofReal (max (-y) 0) ∂μ + ∫⁻ y, ENNReal.ofReal (max y 0) ∂μ := by
    rw [← lintegral_add_left (f := fun y => ENNReal.ofReal (max (-y) 0))
      (ENNReal.measurable_ofReal.comp (measurable_id.neg.max measurable_const))]
    refine lintegral_congr fun y => ?_
    rw [← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _), abs_eq_max_add_max,
      add_comm]
  rw [habs, ← lintegral_Iic_cdf (μ := μ), ← hpos, ← setLIntegral_univ,
    ← Iic_union_Ioi (a := (0 : ℝ))]
  refine (lintegral_union_le _ _ _).trans (add_le_add ?_ ?_)
  · refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
    exact mul_le_of_le_one_right (hF.nonneg x) (hF.fbar_le_one x)
  · refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
    exact mul_le_of_le_one_left (hF.fbar_nonneg x) (hF.le_one x)

end LawMoments

section Deterministic

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- `W_n - L_n = R_n` almost everywhere on `(0, 1)`, for `n ≥ 1`. -/
theorem iqProcL1_sub_linL1_ae_eq (hW : CondW μ) (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    ∀ᵐ u ∂unifP, (iqProcL1 μ x n - linL1 μ x n : Lp ℝ 1 unifP) u = remainderProc μ x n u := by
  have h2 := coeFn_iqProcL1 (integrableOn_genLorenz_of_condW hW) x n
  have h3 : (linL1 μ x n : ℝ → ℝ) =ᵐ[unifP] (√(n : ℝ))⁻¹ •
      ⇑(∑ i ∈ Finset.range n, (memLp_psiL hW (x i)).toLp (psiL μ (x i))) := by
    rw [linL1_eq hW]
    exact Lp.coeFn_smul _ _
  have h4 := Lp.coeFn_finsetSum (Finset.range n)
    (fun i => (memLp_psiL hW (x i)).toLp (psiL μ (x i)))
  have h5 : ∀ᵐ u ∂unifP, ∀ i ∈ Finset.range n,
      ((memLp_psiL hW (x i)).toLp (psiL μ (x i)) : ℝ → ℝ) u = psiL μ (x i) u :=
    (eventually_all_finset _).mpr fun i _ => (memLp_psiL hW (x i)).coeFn_toLp
  filter_upwards [Lp.coeFn_sub (iqProcL1 μ x n) (linL1 μ x n), h2, h3, h4, h5,
    ae_restrict_mem measurableSet_Ioo] with u e1 e2 e3 e4 e5 hu
  rw [e1, Pi.sub_apply, e2, e3, Pi.smul_apply, e4, Finset.sum_apply, Finset.sum_congr rfl e5,
    smul_eq_mul]
  obtain ⟨-, -, -, hdec⟩ := iqProc_decomposition hW.1 x hn hu.1.le hu.2
  rw [hdec, linear_part_eq hW.1 x hn hu, add_sub_cancel_left]

/-- Under (W) and `n ≥ 1`, `R_n = W_n - L_n ≥ 0`, so its Alexiewicz and `L¹` norms agree:
`‖R_n‖_A = ‖R_n‖₁ = ∫_0^1 R_n`. -/
theorem norm_primL1_iqProcL1_sub_linL1 (hW : CondW μ) (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    ‖primL1 (iqProcL1 μ x n - linL1 μ x n)‖ = ‖iqProcL1 μ x n - linL1 μ x n‖ ∧
      ‖iqProcL1 μ x n - linL1 μ x n‖ = ∫ u in Ioo 0 1, remainderProc μ x n u := by
  set f := iqProcL1 μ x n - linL1 μ x n with hfdef
  have hae := iqProcL1_sub_linL1_ae_eq hW x hn
  have hf : 0 ≤ᵐ[unifP] (f : ℝ → ℝ) := by
    filter_upwards [hae] with u hu
    rw [Pi.zero_apply, hu]
    exact remainderProc_nonneg μ x n u
  refine ⟨le_antisymm (norm_primL1_apply_le f) ?_, norm_iqProcL1_sub_linL1 hW x hn⟩
  have h1 : primL1 f 1 = ∫ v, f v ∂unifP := by
    rw [primL1_apply]
    simp
  have h2 : ‖f‖ = ∫ v, f v ∂unifP := by
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [hf] with v hv
    exact Real.norm_of_nonneg hv
  rw [h2, ← h1]
  exact (le_abs_self _).trans (by
    rw [← Real.norm_eq_abs]
    exact ContinuousMap.norm_coe_le_norm _ _)

end Deterministic

section Remainder

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} {X : ℕ → Ω → ℝ}

/-- `E ∫_0^1 R_n = (2√n)⁻¹ ∫ F F̄` in `[0, ∞]`, for `E X₋ < ∞` and `n ≥ 1`. -/
theorem lintegral_lintegral_remainderProc (hX : IIDSample μ P X)
    (hneg : Integrable (fun y => max (-y) 0) μ) {n : ℕ} (hn : 0 < n) :
    ∫⁻ ω, (∫⁻ u in Ioo 0 1, ENNReal.ofReal (remainderProc μ (fun i => X i ω) n u)) ∂P =
      ENNReal.ofReal ((2 * √(n : ℝ))⁻¹) * ∫⁻ x, ENNReal.ofReal (cdf μ x * (1 - cdf μ x)) := by
  have := hX.isProbabilityMeasure
  have hlm : Measurable fun ω => ∫⁻ x, ENNReal.ofReal (empProc μ (fun i => X i ω) n x ^ 2) :=
    (ENNReal.measurable_ofReal.comp
      (measurable_empProc_sq_uncurry μ hX.measurable n)).lintegral_prod_right'
  rw [lintegral_congr fun ω => lintegral_remainderProc hneg (fun i => X i ω) hn,
    lintegral_const_mul _ hlm, lintegral_lintegral_swap
      (f := fun ω x => ENNReal.ofReal (empProc μ (fun i => X i ω) n x ^ 2))
      (ENNReal.measurable_ofReal.comp
        (measurable_empProc_sq_uncurry μ hX.measurable n)).aemeasurable,
    lintegral_congr (lintegral_empProc_sq hX hn)]

/-- `E ‖R_n‖₁ = (2√n)⁻¹ ∫ F F̄` in `[0, ∞]`, under (W) and `n ≥ 1`. -/
theorem lintegral_norm_remainderProc (hX : IIDSample μ P X) (hW : CondW μ) {n : ℕ}
    (hn : 0 < n) :
    ∫⁻ ω, ENNReal.ofReal (∫ u in Ioo 0 1, remainderProc μ (fun i => X i ω) n u) ∂P =
      ENNReal.ofReal ((2 * √(n : ℝ))⁻¹) * ∫⁻ x, ENNReal.ofReal (cdf μ x * (1 - cdf μ x)) := by
  have := hX.isProbabilityMeasure
  rw [← lintegral_lintegral_remainderProc hX hW.1 hn]
  refine lintegral_congr fun ω => ?_
  exact ofReal_integral_eq_lintegral_ofReal (integrableOn_remainderProc hW _ hn)
    (ae_of_all _ fun u => remainderProc_nonneg μ _ n u)

/-- `E ‖R_n‖₁ ≤ E|X| / (2√n)` in `[0, ∞]`, under (W) and `n ≥ 1`. -/
theorem lintegral_norm_remainderProc_le (hX : IIDSample μ P X) (hW : CondW μ) {n : ℕ}
    (hn : 0 < n) :
    ∫⁻ ω, ENNReal.ofReal (∫ u in Ioo 0 1, remainderProc μ (fun i => X i ω) n u) ∂P ≤
      ENNReal.ofReal ((2 * √(n : ℝ))⁻¹) * ∫⁻ ω, ENNReal.ofReal |X 0 ω| ∂P := by
  have := hX.isProbabilityMeasure
  rw [lintegral_norm_remainderProc hX hW hn]
  gcongr
  have h := lintegral_map (μ := P) (f := fun y => ENNReal.ofReal |y|)
    (ENNReal.measurable_ofReal.comp continuous_abs.measurable) (hX.measurable 0)
  rw [hX.map_eq] at h
  rw [← h]
  exact lintegral_cdf_mul_fbar_le

/-- As real integrals when `E|X| < ∞`: `E ‖R_n‖₁ = (2√n)⁻¹ ∫ F F̄ ≤ E|X| / (2√n)` for `n ≥ 1`. -/
theorem integral_norm_remainderProc_le (hX : IIDSample μ P X) (hX₀ : Integrable (X 0) P)
    {n : ℕ} (hn : 0 < n) :
    ∫ ω, (∫ u in Ioo 0 1, remainderProc μ (fun i => X i ω) n u) ∂P =
        (2 * √(n : ℝ))⁻¹ * ∫ x, cdf μ x * (1 - cdf μ x) ∧
      ∫ ω, (∫ u in Ioo 0 1, remainderProc μ (fun i => X i ω) n u) ∂P ≤
        (2 * √(n : ℝ))⁻¹ * ∫ ω, |X 0 ω| ∂P := by
  have := hX.isProbabilityMeasure
  have hμ : Integrable id μ := by
    rw [← hX.map_eq]
    exact (integrable_map_measure aestronglyMeasurable_id (hX.measurable 0).aemeasurable).mpr hX₀
  have hW := condW_of_integrable hμ
  have hF := isCDF_cdf μ
  have hc : 0 ≤ (2 * √(n : ℝ))⁻¹ := by positivity
  have hC := lintegral_cdf_mul_fbar_ne_top hμ
  have hFF : Integrable (fun x => cdf μ x * (1 - cdf μ x)) := by
    refine ⟨(hF.mono.measurable.mul (measurable_const.sub hF.mono.measurable)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x =>
        mul_nonneg (hF.nonneg x) (hF.fbar_nonneg x))).mpr (lt_top_iff_ne_top.mpr hC)⟩
  have hnn : ∀ ω, 0 ≤ ∫ u in Ioo 0 1, remainderProc μ (fun i => X i ω) n u := fun ω =>
    setIntegral_nonneg measurableSet_Ioo fun u _ => remainderProc_nonneg μ _ n u
  have hmeasR : AEStronglyMeasurable
      (fun ω => ∫ u in Ioo 0 1, remainderProc μ (fun i => X i ω) n u) P := by
    have hlm : Measurable fun ω => ∫⁻ x, ENNReal.ofReal (empProc μ (fun i => X i ω) n x ^ 2) :=
      (ENNReal.measurable_ofReal.comp
        (measurable_empProc_sq_uncurry μ hX.measurable n)).lintegral_prod_right'
    have heq : (fun ω => ∫ u in Ioo 0 1, remainderProc μ (fun i => X i ω) n u) = fun ω =>
        (ENNReal.ofReal ((2 * √(n : ℝ))⁻¹) *
          ∫⁻ x, ENNReal.ofReal (empProc μ (fun i => X i ω) n x ^ 2)).toReal := by
      funext ω
      rw [← lintegral_remainderProc hW.1 _ hn, ← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_remainderProc hW _ hn)
        (ae_of_all _ fun u => remainderProc_nonneg μ _ n u), ENNReal.toReal_ofReal (hnn ω)]
    rw [heq]
    exact (measurable_const.mul hlm).ennreal_toReal.aestronglyMeasurable
  have hE : ∫ ω, (∫ u in Ioo 0 1, remainderProc μ (fun i => X i ω) n u) ∂P =
      (2 * √(n : ℝ))⁻¹ * ∫ x, cdf μ x * (1 - cdf μ x) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hmeasR,
      lintegral_norm_remainderProc hX hW hn, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hc, integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun x => mul_nonneg (hF.nonneg x) (hF.fbar_nonneg x))
        hFF.aestronglyMeasurable]
  refine ⟨hE, ?_⟩
  rw [hE]
  refine mul_le_mul_of_nonneg_left ?_ hc
  have hmap := lintegral_map (μ := P) (f := fun y => ENNReal.ofReal |y|)
    (ENNReal.measurable_ofReal.comp continuous_abs.measurable) (hX.measurable 0)
  rw [hX.map_eq] at hmap
  rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun x => mul_nonneg (hF.nonneg x) (hF.fbar_nonneg x))
      hFF.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => abs_nonneg _)
      hX₀.abs.aestronglyMeasurable]
  exact ENNReal.toReal_mono hX₀.abs.lintegral_lt_top.ne
    (lintegral_cdf_mul_fbar_le.trans_eq hmap)

/-- Under (W) and (R3), `W_n - L_n → 0` in probability in `A(0, 1)`, through the primitives. -/
theorem tendstoInMeasure_primL1_iqProcL1_sub_linL1_of_C3 (hX : IIDSample μ P X) (hW : CondW μ)
    (hC3 : CondC3 μ) :
    TendstoInMeasure P (fun n ω => primL1 (iqProcL1 μ (fun i => X i ω) n -
      linL1 μ (fun i => X i ω) n)) atTop (fun _ => 0) := by
  have h := tendstoInMeasure_iqProcL1_sub_linL1_of_C3 hX hW hC3
  rw [tendstoInMeasure_iff_norm] at h ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
    (fun n => bot_le) (fun n => measure_mono fun ω hω => ?_)
  simp only [mem_ofPred_eq, sub_zero] at hω ⊢
  exact hω.trans (norm_primL1_apply_le _)

end Remainder

end QuantileProcess.IntegratedQuantile
