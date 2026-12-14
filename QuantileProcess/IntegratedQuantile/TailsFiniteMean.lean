/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.TailsKMoment
import QuantileProcess.IntegratedQuantile.TailsAlexLinear
import QuantileProcess.IntegratedQuantile.TailsRemainder
import QuantileProcess.Core.Weak.TightSequence
import QuantileProcess.Core.CLT.SecondMoment

/-!
# The finite-mean case

Let `μ` be a probability law on `ℝ` with cdf `F`, `F̄ = 1 - F` and `K = intSurvivalFn F`,
`K(x) = ∫_0^x F̄`. Under `∫ |x| dμ < ∞`:

* (W), (R2) and (R3) hold (`condW_of_integrable`, `condC2_of_integrable`,
  `condC3_of_integrable`), since `F̄² ≤ F̄^{3/2} ≤ F̄`, `∫_0^∞ F̄ = E[X₊]` and
  `0 ≤ K(x) ≤ ∫_0^∞ F̄` for `x ≥ 0`;
* `E[K(X)²] < ∞` if and only if `E[X₋²] < ∞` (`memLp_intSurvivalFn_iff_of_integrable`);
* `∫ F F̄ < ∞` (`lintegral_cdf_mul_fbar_ne_top`);
* `memLp_intSurvivalFn_of_isTightMeasureSet`: for an i.i.d. sample from `μ`, if the laws of
  `U_n(1) = ∫_0^1 W_n`, with `W_n` the integrated quantile process, form a tight set, then
  `E[K(X_0)²] < ∞`. Indeed `U_n(1) = n^{-1/2} ∑_{i<n} (K(X_i) - E K(X_0)) + ∫_0^1 R_n` with a
  remainder `R_n ≥ 0` satisfying `E ∫_0^1 R_n = (2√n)⁻¹ ∫ F F̄ → 0`. So the laws of the
  normalized sums of the `K(X_i)` form a tight set, which forces a finite second moment.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

section Moments

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- `∫_0^∞ F̄ < ∞` when `E[X₊] < ∞` (layer cake with `p = 1`). -/
theorem integrableOn_fbar_Ioi_of_integrable (hμ : Integrable id μ) :
    IntegrableOn (fun x => 1 - cdf μ x) (Ioi 0) := by
  have h := (integrable_rpow_pos_part_iff (P := μ) measurable_id one_pos).mp
    (by simpa only [Real.rpow_one] using hμ.pos_part)
  simpa only [sub_self, Real.rpow_zero, one_mul, Measure.map_id] using h

/-- A finite mean implies (W). -/
theorem condW_of_integrable (hμ : Integrable id μ) : CondW μ := by
  have hF := isCDF_cdf μ
  refine ⟨hμ.neg_part, (integrableOn_fbar_Ioi_of_integrable hμ).mono'
    (hF.measurable_fbar.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)⟩
  have h0 := hF.fbar_nonneg x
  have h1 := hF.fbar_le_one x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith

/-- A finite mean implies (R2). -/
theorem condC2_of_integrable (hμ : Integrable id μ) : CondC2 μ := by
  have hF := isCDF_cdf μ
  refine (integrableOn_fbar_Ioi_of_integrable hμ).mono'
    (hF.measurable_fbar.pow_const _).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have h0 := hF.fbar_nonneg x
  have h1 := hF.fbar_le_one x
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h0 _)]
  calc (1 - cdf μ x) ^ ((3 : ℝ) / 2) ≤ (1 - cdf μ x) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge' h0 h1 zero_le_one (by norm_num)
    _ = 1 - cdf μ x := Real.rpow_one _

/-- A finite mean implies (R3): `0 ≤ K(x₊) ≤ ∫_0^∞ F̄`. -/
theorem condC3_of_integrable (hμ : Integrable id μ) : CondC3 μ := by
  have hF := isCDF_cdf μ
  have hI := integrableOn_fbar_Ioi_of_integrable hμ
  have hKpm : Measurable fun x : ℝ => intSurvivalFn (cdf μ) (max x 0) :=
    hF.continuous_intSurvivalFn.measurable.comp (measurable_id.max measurable_const)
  refine MemLp.of_bound hKpm.aestronglyMeasurable (∫ x in Ioi 0, (1 - cdf μ x))
    (ae_of_all _ fun y => ?_)
  have hz : 0 ≤ max y 0 := le_max_right _ _
  rw [Real.norm_eq_abs, abs_of_nonneg (hF.intSurvivalFn_nonneg hz), intSurvivalFn,
    intervalIntegral.integral_of_le hz]
  exact setIntegral_mono_set hI
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ => hF.fbar_nonneg x)
    Ioc_subset_Ioi_self.eventuallyLE

/-- `∫ F F̄ < ∞` when `E|X| < ∞`. -/
theorem lintegral_cdf_mul_fbar_ne_top (hμ : Integrable id μ) :
    ∫⁻ x, ENNReal.ofReal (cdf μ x * (1 - cdf μ x)) ≠ ∞ := by
  have hF := isCDF_cdf μ
  have hI := integrableOn_fbar_Ioi_of_integrable hμ
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨(lintegral_Iic_cdf (μ := μ)).trans_lt hμ.neg_part.lintegral_lt_top |>.ne,
      hI.lintegral_lt_top.ne⟩) ?_
  rw [← setLIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  refine (lintegral_union_le _ _ _).trans (add_le_add ?_ ?_)
  · refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
    exact mul_le_of_le_one_right (hF.nonneg x) (hF.fbar_le_one x)
  · refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
    exact mul_le_of_le_one_left (hF.fbar_nonneg x) (hF.le_one x)

end Moments

/-- Under `E|X| < ∞`, `E[K(X)²] < ∞` if and only if `E[X₋²] < ∞`. -/
theorem memLp_intSurvivalFn_iff_of_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → ℝ} (hm : Measurable X₀) (hX₀ : Integrable X₀ P) :
    MemLp (fun ω => intSurvivalFn (cdf (P.map X₀)) (X₀ ω)) 2 P ↔
      LeftSecondMoment (P.map X₀) := by
  have hμ : Integrable id (P.map X₀) :=
    (integrable_map_measure aestronglyMeasurable_id hm.aemeasurable).mpr hX₀
  rw [memLp_intSurvivalFn_iff hm]
  exact and_iff_left (condC3_of_integrable hμ)

section Process

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} {X : ℕ → Ω → ℝ}

/-- **Tightness of `∫_0^1 W_n` forces `E[K(X)²] < ∞`.** For an i.i.d. sample from `μ` with a
finite mean, if the laws of `U_n(1) = (primL1 W_n)(1) = ∫_0^1 W_n` form a tight set, then
`E[K(X_0)²] < ∞`. -/
theorem memLp_intSurvivalFn_of_isTightMeasureSet (hX : IIDSample μ P X)
    (hX₀ : Integrable (X 0) P)
    (htight : IsTightMeasureSet
      (range fun n => P.map (fun ω => primL1 (iqProcL1 μ (fun i => X i ω) n) 1))) :
    MemLp (fun ω => intSurvivalFn (cdf μ) (X 0 ω)) 2 P := by
  obtain ⟨hXm, hind, hid, rfl⟩ := hX
  have hXs : IIDSample (P.map (X 0)) P X := ⟨hXm, hind, hid, rfl⟩
  have hm := hXm 0
  have hμ : Integrable id (P.map (X 0)) :=
    (integrable_map_measure aestronglyMeasurable_id hm.aemeasurable).mpr hX₀
  have hW := condW_of_integrable hμ
  have hF := isCDF_cdf (P.map (X 0))
  have hKm : Measurable (intSurvivalFn (cdf (P.map (X 0)))) :=
    hF.continuous_intSurvivalFn.measurable
  set ξ : ℕ → Ω → ℝ := fun i ω => intSurvivalFn (cdf (P.map (X 0))) (X i ω) with hξdef
  have hξm : ∀ i, Measurable (ξ i) := fun i => hKm.comp (hXm i)
  have hindξ : iIndepFun ξ P :=
    hind.comp (fun _ => intSurvivalFn (cdf (P.map (X 0)))) (fun _ => hKm)
  have hidξ : ∀ i, IdentDistrib (ξ i) (ξ 0) P P := fun i => (hid i).comp hKm
  set m : ℝ := ∫ ω, ξ 0 ω ∂P with hmdef
  have hmK : ∫ y, intSurvivalFn (cdf (P.map (X 0))) y ∂(P.map (X 0)) = m :=
    integral_map hm.aemeasurable hKm.aestronglyMeasurable
  set U : ℕ → Ω → ℝ := fun n ω => primL1 (iqProcL1 (P.map (X 0)) (fun i => X i ω) n) 1
    with hUdef
  have hUm : ∀ n, Measurable (U n) := fun n =>
    (continuous_eval_const (1 : unitInterval)).measurable.comp
      (measurable_primL1_iqProcL1 (P.map (X 0)) hXm n)
  set ρ : ℕ → Ω → ℝ := fun n ω => ∫ u in Ioo 0 1, remainderProc (P.map (X 0)) (fun i => X i ω) n u
    with hρdef
  -- the decomposition `U_n(1) = S_n + ρ_n`
  have hdec : ∀ n, 0 < n → ∀ ω, U n ω = normSum ξ m n ω + ρ n ω := by
    intro n hn ω
    simp only [hUdef, hρdef]
    rw [primL1_iqProcL1_apply hW _ n 1, Set.Icc.coe_one, (integral_iqProc hW _ hn).2.2, hmK]
    rfl
  -- the remainder is small in probability
  set C : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (cdf (P.map (X 0)) x * (1 - cdf (P.map (X 0)) x))
    with hCdef
  have hC : C ≠ ∞ := lintegral_cdf_mul_fbar_ne_top hμ
  have hρ : ∀ n, 0 < n → P.real {ω | 1 < ρ n ω} ≤ (2 * √(n : ℝ))⁻¹ * C.toReal := by
    intro n hn
    set c : ℝ := (2 * √(n : ℝ))⁻¹ with hcdef
    have hc0 : 0 ≤ c := by positivity
    have hlm : Measurable fun ω =>
        ∫⁻ x, ENNReal.ofReal (empProc (P.map (X 0)) (fun i => X i ω) n x ^ 2) :=
      (ENNReal.measurable_ofReal.comp
        (measurable_empProc_sq_uncurry (P.map (X 0)) hXm n)).lintegral_prod_right'
    set V : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal c *
      ∫⁻ x, ENNReal.ofReal (empProc (P.map (X 0)) (fun i => X i ω) n x ^ 2) with hVdef
    have hVm : Measurable V := measurable_const.mul hlm
    have hsub : {ω | 1 < ρ n ω} ⊆ {ω | 1 ≤ V ω} := by
      intro ω hω
      have h1 : ENNReal.ofReal (ρ n ω) = V ω := by
        simp only [hρdef, hVdef]
        rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_remainderProc hW _ hn)
          (ae_of_all _ fun u => remainderProc_nonneg _ _ n u),
          lintegral_remainderProc hW.1 _ hn]
      show 1 ≤ V ω
      rw [← h1, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (le_of_lt hω)
    have hEV : ∫⁻ ω, V ω ∂P = ENNReal.ofReal c * C := by
      simp only [hVdef]
      rw [lintegral_const_mul _ hlm, lintegral_lintegral_swap
        (f := fun ω x => ENNReal.ofReal (empProc (P.map (X 0)) (fun i => X i ω) n x ^ 2))
        (ENNReal.measurable_ofReal.comp
          (measurable_empProc_sq_uncurry (P.map (X 0)) hXm n)).aemeasurable,
        lintegral_congr (lintegral_empProc_sq hXs hn)]
    have hmk : P {ω | 1 ≤ V ω} ≤ ENNReal.ofReal (c * C.toReal) := by
      refine (meas_ge_le_lintegral_div hVm.aemeasurable one_ne_zero ENNReal.one_ne_top).trans ?_
      rw [div_one, hEV, ENNReal.ofReal_mul hc0, ENNReal.ofReal_toReal hC]
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hc0 ENNReal.toReal_nonneg)
      ((measure_mono hsub).trans hmk)
  -- `(2√n)⁻¹ C → 0`
  have hlim : Tendsto (fun n : ℕ => (2 * √(n : ℝ))⁻¹ * C.toReal) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp ((Real.tendsto_sqrt_atTop.comp
      tendsto_natCast_atTop_atTop).const_mul_atTop two_pos)).mul_const C.toReal
    rw [zero_mul] at h
    exact h
  -- tightness of the normalized sums
  have hSm : ∀ n, Measurable (normSum ξ m n) := fun n =>
    measurable_const.mul (Finset.measurable_sum _ fun i _ => (hξm i).sub_const m)
  have hUb := exists_bound_of_isTightMeasureSet hUm htight
  have htightS : IsTightMeasureSet (range fun n => P.map (normSum ξ m n)) := by
    refine isTightMeasureSet_range_map_of_bound hSm fun ε hε => ?_
    obtain ⟨M₁, hM₁⟩ := hUb (ε / 2) (half_pos hε)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (half_pos hε)))
    set N := max N₀ 1 with hNdef
    have hMn : ∀ n, ∃ M : ℝ, P.real {ω | M < |normSum ξ m n ω|} ≤ ε := fun n =>
      exists_measureReal_abs_gt_le (hSm n) hε
    choose Mn hMn using hMn
    refine ⟨max (M₁ + 1) (∑ k ∈ Finset.range N, |Mn k|), fun n => ?_⟩
    rcases lt_or_ge n N with hnN | hnN
    · refine (measureReal_mono fun ω hω => ?_).trans (hMn n)
      have hle : Mn n ≤ max (M₁ + 1) (∑ k ∈ Finset.range N, |Mn k|) :=
        ((le_abs_self _).trans (Finset.single_le_sum (fun k _ => abs_nonneg (Mn k))
          (Finset.mem_range.mpr hnN))).trans (le_max_right _ _)
      exact lt_of_le_of_lt hle hω
    · have hn : 0 < n := lt_of_lt_of_le one_pos (le_of_max_le_right hnN)
      have hsub : {ω | max (M₁ + 1) (∑ k ∈ Finset.range N, |Mn k|) < |normSum ξ m n ω|} ⊆
          {ω | M₁ < |U n ω|} ∪ {ω | 1 < ρ n ω} := by
        intro ω hω
        have hω' : M₁ + 1 < |normSum ξ m n ω| := lt_of_le_of_lt (le_max_left _ _) hω
        by_contra hc
        simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hc
        have hr0 : 0 ≤ ρ n ω :=
          setIntegral_nonneg measurableSet_Ioo fun u _ => remainderProc_nonneg _ _ n u
        have hd := hdec n hn ω
        have hS : normSum ξ m n ω = U n ω - ρ n ω := by linarith
        rw [hS] at hω'
        have := abs_sub (U n ω) (ρ n ω)
        rw [abs_of_nonneg hr0] at this
        linarith [hc.1, hc.2]
      calc P.real {ω | max (M₁ + 1) (∑ k ∈ Finset.range N, |Mn k|) < |normSum ξ m n ω|}
          ≤ P.real ({ω | M₁ < |U n ω|} ∪ {ω | 1 < ρ n ω}) := measureReal_mono hsub
        _ ≤ P.real {ω | M₁ < |U n ω|} + P.real {ω | 1 < ρ n ω} := measureReal_union_le _ _
        _ ≤ ε / 2 + ε / 2 := add_le_add (hM₁ n)
            ((hρ n hn).trans (hN₀ n (le_of_max_le_left hnN)).le)
        _ = ε := add_halves ε
  exact memLp_two_of_isTightMeasureSet hindξ hidξ hξm htightS

end Process

end QuantileProcess.IntegratedQuantile
