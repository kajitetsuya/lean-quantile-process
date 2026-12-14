/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.QuantileL1.EmpiricalCharFun

/-!
# Identification of the limit of the empirical process (Lemma 3.2, first part)

If `√n (F_n - F) → ν` in distribution in `L¹(ℝ)` and `B` is a Brownian bridge, then `ν` is the
law of `B ∘ F` (`map_bridgeL1_eq`). The characteristic functionals of `ν` and of `B ∘ F` at any
`L ∈ L¹(ℝ)*` are both within `‖L‖ ∫ √(gridVar F k)` of `e^{-σ²_k(L)/2}`: for `B ∘ F` because its
grid approximation is Gaussian with variance `σ²_k(L)`; for `ν` because the grid approximation of
the empirical process satisfies the central limit theorem on `ℝ` with the same variance, with an
error bound uniform in `n`. The bound tends to zero as `k → ∞`.

`tendstoInDistribution_empProcL1_bridge` (**Lemma 3.2**, first part): under Property Q,
`√n (F_n - F) → B ∘ F` in distribution in `L¹(ℝ)`.
-/

namespace QuantileProcess.QuantileL1

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core Complex
open scoped ENNReal

variable {k : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem apply_empStepL1 (L : StrongDual ℝ L1Real) (x : ℕ → ℝ) (n : ℕ) :
    L (empStepL1 μ k x n) = (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n,
      ∑ j ∈ gridIdx k, L (cellL1 k j) * indKer (cdf μ) (x i) (gridPt k j) := by
  rw [empStepL1, apply_stepL1, Finset.mul_sum]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem measurable_empStepL1 {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (k n : ℕ) :
    Measurable fun ω => empStepL1 μ k (fun i => X i ω) n := by
  unfold empStepL1 stepL1
  refine Finset.measurable_sum _ fun j _ => Measurable.smul_const ?_ _
  exact measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    (measurable_indKer_left (cdf μ) _).comp (hX i))

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ} (hX : IIDSample μ P X)

include hX in
/-- **The central limit theorem for the grid approximation.** -/
theorem tendsto_integral_exp_empStepL1 (L : StrongDual ℝ L1Real) (k : ℕ) :
    Tendsto (fun n => ∫ ω, exp (L (empStepL1 μ k (fun i => X i ω) n) * I) ∂P) atTop
      (𝓝 (exp (-(gridQuad (cdf μ) k fun j => L (cellL1 k j) : ℂ) / 2))) := by
  have hF := isCDF_cdf μ
  set c : ℤ → ℝ := fun j => L (cellL1 k j) with hc
  set v : ℝ → ℝ := fun y => ∑ j ∈ gridIdx k, c j * indKer (cdf μ) y (gridPt k j) with hvdef
  have hv : Measurable v := Finset.measurable_sum _ fun j _ =>
    measurable_const.mul (measurable_indKer_left _ _)
  set V : ℕ → Ω → ℝ := fun i ω => v (X i ω) with hV
  have hvμ : MemLp v 2 μ :=
    memLp_finsetSum _ fun j _ => (memLp_indKer_left hF μ _).const_mul (c j)
  have hV0 : MemLp (V 0) 2 P := by
    have : MemLp v 2 (P.map (X 0)) := by rw [map_eq_law hX 0]; exact hvμ
    exact (memLp_map_measure_iff hv.aestronglyMeasurable (hX.measurable 0).aemeasurable).mp this
  have hlaw : ∀ (f : ℝ → ℝ), AEStronglyMeasurable f μ → ∫ ω, f (X 0 ω) ∂P = ∫ y, f y ∂μ :=
    fun f hf => by
      rw [← map_eq_law hX 0] at hf ⊢
      exact (integral_map (hX.measurable 0).aemeasurable hf).symm
  have hmean : P[V 0] = 0 := by
    show ∫ ω, v (X 0 ω) ∂P = 0
    rw [hlaw v hv.aestronglyMeasurable, hvdef,
      integral_finsetSum _ fun j _ => ((memLp_indKer_left hF μ _).integrable one_le_two).const_mul _]
    exact Finset.sum_eq_zero fun j _ => by rw [integral_const_mul, integral_indKer_eq_zero, mul_zero]
  have hvar : Var[V 0; P] = gridQuad (cdf μ) k c := by
    rw [variance_of_integral_eq_zero hV0.aestronglyMeasurable.aemeasurable hmean]
    show ∫ ω, v (X 0 ω) ^ 2 ∂P = _
    rw [hlaw (fun y => v y ^ 2) (hv.pow_const 2).aestronglyMeasurable, hvdef,
      integral_sq_sum (P := μ) _ c (fun j => memLp_indKer_left hF μ (gridPt k j))]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
    rw [integral_indKer_mul]
  have hq0 : 0 ≤ gridQuad (cdf μ) k c := hvar ▸ variance_nonneg _ _
  have hind : iIndepFun V P := hX.indep.comp (fun _ => v) fun _ => hv
  have hid : ∀ i, IdentDistrib (V i) (V 0) P P := fun i => (hX.identDistrib i).comp hv
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (P' := gaussianReal 0 (Var[V 0; P]).toNNReal) (Y := id) HasLaw.id hV0 hind hid
  have hcf := hclt.tendsto_charFun 1
  rw [Measure.map_id, charFun_gaussianReal, hvar, Real.coe_toNNReal _ hq0] at hcf
  have hlim : cexp ((1 : ℝ) * (0 : ℝ) * I - (gridQuad (cdf μ) k c : ℂ) * (1 : ℝ) ^ 2 / 2) =
      cexp (-(gridQuad (cdf μ) k c : ℂ) / 2) := by
    congr 1; push_cast; ring
  rw [hlim] at hcf
  refine hcf.congr fun n => ?_
  have hAm : Measurable fun ω => (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, V i ω - n * P[V 0]) :=
    measurable_const.mul ((Finset.measurable_sum _ fun i _ => hv.comp (hX.measurable i)).sub
      measurable_const)
  rw [charFun_apply_real, integral_map hAm.aemeasurable (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [hmean, mul_zero, sub_zero, Complex.ofReal_one, one_mul]
  rw [apply_empStepL1]

variable (hPQ : ∫⁻ x, ENNReal.ofReal √(cdf μ x * (1 - cdf μ x)) < ∞)

include hX in
/-- **The empirical side of the comparison**: if `√n (F_n - F) → ν`, then
`‖ν̂(L) - e^{-σ²_k(L)/2}‖ ≤ ‖L‖ ∫ √(gridVar F k)`. -/
theorem enorm_charFunDual_sub_le (ν : Measure L1Real) [IsProbabilityMeasure ν]
    (hν : TendstoInDistribution (fun n ω => empProcL1 (isCDF_cdf μ) hPQ (fun i => X i ω) n)
      atTop id (fun _ => P) ν) (L : StrongDual ℝ L1Real) (hk : 0 < k) :
    ‖charFunDual ν L - exp (-(gridQuad (cdf μ) k fun j => L (cellL1 k j) : ℂ) / 2)‖ₑ ≤
      ‖L‖ₑ * ∫⁻ s, ENNReal.ofReal √(gridVar (cdf μ) k s) := by
  set a : ℕ → ℂ := fun n =>
    ∫ ω, exp (L (empProcL1 (isCDF_cdf μ) hPQ (fun i => X i ω) n) * I) ∂P with ha_def
  set b : ℕ → ℂ := fun n => ∫ ω, exp (L (empStepL1 μ k (fun i => X i ω) n) * I) ∂P with hb_def
  have ha : Tendsto a atTop (𝓝 (charFunDual ν L)) := by
    have h := (hν.continuous_comp L.continuous).tendsto_charFun 1
    rw [Function.comp_id, ← charFunDual_eq_charFun_map_one] at h
    refine h.congr fun n => ?_
    have hm : Measurable fun ω => L (empProcL1 (isCDF_cdf μ) hPQ (fun i => X i ω) n) :=
      L.continuous.measurable.comp (measurable_empProcL1 _ hPQ hX.measurable n)
    have hm' : Measurable (⇑L ∘ fun ω => empProcL1 (isCDF_cdf μ) hPQ (fun i => X i ω) n) := hm
    rw [charFun_apply_real, integral_map hm'.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
    simp only [Function.comp_apply, Complex.ofReal_one, one_mul]
    rfl
  have hb := tendsto_integral_exp_empStepL1 hX L k
  have hbound : ∀ n, ‖a n - b n‖ₑ ≤ ‖L‖ₑ * ∫⁻ s, ENNReal.ofReal √(gridVar (cdf μ) k s) := by
    intro n
    have hwv : Measurable (Function.uncurry fun ω s =>
        (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, indKer (cdf μ) (X i ω) s -
          empStepFn μ k (fun i => X i ω) n s) := by
      have e : (Function.uncurry fun ω s =>
          (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, indKer (cdf μ) (X i ω) s -
            empStepFn μ k (fun i => X i ω) n s) =
          fun p : Ω × ℝ => (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, gridErr μ k (X i p.1) p.2 := by
        funext p
        simp only [Function.uncurry, empStepFn, gridErr]
        split_ifs <;> simp only [Finset.sum_sub_distrib, mul_sub, sub_zero]
      rw [e]
      exact measurable_const.mul (Finset.measurable_sum _ fun i _ =>
        (measurable_gridErr_uncurry k).comp
          (((hX.measurable i).comp measurable_fst).prodMk measurable_snd))
    refine (enorm_integral_exp_sub_le P L
      (measurable_empProcL1 _ hPQ hX.measurable n).aemeasurable
      (measurable_empStepL1 hX.measurable k n).aemeasurable hwv
      (ae_of_all _ fun ω => coeFn_empProcL1_eq_sum_indKer hPQ _ n)
      (ae_of_all _ fun ω => coeFn_empStepL1 hk _ n)).trans ?_
    refine mul_le_mul_right (lintegral_mono fun s => ?_) _
    refine le_trans (le_of_eq ?_) (eLpNorm_empErr_le hX hk n s)
    congr 1
    funext ω
    simp only [empStepFn, gridErr]
    split_ifs <;> simp only [Finset.sum_sub_distrib, mul_sub, sub_zero]
  have hlim : Tendsto (fun n => ‖a n - b n‖ₑ) atTop
      (𝓝 ‖charFunDual ν L - exp (-(gridQuad (cdf μ) k fun j => L (cellL1 k j) : ℂ) / 2)‖ₑ) :=
    (continuous_enorm.tendsto _).comp (ha.sub hb)
  exact le_of_tendsto' hlim hbound

include hX in
/-- **Identification of the limit**: the law of `B ∘ F`. -/
theorem map_bridgeL1_eq (ν : Measure L1Real) [IsProbabilityMeasure ν]
    (hν : TendstoInDistribution (fun n ω => empProcL1 (isCDF_cdf μ) hPQ (fun i => X i ω) n)
      atTop id (fun _ => P) ν)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : ℝ → Ω' → ℝ} (hB : IsBrownianBridge B P') :
    P'.map (bridgeL1 B (cdf μ)) = ν := by
  have hF := isCDF_cdf μ
  have hZ := aemeasurable_bridgeL1 hB hF hPQ
  have : IsProbabilityMeasure (P'.map (bridgeL1 B (cdf μ))) := inferInstance
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  have hcZ : charFunDual (P'.map (bridgeL1 B (cdf μ))) L =
      ∫ ω, exp (L (bridgeL1 B (cdf μ) ω) * I) ∂P' := by
    rw [charFunDual_apply, integral_map hZ (by fun_prop)]
  have hδ := tendsto_lintegral_sqrt_gridVar hF hPQ
  have hbound : ∀ k : ℕ, ‖charFunDual (P'.map (bridgeL1 B (cdf μ))) L - charFunDual ν L‖ₑ ≤
      2 * (‖L‖ₑ * ∫⁻ s, ENNReal.ofReal √(gridVar (cdf μ) (k + 1) s)) := by
    intro k
    set e := exp (-(gridQuad (cdf μ) (k + 1) fun j => L (cellL1 (k + 1) j) : ℂ) / 2)
    have h1 := enorm_integral_exp_bridge_sub_le hB hF hPQ L (Nat.succ_pos k)
    have h2 := enorm_charFunDual_sub_le hX hPQ ν hν L (Nat.succ_pos k)
    rw [hcZ]
    calc ‖(∫ ω, exp (L (bridgeL1 B (cdf μ) ω) * I) ∂P') - charFunDual ν L‖ₑ
        ≤ ‖(∫ ω, exp (L (bridgeL1 B (cdf μ) ω) * I) ∂P') - e‖ₑ + ‖e - charFunDual ν L‖ₑ := by
          rw [← sub_add_sub_cancel _ e]; exact enorm_add_le _ _
      _ ≤ _ := by
          rw [enorm_sub_rev e, two_mul]
          exact add_le_add h1 h2
  have hlim : Tendsto (fun k : ℕ => 2 * (‖L‖ₑ * ∫⁻ s, ENNReal.ofReal √(gridVar (cdf μ) (k + 1) s)))
      atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hδ (Or.inr (enorm_ne_top : ‖L‖ₑ ≠ ∞)))
      (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ∞))
    simpa using this
  have h0 := ge_of_tendsto' hlim hbound
  rw [nonpos_iff_eq_zero, enorm_eq_zero, sub_eq_zero] at h0
  exact h0

end

end QuantileProcess.QuantileL1
