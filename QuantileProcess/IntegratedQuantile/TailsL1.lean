/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.TailsL1Linear
import QuantileProcess.IntegratedQuantile.TailsRemainder
import QuantileProcess.Core.CLT.L1Pregaussian

/-!
# Convergence of the integrated quantile process in `L¹(0, 1)`

For a law `μ` on `ℝ` and data `x : ℕ → ℝ`:

* `iqProcL1 μ x n`: the integrated quantile process `W_n = √n (GL_n - GL)` as an element of
  `L¹(0, 1)` (`0` when `W_n ∉ L¹(0, 1)`). It is a continuous function of the data
  (`continuous_iqProcL1`), so for a measurable sample it is a Borel random element of
  `L¹(0, 1)` (`measurable_iqProcL1`). Under (W), `W_n ∈ L¹(0, 1)` for every `n` and all data.
* `linL1 μ x n = n^{-1/2} ∑_{i<n} ψ_{x_i}` in `L¹(0, 1)`, and
  `norm_iqProcL1_sub_linL1`: for `n ≥ 1`, `‖W_n - n^{-1/2} ∑_{i<n} ψ_{x_i}‖_{L¹} = ∫_0^1 R_n`.
* `primitive_l1`: if `E[X₋²] < ∞` and (R2) hold, then (W) holds and `W_n` converges in
  distribution in `L¹(0, 1)` to a centered Gaussian law.

The linear part `n^{-1/2} ∑_{i<n} ψ_{X_i}` is the normalized sum of the i.i.d. pregaussian random
elements `ψ_{X_i}` of `L¹(0, 1)`, so it converges by the central limit theorem in `L¹` for
pregaussian kernels (`l1PregaussianCLT`, proved in Core); the remainder satisfies
`‖R_n‖_{L¹(0,1)} → 0` in probability (`remainder_tendstoInMeasure_of_C2`), and Slutsky's lemma
concludes.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

/-! ### The integrated quantile process in `L¹(0, 1)` -/

section Deterministic

variable {μ : Measure ℝ}

open Classical in
/-- The integrated quantile process `W_n` as an element of `L¹(0, 1)`; `0` when
`W_n ∉ L¹(0, 1)`. -/
noncomputable def iqProcL1 (μ : Measure ℝ) (x : ℕ → ℝ) (n : ℕ) : Lp ℝ 1 unifP :=
  if h : MemLp (iqProc μ x n) 1 unifP then h.toLp _ else 0

theorem iqProc_zero (μ : Measure ℝ) (x : ℕ → ℝ) : iqProc μ x 0 = 0 := by
  funext u
  simp [iqProc]

/-- If `GL ∈ L¹(0, 1)`, then `W_n ∈ L¹(0, 1)` for every `n` and all data. -/
theorem memLp_iqProc (hGL : IntegrableOn (genLorenz μ) (Ioo 0 1)) (x : ℕ → ℝ) (n : ℕ) :
    MemLp (iqProc μ x n) 1 unifP := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [iqProc_zero]
    exact MemLp.zero
  · rw [memLp_one_iff_integrable]
    exact ((integrableOn_intQuantileFn_empCdf x hn).sub hGL).const_mul _

/-- For `n ≥ 1`, `W_n ∈ L¹(0, 1)` iff `GL ∈ L¹(0, 1)`, whatever the data. -/
theorem memLp_iqProc_iff (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    MemLp (iqProc μ x n) 1 unifP ↔ IntegrableOn (genLorenz μ) (Ioo 0 1) := by
  refine ⟨fun h => ?_, fun h => memLp_iqProc h x n⟩
  have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  rw [memLp_one_iff_integrable] at h
  refine IntegrableOn.congr_fun ((integrableOn_intQuantileFn_empCdf x hn).sub
    (h.const_mul (√(n : ℝ))⁻¹)) (fun u _ => ?_) measurableSet_Ioo
  simp only [iqProc, empIntQuantile, Pi.sub_apply]
  rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  ring

theorem iqProcL1_eq (hGL : IntegrableOn (genLorenz μ) (Ioo 0 1)) (x : ℕ → ℝ) (n : ℕ) :
    iqProcL1 μ x n = (memLp_iqProc hGL x n).toLp _ := by
  rw [iqProcL1, dite_eq_left (memLp_iqProc hGL x n)]

theorem coeFn_iqProcL1 (hGL : IntegrableOn (genLorenz μ) (Ioo 0 1)) (x : ℕ → ℝ) (n : ℕ) :
    (iqProcL1 μ x n : ℝ → ℝ) =ᵐ[unifP] iqProc μ x n := by
  rw [iqProcL1_eq hGL]
  exact (memLp_iqProc hGL x n).coeFn_toLp

theorem iqProcL1_of_not_integrableOn (hGL : ¬ IntegrableOn (genLorenz μ) (Ioo 0 1))
    (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) : iqProcL1 μ x n = 0 := by
  rw [iqProcL1, dite_eq_right (mt (memLp_iqProc_iff x hn).mp hGL)]

/-- `W_0 = 0`. -/
theorem iqProcL1_zero (μ : Measure ℝ) (x : ℕ → ℝ) : iqProcL1 μ x 0 = 0 := by
  have hm : MemLp (iqProc μ x 0) 1 unifP := by
    rw [iqProc_zero]
    exact MemLp.zero
  rw [iqProcL1, dite_eq_left hm]
  exact Lp.eq_zero_iff_ae_eq_zero.mpr (hm.coeFn_toLp.trans (EventuallyEq.of_eq (iqProc_zero μ x)))

/-- If `|x i - y i| ≤ ε` for `i < n`, then `‖W_n(x) - W_n(y)‖_{L¹} ≤ √n ε`. -/
theorem norm_iqProcL1_sub_le (hGL : IntegrableOn (genLorenz μ) (Ioo 0 1)) {n : ℕ}
    {x y : ℕ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ i < n, |x i - y i| ≤ ε) :
    ‖iqProcL1 μ x n - iqProcL1 μ y n‖ ≤ √(n : ℝ) * ε := by
  have hb := Lp.norm_le_of_ae_bound (μ := unifP) (p := 1) (f := iqProcL1 μ x n - iqProcL1 μ y n)
    (C := √(n : ℝ) * ε) (by positivity) ?_
  · have hU : measureUnivNNReal unifP = 1 := by simp [measureUnivNNReal]
    simpa [hU] using hb
  filter_upwards [Lp.coeFn_sub (iqProcL1 μ x n) (iqProcL1 μ y n), coeFn_iqProcL1 hGL x n,
    coeFn_iqProcL1 hGL y n, ae_restrict_mem measurableSet_Ioo] with u h1 h2 h3 hu
  rw [h1, Pi.sub_apply, h2, h3]
  simp only [iqProc, empIntQuantile, Real.norm_eq_abs]
  rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have e : intQuantileFn (empCdf x n) u - genLorenz μ u -
        (intQuantileFn (empCdf y n) u - genLorenz μ u) =
        intQuantileFn (empCdf x n) u - intQuantileFn (empCdf y n) u := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (abs_intQuantileFn_empCdf_sub_le hn hu.1.le hu.2.le h)
      (Real.sqrt_nonneg _)

/-- `x ↦ W_n(x)` is continuous from `ℕ → ℝ` (product topology) into `L¹(0, 1)`. -/
theorem continuous_iqProcL1 (μ : Measure ℝ) (n : ℕ) :
    Continuous fun x : ℕ → ℝ => iqProcL1 μ x n := by
  by_cases hGL : IntegrableOn (genLorenz μ) (Ioo 0 1)
  · refine continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_
    have h1 : 0 < √(n : ℝ) + 1 := by positivity
    have hδ : 0 < ε / (√(n : ℝ) + 1) := div_pos hε h1
    have hev : ∀ᶠ y in 𝓝 x, ∀ i ∈ Finset.range n, dist (y i) (x i) < ε / (√(n : ℝ) + 1) := by
      rw [eventually_all_finset]
      intro i _
      exact Metric.tendsto_nhds.mp ((continuous_apply i).tendsto x) _ hδ
    filter_upwards [hev] with y hy
    rw [dist_eq_norm]
    refine (norm_iqProcL1_sub_le hGL hδ.le fun i hi => ?_).trans_lt ?_
    · rw [← Real.dist_eq]
      exact (hy i (Finset.mem_range.mpr hi)).le
    · rw [← mul_div_assoc, div_lt_iff₀ h1]
      nlinarith
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h : (fun x : ℕ → ℝ => iqProcL1 μ x 0) = fun _ => 0 :=
        funext fun x => iqProcL1_zero μ x
      rw [h]
      exact continuous_const
    · have h : (fun x : ℕ → ℝ => iqProcL1 μ x n) = fun _ => 0 :=
        funext fun x => iqProcL1_of_not_integrableOn hGL x hn
      rw [h]
      exact continuous_const

end Deterministic

/-! ### Linear part and remainder in `L¹(0, 1)` -/

section Linear

variable {μ : Measure ℝ}

open Classical in
/-- `ψ_y` as an element of `L¹(0, 1)` (`0` when `ψ_y ∉ L¹(0, 1)`). -/
noncomputable def psiL1 (μ : Measure ℝ) (y : ℝ) : Lp ℝ 1 unifP :=
  if h : MemLp (psiL μ y) 1 unifP then h.toLp _ else 0

/-- The linear part `n^{-1/2} ∑_{i<n} ψ_{x_i}` in `L¹(0, 1)`. -/
noncomputable def linL1 (μ : Measure ℝ) (x : ℕ → ℝ) (n : ℕ) : Lp ℝ 1 unifP :=
  (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, psiL1 μ (x i)

variable [IsProbabilityMeasure μ]

theorem psiL1_eq (hW : CondW μ) (y : ℝ) : psiL1 μ y = (memLp_psiL hW y).toLp _ := by
  rw [psiL1, dite_eq_left (memLp_psiL hW y)]

theorem linL1_eq (hW : CondW μ) (x : ℕ → ℝ) (n : ℕ) :
    linL1 μ x n =
      (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, (memLp_psiL hW (x i)).toLp (psiL μ (x i)) := by
  simp only [linL1, psiL1_eq hW]

/-- Under (W), `GL ∈ L¹(0, 1)`. -/
theorem integrableOn_genLorenz_of_condW (hW : CondW μ) :
    IntegrableOn (genLorenz μ) (Ioo 0 1) :=
  (integrableOn_intQuantileFn_cdf_iff hW.1).mpr hW.2

/-- For `n ≥ 1` and all data,
`‖W_n - n^{-1/2} ∑_{i<n} ψ_{x_i}‖_{L¹(0,1)} = ‖R_n‖_{L¹(0,1)} = ∫_0^1 R_n`. -/
theorem norm_iqProcL1_sub_linL1 (hW : CondW μ) (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    ‖iqProcL1 μ x n - linL1 μ x n‖ = ∫ u in Ioo 0 1, remainderProc μ x n u := by
  rw [L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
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
  rw [hdec, linear_part_eq hW.1 x hn hu, add_sub_cancel_left, Real.norm_eq_abs,
    abs_of_nonneg (remainderProc_nonneg μ x n u)]

end Linear

/-! ### The process for an i.i.d. sample -/

/-- For a measurable sample, `W_n` is a Borel random element of `L¹(0, 1)`: it is a continuous
function of `(X_i)_{i<n}`, since its `L¹` distance from the process of another sample `y` is at
most `√n max_{i<n} |X_i - y_i|`. -/
theorem measurable_iqProcL1 {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} (μ : Measure ℝ)
    (hX : ∀ i, Measurable (X i)) (n : ℕ) :
    Measurable fun ω => iqProcL1 μ (fun i => X i ω) n :=
  (continuous_iqProcL1 μ n).measurable.comp (Measurable.of_eval (f := fun ω i => X i ω) hX)

section Process

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} {X : ℕ → Ω → ℝ}

/-- Under (W) and (R2), `W_n - n^{-1/2} ∑_{i<n} ψ_{X_i} → 0` in probability in `L¹(0, 1)`. -/
theorem tendstoInMeasure_iqProcL1_sub_linL1 (hX : IIDSample μ P X) (hW : CondW μ)
    (hC2 : CondC2 μ) :
    TendstoInMeasure P
      (fun n ω => iqProcL1 μ (fun i => X i ω) n - linL1 μ (fun i => X i ω) n) atTop
      (fun _ => 0) := by
  have := hX.isProbabilityMeasure
  have hR := remainder_tendstoInMeasure_of_C2 hX hW hC2
  rw [tendstoInMeasure_iff_norm] at hR ⊢
  intro ε hε
  refine (hR ε hε).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  congr 1
  ext ω
  simp only [mem_ofPred_eq, sub_zero]
  rw [norm_iqProcL1_sub_linL1 hW _ hn, Real.norm_eq_abs, abs_of_nonneg
    (setIntegral_nonneg measurableSet_Ioo fun u _ => remainderProc_nonneg μ _ n u)]

/-- **Primitive-`L¹` convergence.** For an i.i.d. sample with law `μ`, if `E[X₋²] < ∞` and (R2)
hold, then (W) holds and `W_n` converges in distribution in `L¹(0, 1)` to a centered Gaussian
law.

By the exact decomposition, the linear part is `n^{-1/2} ∑_{i<n} ψ_{X_i}` with `ψ_{X_i}` i.i.d.,
pointwise centered and pregaussian, so it converges in distribution by the central limit theorem
in `L¹` for pregaussian kernels (`l1PregaussianCLT`); the remainder satisfies
`‖R_n‖_{L¹(0,1)} → 0` in probability, and Slutsky's lemma concludes. -/
theorem primitive_l1 (hX : IIDSample μ P X) (h2 : LeftSecondMoment μ) (hC2 : CondC2 μ) :
    CondW μ ∧ ∃ ν : Measure (Lp ℝ 1 unifP), ∃ _ : IsGaussian ν,
      (∀ L : StrongDual ℝ (Lp ℝ 1 unifP), ∫ f, L f ∂ν = 0) ∧
      TendstoInDistribution (fun n ω => iqProcL1 μ (fun i => X i ω) n) atTop id
        (fun _ => P) ν := by
  have := hX.isProbabilityMeasure
  have hW := condW_of_condC2 h2 hC2
  have e : ∀ s, ∫⁻ ω, ENNReal.ofReal (psiL μ (X 0 ω) s ^ 2) ∂P =
      ∫⁻ y, ENNReal.ofReal (psiL μ y s ^ 2) ∂μ := fun s => by
    have hφ : Measurable fun y => ENNReal.ofReal (psiL μ y s ^ 2) :=
      ENNReal.measurable_ofReal.comp (((measurable_uncurry_psiL μ).comp
        (measurable_id.prodMk measurable_const)).pow_const 2)
    exact (lintegral_map hφ (hX.measurable 0)).symm.trans (by rw [hX.map_eq])
  have hpg : ∫⁻ s, (∫⁻ ω, ENNReal.ofReal (psiL μ (X 0 ω) s ^ 2) ∂P) ^ ((1 : ℝ) / 2) ∂unifP <
      ∞ := by
    simp_rw [e]
    exact lintegral_sqrt_psiL_lt_top h2 hC2
  obtain ⟨ν, hG, hc, hlin⟩ := l1PregaussianCLT P unifP (fun i ω => psiL μ (X i ω))
    (measurable_uncurry_psiL_comp hX.measurable) (iIndepFun_psiL hX) (identDistrib_psiL hX)
    (ae_integrable_psiL_and_integral_eq_zero hX hW.1) hpg
    (fun i ω => memLp_psiL hW (X i ω))
  refine ⟨hW, ν, hG, hc, ?_⟩
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  have hlin' : TendstoInDistribution (fun n ω => linL1 μ (fun i => X i ω) n) atTop id
      (fun _ => P) ν := by
    have e : (fun n ω => linL1 μ (fun i => X i ω) n) = fun (n : ℕ) ω =>
        (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, (memLp_psiL hW (X i ω)).toLp (psiL μ (X i ω)) := by
      funext n ω
      exact linL1_eq hW _ n
    rw [e]
    exact hlin
  exact tendstoInDistribution_of_tendstoInMeasure_sub
    (fun n ω => iqProcL1 μ (fun i => X i ω) n) id hlin'
    (tendstoInMeasure_iqProcL1_sub_linL1 hX hW hC2)
    fun n => (measurable_iqProcL1 μ hX.measurable n).aemeasurable

end Process

end QuantileProcess.IntegratedQuantile
