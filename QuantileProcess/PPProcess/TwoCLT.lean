/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.PPProcess.TwoLinear
import QuantileProcess.Core.Weak.Tight

/-!
# The central limit theorem with two independent samples

Let `A_m = m^{-1/2} ∑_{i<m} ψ₁(X_i)` and `B_n = n^{-1/2} ∑_{j<n} ψ₂(Y_j)`, the two samples
independent, `m(n) → ∞` and `c_n = √(n/m(n)) → c`. Then
`S_n = c_n A_{m(n)} + B_n` converges in distribution in `L¹(0, 1)` to a law `μ₀` with
`μ₀ ∘ L⁻¹ = N(0, c² E L(ψ₁(X))² + E L(ψ₂(Y))²)` for every `L ∈ L¹(0, 1)*`
(`exists_tendstoInDistribution_lin2`).

* Tightness: `A_m` and `B_n` converge in `L¹` by Core's central limit theorem for pregaussian
  variables, so their laws are uniformly tight, and `S_n` takes values in the compact set
  `[0, sup c_n] · K₁ + K₂` with high probability.
* Projections: `L(S_n) = c_n L(A_{m(n)}) + L(B_n)` is a sum of independent real variables, each
  asymptotically normal by the scalar central limit theorem (and Slutsky's lemma for `c_n`). The
  characteristic functions multiply.
* Core's `exists_tendsto_of_tight_of_dual` combines the two.
-/

namespace QuantileProcess.PPProcess

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
  QuantileProcess.QuantileL1 Complex
open scoped ENNReal

/-! ### Measurability -/

theorem measurable_toLp_of_uncurry {f : ℝ → ℝ → ℝ} (hf : Measurable fun p : ℝ × ℝ => f p.1 p.2)
    (hm : ∀ x, MemLp (f x) 1 unifP) : Measurable fun x => (hm x).toLp (f x) := by
  refine measurable_of_measurable_dist fun e => ?_
  have hdist : ∀ x, dist ((hm x).toLp (f x)) e = ∫ u, |f x u - (e : ℝ → ℝ) u| ∂unifP := by
    intro x
    rw [dist_eq_norm, L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((hm x).toLp (f x)) e, MemLp.coeFn_toLp (hm x)] with u h1 h2
    rw [h1, Pi.sub_apply, h2, Real.norm_eq_abs]
  simp_rw [hdist]
  exact (StronglyMeasurable.integral_prod_right' (ν := unifP)
    (f := fun p : ℝ × ℝ => |f p.1 p.2 - (e : ℝ → ℝ) p.2|)
    (continuous_abs.measurable.comp (hf.sub
      ((Lp.stronglyMeasurable e).measurable.comp measurable_snd))).stronglyMeasurable).measurable

variable {μX μY : Measure ℝ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
  (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1)

omit [IsProbabilityMeasure μX] in
theorem measurable_psi1L : Measurable (psi1L μX μY) :=
  measurable_toLp_of_uncurry (measurable_psi1 μX μY) (memLp_psi1 μX μY)

omit [IsProbabilityMeasure μX] in
theorem measurable_psi2L : Measurable (psi2L hR) :=
  measurable_toLp_of_uncurry (measurable_psi2 μX μY) (memLp_psi2 hR)

omit [IsProbabilityMeasure μX] in
theorem measurable_linX_seq (m : ℕ) : Measurable fun x : ℕ → ℝ => linX μX μY x m := by
  unfold linX
  exact (Finset.measurable_sum (Finset.range m) (f := fun i (x : ℕ → ℝ) => psi1L μX μY (x i))
    fun i _ => measurable_psi1L.comp (measurable_pi_apply i)).const_smul ((√(m : ℝ))⁻¹)

omit [IsProbabilityMeasure μX] in
theorem measurable_linY_seq (n : ℕ) : Measurable fun y : ℕ → ℝ => linY hR y n := by
  unfold linY
  exact (Finset.measurable_sum (Finset.range n) (f := fun i (y : ℕ → ℝ) => psi2L hR (y i))
    fun i _ => (measurable_psi2L hR).comp (measurable_pi_apply i)).const_smul ((√(n : ℝ))⁻¹)

/-! ### The marginal central limit theorems in `L¹(0, 1)` -/

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure μX] in
theorem integral_psi1_eq_zero (hX : IIDSample μX P X) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    Integrable (fun ω => psi1 μX μY (X 0 ω) s) P ∧ ∫ ω, psi1 μX μY (X 0 ω) s ∂P = 0 := by
  have hX0 := hX.measurable 0
  have hi1 : Integrable (fun ω => if X 0 ω ≤ quantile μY s then (1 : ℝ) else 0) P :=
    (integrable_const (1 : ℝ)).mono' (Measurable.ite (measurableSet_le hX0 measurable_const)
      measurable_const measurable_const).aestronglyMeasurable
      (ae_of_all _ fun ω => by split_ifs <;> simp)
  refine ⟨hi1.sub (integrable_const _), ?_⟩
  simp only [psi1]
  rw [integral_sub hi1 (integrable_const _), integral_ite_le hX0, hX.map_eq, integral_const,
    probReal_univ, smul_eq_mul, one_mul, ppCurve_of_mem μX μY hs, sub_self]

omit [IsProbabilityMeasure μX] in
theorem integral_psi2_eq_zero (hY : IIDSample μY P Y) (s : ℝ) :
    Integrable (fun ω => psi2 μX μY (Y 0 ω) s) P ∧ ∫ ω, psi2 μX μY (Y 0 ω) s ∂P = 0 := by
  have hW0 : Measurable fun ω => cdf μX (Y 0 ω) := (measurable_cdf_coe μX).comp (hY.measurable 0)
  have hi2 : Integrable (fun ω => if cdf μX (Y 0 ω) ≤ ppCurve μX μY s then (1 : ℝ) else 0) P :=
    (integrable_const (1 : ℝ)).mono' (Measurable.ite (measurableSet_le hW0 measurable_const)
      measurable_const measurable_const).aestronglyMeasurable
      (ae_of_all _ fun ω => by split_ifs <;> simp)
  have hmapW : P.map (fun ω => cdf μX (Y 0 ω)) = μY.map (cdf μX) := by
    rw [← hY.map_eq, Measure.map_map (measurable_cdf_coe μX) (hY.measurable 0)]; rfl
  refine ⟨((hi2.sub (integrable_const _)).const_mul _).neg, ?_⟩
  simp only [psi2]
  rw [integral_neg, integral_const_mul, integral_sub hi2 (integrable_const _), integral_ite_le hW0,
    hmapW, integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self, mul_zero, neg_zero]

/-- **CLT for `A_m`** in `L¹(0, 1)`. -/
theorem exists_tendstoInDistribution_linX (hX : IIDSample μX P X) :
    ∃ ν : Measure L1Unit, ∃ _ : IsProbabilityMeasure ν,
      TendstoInDistribution (fun m ω => linX μX μY (fun i => X i ω) m) atTop id (fun _ => P) ν := by
  set g : ℕ → Ω → ℝ → ℝ := fun i ω s => psi1 μX μY (X i ω) s
  set K : ℝ → ℝ → ℝ := fun x s => psi1 μX μY x s
  have hK : Measurable K := measurable_pi_iff.mpr fun s =>
    ((measurable_psi1 μX μY).comp (measurable_id.prodMk measurable_const) :
      Measurable fun x : ℝ => psi1 μX μY x s)
  have hgm : ∀ i, Measurable (Function.uncurry (g i)) := fun i =>
    (measurable_psi1 μX μY).comp (((hX.measurable i).comp measurable_fst).prodMk measurable_snd)
  have hind : iIndepFun g P := hX.indep.comp (fun _ => K) fun _ => hK
  have hid : ∀ i, IdentDistrib (g i) (g 0) P P := fun i => (hX.identDistrib i).comp hK
  have hmean : ∀ᵐ s ∂unifP, Integrable (fun ω => g 0 ω s) P ∧ ∫ ω, g 0 ω s ∂P = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact integral_psi1_eq_zero hX hs
  have hpg : ∫⁻ s, (∫⁻ ω, ENNReal.ofReal (g 0 ω s ^ 2) ∂P) ^ ((1 : ℝ) / 2) ∂unifP < ∞ := by
    have hb : ∀ s, (∫⁻ ω, ENNReal.ofReal (g 0 ω s ^ 2) ∂P) ^ ((1 : ℝ) / 2) ≤ 1 := by
      intro s
      have hsq : ∀ ω, ENNReal.ofReal (g 0 ω s ^ 2) ≤ 1 := fun ω => by
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) (abs_psi1_le μX μY _ s)
      calc (∫⁻ ω, ENNReal.ofReal (g 0 ω s ^ 2) ∂P) ^ ((1 : ℝ) / 2) ≤ 1 ^ ((1 : ℝ) / 2) := by
            gcongr
            exact (lintegral_mono hsq).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
        _ = 1 := ENNReal.one_rpow _
    refine (lintegral_mono hb).trans_lt ?_
    rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.one_lt_top
  obtain ⟨ν, hνG, -, hconv⟩ := l1PregaussianCLT P unifP g hgm hind hid hmean hpg
    (fun i ω => memLp_psi1 μX μY (X i ω))
  exact ⟨ν, hνG.toIsProbabilityMeasure, hconv⟩

include hR in
/-- **CLT for `B_n`** in `L¹(0, 1)`. -/
theorem exists_tendstoInDistribution_linY (hY : IIDSample μY P Y) :
    ∃ ν : Measure L1Unit, ∃ _ : IsProbabilityMeasure ν,
      TendstoInDistribution (fun n ω => linY hR (fun i => Y i ω) n) atTop id (fun _ => P) ν := by
  set g : ℕ → Ω → ℝ → ℝ := fun i ω s => psi2 μX μY (Y i ω) s
  set K : ℝ → ℝ → ℝ := fun y s => psi2 μX μY y s
  have hK : Measurable K := measurable_pi_iff.mpr fun s =>
    ((measurable_psi2 μX μY).comp (measurable_id.prodMk measurable_const) :
      Measurable fun y : ℝ => psi2 μX μY y s)
  have hgm : ∀ i, Measurable (Function.uncurry (g i)) := fun i =>
    (measurable_psi2 μX μY).comp (((hY.measurable i).comp measurable_fst).prodMk measurable_snd)
  have hind : iIndepFun g P := hY.indep.comp (fun _ => K) fun _ => hK
  have hid : ∀ i, IdentDistrib (g i) (g 0) P P := fun i => (hY.identDistrib i).comp hK
  have hmean : ∀ᵐ s ∂unifP, Integrable (fun ω => g 0 ω s) P ∧ ∫ ω, g 0 ω s ∂P = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact integral_psi2_eq_zero hY s
  have hpg : ∫⁻ s, (∫⁻ ω, ENNReal.ofReal (g 0 ω s ^ 2) ∂P) ^ ((1 : ℝ) / 2) ∂unifP < ∞ := by
    set r := deriv (ppCurve μX μY)
    have hb : ∀ s, (∫⁻ ω, ENNReal.ofReal (g 0 ω s ^ 2) ∂P) ^ ((1 : ℝ) / 2) ≤
        ENNReal.ofReal |r s| := by
      intro s
      have hsq : ∀ ω, ENNReal.ofReal (g 0 ω s ^ 2) ≤ ENNReal.ofReal (|r s| ^ 2) := fun ω => by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_psi2_le μX μY _ s) 2
      calc (∫⁻ ω, ENNReal.ofReal (g 0 ω s ^ 2) ∂P) ^ ((1 : ℝ) / 2)
          ≤ (ENNReal.ofReal (|r s| ^ 2)) ^ ((1 : ℝ) / 2) := by
            gcongr
            exact (lintegral_mono hsq).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
        _ = ENNReal.ofReal |r s| := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
              Real.sqrt_sq (abs_nonneg _)]
    exact (lintegral_mono hb).trans_lt (integrableOn_deriv_ppCurve hR).abs.lintegral_lt_top
  obtain ⟨ν, hνG, -, hconv⟩ := l1PregaussianCLT P unifP g hgm hind hid hmean hpg
    (fun i ω => memLp_psi2 hR (Y i ω))
  exact ⟨ν, hνG.toIsProbabilityMeasure, hconv⟩

/-! ### Moments of the projections -/

section Moments

variable (L : StrongDual ℝ L1Unit)

omit [IsProbabilityMeasure P] in
theorem map_fst_prod_of_isProbabilityMeasure : (μX.prod μY).map Prod.fst = μX := by
  rw [Measure.map_fst_prod, measure_univ, one_smul]

omit [IsProbabilityMeasure P] in
theorem map_snd_prod_of_isProbabilityMeasure : (μX.prod μY).map Prod.snd = μY := by
  rw [Measure.map_snd_prod, measure_univ, one_smul]

omit [IsProbabilityMeasure μX] in
theorem abs_dual_psi1L_le (x : ℝ) : |L (psi1L μX μY x)| ≤ ‖L‖ := by
  refine (L.le_opNorm _).trans ?_
  have : ‖psi1L μX μY x‖ ≤ 1 := by
    rw [psi1L, L1.norm_eq_integral_norm]
    calc ∫ u, ‖((memLp_psi1 μX μY x).toLp _ : ℝ → ℝ) u‖ ∂unifP ≤ ∫ _u, (1 : ℝ) ∂unifP := by
          refine integral_mono_ae (L1.integrable_coeFn _).norm (integrable_const _) ?_
          filter_upwards [MemLp.coeFn_toLp (memLp_psi1 μX μY x)] with u hu
          rw [hu, Real.norm_eq_abs]; exact abs_psi1_le μX μY x u
      _ = 1 := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  calc ‖L‖ * ‖psi1L μX μY x‖ ≤ ‖L‖ * 1 := by gcongr
    _ = ‖L‖ := mul_one _

include hR in
theorem abs_dual_psi2L_le (y : ℝ) : |L (psi2L hR y)| ≤ ‖L‖ := by
  refine (L.le_opNorm _).trans ?_
  have : ‖psi2L hR y‖ ≤ 1 := by
    rw [psi2L, L1.norm_eq_integral_norm]
    calc ∫ u, ‖((memLp_psi2 hR y).toLp _ : ℝ → ℝ) u‖ ∂unifP
        ≤ ∫ u, deriv (ppCurve μX μY) u ∂unifP := by
          refine integral_mono_ae (L1.integrable_coeFn _).norm (integrableOn_deriv_ppCurve hR) ?_
          filter_upwards [MemLp.coeFn_toLp (memLp_psi2 hR y)] with u hu
          rw [hu, Real.norm_eq_abs]
          have := abs_psi2_le μX μY y u
          rwa [abs_of_nonneg (deriv_ppCurve_nonneg u)] at this
      _ ≤ 1 := integral_deriv_ppCurve_le_one hR
  calc ‖L‖ * ‖psi2L hR y‖ ≤ ‖L‖ * 1 := by gcongr
    _ = ‖L‖ := mul_one _

theorem measurable_dual_psi1L : Measurable fun x => L (psi1L μX μY x) :=
  L.continuous.measurable.comp measurable_psi1L

theorem measurable_dual_psi2L : Measurable fun y => L (psi2L hR y) :=
  L.continuous.measurable.comp (measurable_psi2L hR)

theorem integral_dual_psiAL_prod (a : ℝ) :
    ∫ q, L (psiAL hR a q) ∂(μX.prod μY) =
      a * ∫ x, L (psi1L μX μY x) ∂μX + ∫ y, L (psi2L hR y) ∂μY := by
  have i1 : Integrable (fun x => L (psi1L μX μY x)) μX :=
    Integrable.of_bound (measurable_dual_psi1L L).aestronglyMeasurable ‖L‖
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact abs_dual_psi1L_le L x)
  have i2 : Integrable (fun y => L (psi2L hR y)) μY :=
    Integrable.of_bound (measurable_dual_psi2L hR L).aestronglyMeasurable ‖L‖
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact abs_dual_psi2L_le hR L y)
  have j1 : Integrable (fun q : ℝ × ℝ => a * L (psi1L μX μY q.1)) (μX.prod μY) :=
    (i1.comp_fst μY).const_mul a
  have j2 : Integrable (fun q : ℝ × ℝ => L (psi2L hR q.2)) (μX.prod μY) := i2.comp_snd μX
  simp_rw [psiAL_eq hR, map_add, map_smul, smul_eq_mul]
  rw [integral_add j1 j2, integral_const_mul, integral_prod_comp_fst (measurable_dual_psi1L L),
    integral_prod_comp_snd (measurable_dual_psi2L hR L)]

theorem integral_dual_psi12L_eq_zero :
    ∫ x, L (psi1L μX μY x) ∂μX = 0 ∧ ∫ y, L (psi2L hR y) ∂μY = 0 := by
  have h := fun a => (tendsto_integral_sq_dual_psiK hR L (μX.prod μY) map_fst_prod_of_isProbabilityMeasure
    map_snd_prod_of_isProbabilityMeasure a).2
  have h0 := h 0
  have h1 := h 1
  rw [integral_dual_psiAL_prod hR L] at h0 h1
  constructor <;> linarith

theorem integral_sq_dual_psiAL_prod (a : ℝ) :
    ∫ q, L (psiAL hR a q) ^ 2 ∂(μX.prod μY) =
      a ^ 2 * ∫ x, L (psi1L μX μY x) ^ 2 ∂μX + ∫ y, L (psi2L hR y) ^ 2 ∂μY := by
  obtain ⟨e1, e2⟩ := integral_dual_psi12L_eq_zero hR L
  have b1 : ∀ x, |L (psi1L μX μY x)| ≤ ‖L‖ := abs_dual_psi1L_le L
  have b2 : ∀ y, |L (psi2L hR y)| ≤ ‖L‖ := abs_dual_psi2L_le hR L
  have m1 := measurable_dual_psi1L (μX := μX) (μY := μY) L
  have m2 := measurable_dual_psi2L hR L
  have i1 : Integrable (fun x => L (psi1L μX μY x)) μX :=
    Integrable.of_bound m1.aestronglyMeasurable ‖L‖ (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact b1 x)
  have i2 : Integrable (fun y => L (psi2L hR y)) μY :=
    Integrable.of_bound m2.aestronglyMeasurable ‖L‖ (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; exact b2 y)
  have s1 : Integrable (fun x => L (psi1L μX μY x) ^ 2) μX :=
    Integrable.of_bound (m1.pow_const 2).aestronglyMeasurable (‖L‖ ^ 2) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (b1 x) 2)
  have s2 : Integrable (fun y => L (psi2L hR y) ^ 2) μY :=
    Integrable.of_bound (m2.pow_const 2).aestronglyMeasurable (‖L‖ ^ 2) (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (b2 y) 2)
  have e : ∀ q : ℝ × ℝ, L (psiAL hR a q) ^ 2 = a ^ 2 * L (psi1L μX μY q.1) ^ 2 +
      2 * a * (L (psi1L μX μY q.1) * L (psi2L hR q.2)) + L (psi2L hR q.2) ^ 2 := fun q => by
    rw [psiAL_eq hR, map_add, map_smul, smul_eq_mul]; ring
  have j1 : Integrable (fun q : ℝ × ℝ => a ^ 2 * L (psi1L μX μY q.1) ^ 2) (μX.prod μY) :=
    (s1.comp_fst μY).const_mul _
  have j2 : Integrable (fun q : ℝ × ℝ => 2 * a * (L (psi1L μX μY q.1) * L (psi2L hR q.2)))
      (μX.prod μY) := (i1.mul_prod i2).const_mul _
  have j3 : Integrable (fun q : ℝ × ℝ => L (psi2L hR q.2) ^ 2) (μX.prod μY) := s2.comp_snd μX
  have j12 : Integrable (fun q : ℝ × ℝ => a ^ 2 * L (psi1L μX μY q.1) ^ 2 +
      2 * a * (L (psi1L μX μY q.1) * L (psi2L hR q.2))) (μX.prod μY) := j1.add j2
  simp_rw [e]
  rw [integral_add j12 j3, integral_add j1 j2, integral_const_mul, integral_const_mul,
    integral_prod_comp_fst (m1.pow_const 2), integral_prod_comp_snd (m2.pow_const 2),
    integral_prod_mul (f := fun x => L (psi1L μX μY x)) (g := fun y => L (psi2L hR y)), e1,
    zero_mul, mul_zero, add_zero]

end Moments

/-! ### A scalar central limit theorem for bounded summands -/

omit [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] in
theorem tendstoInDistribution_sum_of_bdd {μ : Measure ℝ} {Z : ℕ → Ω → ℝ} (hZ : IIDSample μ P Z)
    {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) (h0 : ∫ x, f x ∂μ = 0) :
    TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, f (Z i ω)) atTop
      id
      (fun _ => P) (gaussianReal 0 (∫ x, f x ^ 2 ∂μ).toNNReal) := by
  set ξ : ℕ → Ω → ℝ := fun i ω => f (Z i ω)
  have hξm : ∀ i, Measurable (ξ i) := fun i => hf.comp (hZ.measurable i)
  have hind : iIndepFun ξ P := hZ.indep.comp (fun _ => f) fun _ => hf
  have hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P := fun i => (hZ.identDistrib i).comp hf
  have h2 : MemLp (ξ 0) 2 P := MemLp.of_bound (hξm 0).aestronglyMeasurable M
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hM _)
  have hmean : ∫ ω, ξ 0 ω ∂P = 0 := by
    rw [show ∫ ω, ξ 0 ω ∂P = ∫ x, f x ∂(P.map (Z 0)) from
      (integral_map (hZ.measurable 0).aemeasurable hf.aestronglyMeasurable).symm, hZ.map_eq, h0]
  have hvar : Var[ξ 0; P] = ∫ x, f x ^ 2 ∂μ := by
    rw [variance_of_integral_eq_zero (hξm 0).aemeasurable hmean, ← hZ.map_eq]
    exact (integral_map (hZ.measurable 0).aemeasurable (hf.pow_const 2).aestronglyMeasurable).symm
  set v := (Var[ξ 0; P]).toNNReal
  have hY : HasLaw (id : ℝ → ℝ) (gaussianReal 0 v) (gaussianReal 0 v) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub hY h2 hind hid
  simp only [hmean, mul_zero, sub_zero] at hclt
  rw [← hvar]
  exact hclt

/-! ### Convergence of `c_n A_{m(n)} + B_n` -/

omit [IsProbabilityMeasure μX] in
theorem dual_linX (L : StrongDual ℝ L1Unit) (x : ℕ → ℝ) (m : ℕ) :
    L (linX μX μY x m) = (√(m : ℝ))⁻¹ * ∑ i ∈ Finset.range m, L (psi1L μX μY (x i)) := by
  simp [linX, map_smul, map_sum, smul_eq_mul]

omit [IsProbabilityMeasure μX] in
theorem dual_linY (L : StrongDual ℝ L1Unit) (y : ℕ → ℝ) (n : ℕ) :
    L (linY hR y n) = (√(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, L (psi2L hR (y j)) := by
  simp [linY, map_smul, map_sum, smul_eq_mul]

theorem charFun_gaussianReal_zero {w : ℝ} (hw : 0 ≤ w) (t : ℝ) :
    charFun (gaussianReal 0 w.toNNReal) t = exp (-(w * t ^ 2 / 2 : ℝ)) := by
  rw [charFun_gaussianReal, Real.coe_toNNReal _ hw]
  congr 1
  push_cast
  ring

/-- **The two-sample central limit theorem**: `c_n A_{m(n)} + B_n` converges in distribution in
`L¹(0, 1)` to a law `μ₀` whose projections are `N(0, E_π L(ψ^c)²)`, `π = μX ⊗ μY`. -/
theorem exists_tendstoInDistribution_lin2 (h : Core.TwoSample μX μY P X Y) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) {c : ℝ}
    (hc : Tendsto (fun n : ℕ => √(n : ℝ) / √(m n : ℝ)) atTop (𝓝 c)) :
    ∃ μ₀ : Measure L1Unit, ∃ _ : IsProbabilityMeasure μ₀,
      TendstoInDistribution (fun n ω => lin2 hR (fun i => X i ω) (fun i => Y i ω) (m n) n)
        atTop id (fun _ => P) μ₀ ∧
      ∀ L : StrongDual ℝ L1Unit,
        μ₀.map L = gaussianReal 0 (∫ q, L (psiAL hR c q) ^ 2 ∂(μX.prod μY)).toNNReal := by
  set cn : ℕ → ℝ := fun n => √(n : ℝ) / √(m n : ℝ) with hcn
  set A : ℕ → Ω → L1Unit := fun n ω => linX μX μY (fun i => X i ω) (m n) with hAdef
  set B : ℕ → Ω → L1Unit := fun n ω => linY hR (fun i => Y i ω) n with hBdef
  set S : ℕ → Ω → L1Unit := fun n ω => lin2 hR (fun i => X i ω) (fun i => Y i ω) (m n) n
    with hSdef
  have hSAB : ∀ n ω, S n ω = cn n • A n ω + B n ω := fun n ω => rfl
  have hXm : Measurable fun ω => fun i => X i ω := measurable_pi_iff.mpr h.fst.measurable
  have hYm : Measurable fun ω => fun i => Y i ω := measurable_pi_iff.mpr h.snd.measurable
  have hAm : ∀ n, Measurable (A n) := fun n => (measurable_linX_seq (m n)).comp hXm
  have hBm : ∀ n, Measurable (B n) := fun n => (measurable_linY_seq hR n).comp hYm
  have hSm : ∀ n, Measurable (S n) := fun n => ((hAm n).const_smul (cn n)).add (hBm n)
  obtain ⟨ν₁, _, hA0⟩ := exists_tendstoInDistribution_linX (μY := μY) h.fst
  obtain ⟨ν₂, _, hB⟩ := exists_tendstoInDistribution_linY hR h.snd
  have hA : TendstoInDistribution A atTop id (fun _ => P) ν₁ := Core.tendstoInDistribution_comp_atTop hA0 hm
  -- tightness
  set ρ : ℕ → ProbabilityMeasure L1Unit := fun n => ⟨P.map (S n), inferInstance⟩ with hρ
  obtain ⟨C0, hC0⟩ := (Metric.isBounded_range_of_tendsto cn hc).exists_norm_le
  have hcn0 : ∀ n, 0 ≤ cn n := fun n => div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hcnC : ∀ n, cn n ≤ C0 := fun n => by
    have := hC0 _ (mem_range_self n)
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  have hT : IsTightMeasureSet
      {((ν : ProbabilityMeasure L1Unit) : Measure L1Unit) | ν ∈ range ρ} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    by_cases hεt : ε = ⊤
    · exact ⟨∅, isCompact_empty, fun μ _ => hεt ▸ le_top⟩
    have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
    obtain ⟨K₁, hK₁, hK₁P⟩ := exists_isCompact_of_tendstoInDistribution hAm hA (ε.toReal / 2)
      (by positivity)
    obtain ⟨K₂, hK₂, hK₂P⟩ := exists_isCompact_of_tendstoInDistribution hBm hB (ε.toReal / 2)
      (by positivity)
    set K := (fun p : ℝ × L1Unit × L1Unit => p.1 • p.2.1 + p.2.2) '' (Icc 0 C0 ×ˢ K₁ ×ˢ K₂)
    have hK : IsCompact K := (isCompact_Icc.prod (hK₁.prod hK₂)).image (by fun_prop)
    refine ⟨K, hK, ?_⟩
    rintro _ ⟨ν, ⟨n, rfl⟩, rfl⟩
    show (P.map (S n)) Kᶜ ≤ ε
    rw [Measure.map_apply (hSm n) hK.isClosed.isOpen_compl.measurableSet]
    have hsub : S n ⁻¹' Kᶜ ⊆ {ω | A n ω ∉ K₁} ∪ {ω | B n ω ∉ K₂} := by
      intro ω hω
      by_contra hc'
      simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hc'
      exact hω ⟨(cn n, A n ω, B n ω), ⟨⟨hcn0 n, hcnC n⟩, hc'.1, hc'.2⟩, (hSAB n ω).symm⟩
    calc P (S n ⁻¹' Kᶜ) ≤ P {ω | A n ω ∉ K₁} + P {ω | B n ω ∉ K₂} :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ = ENNReal.ofReal (P.real {ω | A n ω ∉ K₁}) + ENNReal.ofReal (P.real {ω | B n ω ∉ K₂}) := by
          rw [ofReal_measureReal, ofReal_measureReal]
      _ ≤ ENNReal.ofReal (ε.toReal / 2) + ENNReal.ofReal (ε.toReal / 2) := by
          gcongr
          · exact hK₁P n
          · exact hK₂P n
      _ = ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
            ENNReal.ofReal_toReal hεt]
  -- one-dimensional projections
  set γ : StrongDual ℝ L1Unit → ProbabilityMeasure ℝ := fun L =>
    ⟨gaussianReal 0 (∫ q, L (psiAL hR c q) ^ 2 ∂(μX.prod μY)).toNNReal, inferInstance⟩
  have hγ : ∀ L : StrongDual ℝ L1Unit, Tendsto (fun n => (ρ n).map L) atTop (𝓝 (γ L)) := by
    intro L
    set v₁ := ∫ x, L (psi1L μX μY x) ^ 2 ∂μX
    set v₂ := ∫ y, L (psi2L hR y) ^ 2 ∂μY
    have hv₁ : 0 ≤ v₁ := integral_nonneg fun x => sq_nonneg _
    have hv₂ : 0 ≤ v₂ := integral_nonneg fun y => sq_nonneg _
    have hU0 := tendstoInDistribution_sum_of_bdd h.fst (measurable_dual_psi1L (μY := μY) L)
      (abs_dual_psi1L_le L) (integral_dual_psi12L_eq_zero hR L).1
    have hU1 : TendstoInDistribution (fun n ω => L (A n ω)) atTop id (fun _ => P)
        (gaussianReal 0 v₁.toNNReal) := by
      have := Core.tendstoInDistribution_comp_atTop hU0 hm
      convert this using 2 with n
      funext ω
      exact dual_linX L _ _
    have hcm : TendstoInMeasure P (fun n (_ : Ω) => cn n) atTop (fun _ => c) :=
      tendstoInMeasure_of_tendsto_ae (fun n => aestronglyMeasurable_const)
        (ae_of_all _ fun _ => hc)
    have hU := hU1.continuous_comp_prodMk_of_tendstoInMeasure_const
      (g := fun p : ℝ × ℝ => p.2 * p.1) (by fun_prop) hcm (fun n => aemeasurable_const)
    have hV0 := tendstoInDistribution_sum_of_bdd h.snd (measurable_dual_psi2L hR L)
      (abs_dual_psi2L_le hR L) (integral_dual_psi12L_eq_zero hR L).2
    have hV : TendstoInDistribution (fun n ω => L (B n ω)) atTop id (fun _ => P)
        (gaussianReal 0 v₂.toNNReal) := by
      convert hV0 using 2 with n
      funext ω
      exact dual_linY hR L _ _
    rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
    intro t
    have e : ∀ n, charFun (((ρ n).map L : ProbabilityMeasure ℝ) : Measure ℝ) t =
        charFun (P.map fun ω => cn n * L (A n ω)) t * charFun (P.map fun ω => L (B n ω)) t := by
      intro n
      have hmap : (((ρ n).map L : ProbabilityMeasure ℝ) : Measure ℝ) =
          P.map (fun ω => cn n * L (A n ω) + L (B n ω)) := by
        show (P.map (S n)).map L = _
        rw [Measure.map_map L.continuous.measurable (hSm n)]
        congr 1
        funext ω
        simp only [Function.comp_apply, hSAB, map_add, map_smul, smul_eq_mul]
      have hind : IndepFun (fun ω => cn n * L (A n ω)) (fun ω => L (B n ω)) P :=
        h.indep.comp (φ := fun x => cn n * L (linX μX μY x (m n)))
          (ψ := fun y => L (linY hR y n))
          (measurable_const.mul (L.continuous.measurable.comp (measurable_linX_seq (m n))))
          (L.continuous.measurable.comp (measurable_linY_seq hR n))
      have mU : AEMeasurable (fun ω => cn n * L (A n ω)) P :=
        (measurable_const.mul (L.continuous.measurable.comp (hAm n))).aemeasurable
      have mV : AEMeasurable (fun ω => L (B n ω)) P :=
        (L.continuous.measurable.comp (hBm n)).aemeasurable
      rw [hmap, hind.charFun_map_fun_add_eq_mul mU mV, Pi.mul_apply]
    simp_rw [e]
    have hlim : charFun ((γ L : ProbabilityMeasure ℝ) : Measure ℝ) t =
        charFun ((gaussianReal 0 v₁.toNNReal).map fun z => c * id z) t *
          charFun ((gaussianReal 0 v₂.toNNReal).map id) t := by
      have hw : ∫ q, L (psiAL hR c q) ^ 2 ∂(μX.prod μY) = c ^ 2 * v₁ + v₂ :=
        integral_sq_dual_psiAL_prod hR L c
      show charFun (gaussianReal 0 (∫ q, L (psiAL hR c q) ^ 2 ∂(μX.prod μY)).toNNReal) t = _
      rw [Measure.map_id, show (fun z : ℝ => c * id z) = (c * ·) from rfl, charFun_map_mul,
        hw, charFun_gaussianReal_zero (by positivity), charFun_gaussianReal_zero hv₁,
        charFun_gaussianReal_zero hv₂, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hlim]
    exact (hU.tendsto_charFun t).mul (hV.tendsto_charFun t)
  obtain ⟨μ₀, hμ₀, hμ₀L⟩ := exists_tendsto_of_tight_of_dual ρ hT γ hγ
  refine ⟨(μ₀ : Measure L1Unit), inferInstance, ⟨fun n => (hSm n).aemeasurable, aemeasurable_id,
    ?_⟩, fun L => congrArg Subtype.val (hμ₀L L)⟩
  have e : (⟨(μ₀ : Measure L1Unit).map id, inferInstance⟩ : ProbabilityMeasure L1Unit) = μ₀ :=
    Subtype.ext (Measure.map_id)
  rw [e]
  exact hμ₀

end QuantileProcess.PPProcess
