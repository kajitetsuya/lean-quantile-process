/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.PPProcess.Sufficiency
import Mathlib.Probability.CentralLimitTheorem

/-!
# The covariance of the limit (Theorem 2, identification of the limit)

Let `ν` be the Gaussian limit of `L_n = n^{-1/2} ∑ ψ(X_i, Y_i)` in `L¹(0, 1)`
(`tendstoInDistribution_ppProcN`). For every bounded measurable `g` the functional
`Λ_g(f) = ∫_0^1 f g` has law

  `ν ∘ Λ_g⁻¹ = N(0, Var ∫_0^1 ψ(X_1, Y_1)(u) g(u) du)` (`map_integralMul_eq_gaussianReal`).

So the limit of the P–P process is the centered Gaussian measure on `L¹(0, 1)` with the covariance
of the influence function
`ψ(x, y)(u) = (1{x ≤ Q(u)} - R(u)) - r(u) (1{F(y) ≤ R(u)} - H(R(u)))`.

The proof applies mathlib's scalar central limit theorem to the i.i.d. variables
`∫ ψ(X_i, Y_i) g`, whose mean is zero by Fubini. The continuous mapping theorem and uniqueness of
limits in distribution then identify the law of `Λ_g` under `ν`.
-/

namespace QuantileProcess.PPProcess

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
  QuantileProcess.QuantileL1
open scoped ENNReal

/-- `Λ_g(f) = ∫_0^1 f g`. -/
noncomputable def integralMul (g : ℝ → ℝ) (f : L1Unit) : ℝ := ∫ u, (f : ℝ → ℝ) u * g u ∂unifP

section Functional

variable {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hgC : ∀ u, |g u| ≤ C)
include hg hgC

theorem integrable_mul_of_bdd (f : L1Unit) : Integrable (fun u => (f : ℝ → ℝ) u * g u) unifP :=
  (L1.integrable_coeFn f).mul_bdd hg.aestronglyMeasurable
    (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hgC u)

theorem abs_integralMul_sub_le (f₁ f₂ : L1Unit) :
    |integralMul g f₁ - integralMul g f₂| ≤ C * dist f₁ f₂ := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hgC 0)
  unfold integralMul
  rw [← integral_sub (integrable_mul_of_bdd hg hgC f₁) (integrable_mul_of_bdd hg hgC f₂),
    dist_eq_norm, L1.norm_eq_integral_norm, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_ae ?_ ?_ ?_)
  · exact ((integrable_mul_of_bdd hg hgC f₁).sub (integrable_mul_of_bdd hg hgC f₂)).abs
  · exact (L1.integrable_coeFn (f₁ - f₂)).norm.const_mul _
  · filter_upwards [Lp.coeFn_sub f₁ f₂] with u hu
    rw [hu, Pi.sub_apply, ← sub_mul, abs_mul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hgC u) (abs_nonneg _)

theorem continuous_integralMul : Continuous (integralMul g) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hgC 0)
  refine (LipschitzWith.of_dist_le_mul (K := ⟨C, hC⟩) fun f₁ f₂ => ?_).continuous
  rw [Real.dist_eq]
  exact abs_integralMul_sub_le hg hgC f₁ f₂

end Functional

/-! ### The identification -/

variable {μX μY : Measure ℝ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ}

/-- The scalar variables `∫ ψ(x, y) g`. -/
noncomputable def psiInt (μX μY : Measure ℝ) (g : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  ∫ u, psi μX μY q.1 q.2 u * g u ∂unifP

theorem measurable_psiInt {g : ℝ → ℝ} (hg : Measurable g) : Measurable (psiInt μX μY g) :=
  (StronglyMeasurable.integral_prod_right' (ν := unifP)
    (f := fun p : (ℝ × ℝ) × ℝ => psi μX μY p.1.1 p.1.2 p.2 * g p.2)
    ((measurable_psi μX μY).mul (hg.comp measurable_snd)).stronglyMeasurable).measurable

omit [IsProbabilityMeasure μX] in
theorem integralMul_linN (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1)
    {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hgC : ∀ u, |g u| ≤ C) (x y : ℕ → ℝ) (n : ℕ) :
    integralMul g (linN hR x y n) =
      (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, psiInt μX μY g (x i, y i) := by
  have hint : ∀ i, Integrable (fun u => psi μX μY (x i) (y i) u * g u) unifP := fun i =>
    (memLp_one_iff_integrable.mp (memLp_psi hR (x i) (y i))).mul_bdd hg.aestronglyMeasurable
      (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hgC u)
  unfold integralMul psiInt
  rw [integral_congr_ae ((coeFn_linN hR x y n).mono fun u hu => by rw [hu]),
    ← integral_finsetSum _ fun i _ => hint i, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]

theorem integral_psiInt_eq_zero (h : IIDPairSample μX μY P X Y)
    (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1) {g : ℝ → ℝ} (hg : Measurable g)
    {C : ℝ} (hgC : ∀ u, |g u| ≤ C) :
    ∫ ω, psiInt μX μY g (X 0 ω, Y 0 ω) ∂P = 0 := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hgC 0)
  set r := deriv (ppCurve μX μY)
  have hjm : Measurable (Function.uncurry fun ω u => psi μX μY (X 0 ω) (Y 0 ω) u * g u) :=
    ((measurable_psi μX μY).comp (((h.measurable_pair 0).comp measurable_fst).prodMk
      measurable_snd)).mul (hg.comp measurable_snd)
  have hint : Integrable (Function.uncurry fun ω u => psi μX μY (X 0 ω) (Y 0 ω) u * g u)
      (P.prod unifP) := by
    have hb : Integrable (fun u => (1 + |r u|) * C) unifP :=
      ((integrable_const (1 : ℝ)).add (integrableOn_deriv_ppCurve hR).abs).mul_const C
    refine Integrable.mono' (hb.comp_snd P) hjm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    show |psi μX μY (X 0 p.1) (Y 0 p.1) p.2 * g p.2| ≤ (1 + |r p.2|) * C
    rw [abs_mul]
    exact mul_le_mul (abs_psi_le μX μY _ _ _) (hgC _) (abs_nonneg _) (by positivity)
  unfold psiInt
  rw [integral_integral_swap hint]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [integral_mul_const, (integral_psi_eq_zero h hu).2, zero_mul]
  rfl

theorem abs_psiInt_le (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1) {g : ℝ → ℝ}
    (hg : Measurable g) {C : ℝ} (hgC : ∀ u, |g u| ≤ C) (q : ℝ × ℝ) :
    |psiInt μX μY g q| ≤ ∫ u, (1 + |deriv (ppCurve μX μY) u|) * C ∂unifP := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hgC 0)
  unfold psiInt
  refine (abs_integral_le_integral_abs).trans (integral_mono ?_ ?_ fun u => ?_)
  · exact ((memLp_one_iff_integrable.mp (memLp_psi hR q.1 q.2)).mul_bdd hg.aestronglyMeasurable
      (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hgC u)).abs
  · exact ((integrable_const (1 : ℝ)).add (integrableOn_deriv_ppCurve hR).abs).mul_const C
  · rw [abs_mul]
    exact mul_le_mul (abs_psi_le μX μY _ _ _) (hgC _) (abs_nonneg _) (by positivity)

/-- **Identification of the limit**: for bounded measurable `g`, the law of `Λ_g(f) = ∫_0^1 f g`
under the limit `ν` is `N(0, Var ∫ ψ(X_1, Y_1) g)`. -/
theorem map_integralMul_eq_gaussianReal (h : IIDPairSample μX μY P X Y)
    (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1) {ν : Measure L1Unit}
    [IsProbabilityMeasure ν]
    (hlin : TendstoInDistribution (fun n ω => linN hR (fun i => X i ω) (fun i => Y i ω) n)
      atTop id (fun _ => P) ν)
    {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hgC : ∀ u, |g u| ≤ C) :
    ν.map (integralMul g) =
      gaussianReal 0 (Var[fun ω => psiInt μX μY g (X 0 ω, Y 0 ω); P]).toNNReal := by
  set ξ : ℕ → Ω → ℝ := fun i ω => psiInt μX μY g (X i ω, Y i ω) with hξ
  have hξm : ∀ i, Measurable (ξ i) := fun i => (measurable_psiInt hg).comp (h.measurable_pair i)
  have hind : iIndepFun ξ P := h.indep.comp (fun _ => psiInt μX μY g) fun _ => measurable_psiInt hg
  have hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P := fun i =>
    (h.identDistrib i).comp (measurable_psiInt hg)
  have h2 : MemLp (ξ 0) 2 P := MemLp.of_bound (hξm 0).aestronglyMeasurable _
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact abs_psiInt_le hR hg hgC _)
  set v := (Var[ξ 0; P]).toNNReal
  have hY : HasLaw (id : ℝ → ℝ) (gaussianReal 0 v) (gaussianReal 0 v) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub hY h2 hind hid
  have hmean : ∫ ω, ξ 0 ω ∂P = 0 := integral_psiInt_eq_zero h hR hg hgC
  simp only [hmean, mul_zero, sub_zero] at hclt
  have hcmt := hlin.continuous_comp (continuous_integralMul hg hgC)
  have heq : (fun n => integralMul g ∘ fun ω => linN hR (fun i => X i ω) (fun i => Y i ω) n) =
      fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, ξ k ω := by
    funext n ω
    exact integralMul_linN hR hg hgC _ _ n
  rw [heq] at hcmt
  have := tendstoInDistribution_unique _ hcmt hclt
  simpa using this

end QuantileProcess.PPProcess
