/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.LorenzJoint
import QuantileProcess.IntegratedQuantile.EmpiricalPrimitive

/-!
# The joint limit: the linear term, uniqueness, and the normalization identity for any signs

* `sum_psiL_eq_neg_empPrim`: `n^{-1/2} ∑_{i<n} ψ_{x_i}(u) = -(J𝔽_n)(Q(u))` for `u ∈ (0, 1)`, with
  `J𝔽_n = empPrim`.
* `measure_ext_of_map_dual_add_mul`: a finite Borel measure on `L¹(0, 1) × ℝ` is determined by
  its images under the maps `(f, v) ↦ Λ f + c v`, `Λ ∈ L¹(0, 1)*`, `c ∈ ℝ` (these are all the
  continuous linear functionals, `strongDual_l1_prod_eq`); through `Measure.ext_of_charFunDual`.
* `lorenz_joint_l1_unique`: the joint limit `ρ` of `lorenz_joint_l1` is the only Borel
  probability measure on `L¹(0, 1) × ℝ` with its one-dimensional marginals.
* `sampleMean_smul_lorenzProcL1_of_ne`: the normalization identity
  `X̄_n 𝕃_n = W_n - V_n L` on `{X̄_n ≠ 0}`, for observations of any sign (only
  `E X ≠ 0`).
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal NNReal

section Identity

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- For `u ∈ (0, 1)`, `n^{-1/2} ∑_{i<n} ψ_{x_i}(u) = -(J𝔽_n)(Q(u))`. -/
theorem sum_psiL_eq_neg_empPrim (hint : Integrable id μ) (x : ℕ → ℝ) (n : ℕ) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, psiL μ (x i) u =
      -(empPrim μ x n (quantileFn (cdf μ) u : EReal)) := by
  rw [empPrim_apply hint, neg_neg]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmin : Integrable (fun y => min y (quantileFn (cdf μ) u)) μ :=
    hint.inf (integrable_const _)
  have hI : ∫ y, hIdx (quantileFn (cdf μ) u : EReal) y ∂μ =
      (∫ y, min y (quantileFn (cdf μ) u) ∂μ) -
        (if quantileFn (cdf μ) u < 0 then quantileFn (cdf μ) u else 0) := by
    simp_rw [hIdx_coe]
    rw [integral_sub hmin (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [psiL_of_mem hu, hI, hIdx_coe]
  ring

end Identity

/-! ### Determination of laws on `L¹(0, 1) × ℝ` -/

/-- Every continuous linear functional on `L¹(0, 1) × ℝ` is `(f, v) ↦ Λ f + c v`. -/
theorem strongDual_l1_prod_eq (L : StrongDual ℝ (Lp ℝ 1 unifP × ℝ)) :
    (⇑L : Lp ℝ 1 unifP × ℝ → ℝ) = fun p =>
      (L.comp (ContinuousLinearMap.inl ℝ (Lp ℝ 1 unifP) ℝ)) p.1 + L (0, 1) * p.2 := by
  funext p
  have hp : p = (p.1, 0) + p.2 • ((0 : Lp ℝ 1 unifP), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hp]
  rw [map_add, map_smul, smul_eq_mul, mul_comm]
  rfl

/-- **Determination by one-dimensional laws**: a finite Borel measure on `L¹(0, 1) × ℝ` is
determined by its images under `(f, v) ↦ Λ f + c v` for continuous linear `Λ` on `L¹(0, 1)`
and `c ∈ ℝ` (`Measure.ext_of_charFunDual`). -/
theorem measure_ext_of_map_dual_add_mul {ρ ρ' : Measure (Lp ℝ 1 unifP × ℝ)} [IsFiniteMeasure ρ]
    [IsFiniteMeasure ρ']
    (h : ∀ (Λ : StrongDual ℝ (Lp ℝ 1 unifP)) (c : ℝ),
      ρ.map (fun p => Λ p.1 + c * p.2) = ρ'.map (fun p => Λ p.1 + c * p.2)) :
    ρ = ρ' := by
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one, strongDual_l1_prod_eq L, h]

section Process

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} {X : ℕ → Ω → ℝ}

/-- **Joint convergence with uniqueness**. Under `E X² < ∞`, `(n^{-1/2} ∑ ψ_{X_i}, V_n)` and
`(W_n, V_n)` converge in distribution in `L¹(0, 1) × ℝ` to a centered Gaussian law `ρ` with
`Λ W + c V ∼ N(0, Var(Λ ψ_X + c (X - E X)))` for every continuous linear `Λ` on `L¹(0, 1)` and
`c ∈ ℝ`, and `ρ` is the only Borel probability measure on `L¹(0, 1) × ℝ` with these one-dimensional
laws. -/
theorem lorenz_joint_l1_unique (hX : IIDSample μ P X) (h2 : MemLp id 2 μ) :
    ∃ ρ : Measure (Lp ℝ 1 unifP × ℝ), ∃ _ : IsGaussian ρ,
      TendstoInDistribution (fun n ω => (linL1 μ (fun i => X i ω) n,
        normSum X (∫ x, x ∂μ) n ω)) atTop id (fun _ => P) ρ ∧
      TendstoInDistribution (fun n ω => (iqProcL1 μ (fun i => X i ω) n,
        normSum X (∫ x, x ∂μ) n ω)) atTop id (fun _ => P) ρ ∧
      (∀ (Λ : StrongDual ℝ (Lp ℝ 1 unifP)) (c : ℝ),
        ρ.map (fun p => Λ p.1 + c * p.2) = gaussianReal 0
          (Var[fun y => Λ (psiL1 μ y) + c * (y - ∫ x, x ∂μ); μ]).toNNReal) ∧
      ∀ ρ' : Measure (Lp ℝ 1 unifP × ℝ), IsProbabilityMeasure ρ' →
        (∀ (Λ : StrongDual ℝ (Lp ℝ 1 unifP)) (c : ℝ),
          ρ'.map (fun p => Λ p.1 + c * p.2) = gaussianReal 0
            (Var[fun y => Λ (psiL1 μ y) + c * (y - ∫ x, x ∂μ); μ]).toNNReal) → ρ' = ρ := by
  obtain ⟨ρ, hG, hlin, hiq, hmarg⟩ := lorenz_joint_l1 hX h2
  refine ⟨ρ, hG, hlin, hiq, hmarg, fun ρ' _ hρ' => ?_⟩
  exact measure_ext_of_map_dual_add_mul fun Λ c => by rw [hρ' Λ c, hmarg Λ c]

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
/-- **The normalization identity, any signs**: on `{X̄_n ≠ 0}`, with `E|X| < ∞` and `E X ≠ 0`,
`X̄_n 𝕃_n = W_n - V_n L` in `L¹(0, 1)`, `V_n = √n (X̄_n - E X)`. -/
theorem sampleMean_smul_lorenzProcL1_of_ne [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (hμ : ∫ x, x ∂μ ≠ 0) {n : ℕ} {ω : Ω} (h : sampleMean (fun i => X i ω) n ≠ 0) :
    sampleMean (fun i => X i ω) n • lorenzProcL1 μ (fun i => X i ω) n =
      iqProcL1 μ (fun i => X i ω) n - normSum X (∫ x, x ∂μ) n ω • lorenzL1 μ := by
  rw [lorenzProcL1_of_ne hint hμ h, smul_smul, mul_inv_cancel₀ h, one_smul]

end Process

end QuantileProcess.IntegratedQuantile
