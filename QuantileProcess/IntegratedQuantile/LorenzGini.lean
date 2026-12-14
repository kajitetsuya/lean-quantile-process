/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.LorenzL1
import QuantileProcess.IntegratedQuantile.EfficiencyGini
import QuantileProcess.Core.Weak.TightSequence

/-!
# The Gini coefficient at the root-`n` rate

For a law `μ` with `m = E X ≠ 0`: `g = 1 - 2 ∫_0^1 L` (`gini μ`) and, for data `x`,
`ĝ_n = 1 - 2 ∫_0^1 L̂_n` (`empGini x n`, `ĝ_n = 0` when `X̄_n = 0`).

* `sqrt_mul_empGini_sub`: `√n (ĝ_n - g) = -2 ∫_0^1 𝕃_n`, `𝕃_n` the Lorenz process.
* `integral_lorenzK_eq`: `∫_0^1 L = (1 - g)/2`.
* `giniInfl μ`: the Gini influence function
  `γ(x) = ((1 - g)(x - m) - 2 (K(x) - E K(X)))/m`, `K = intSurvivalFn (cdf μ)`, and
  `neg_two_mul_primL1_ellL1_one`: `-2 ∫_0^1 ℓ_x = γ(x)`.
* `giniFunctional`: `f ↦ -2 ∫_0^1 f` as a continuous linear functional on `L¹(0, 1)`.
* `gini_limit`: for an i.i.d. sample with law `μ`, `E X ≠ 0` and `E X² < ∞`,
  `√n (ĝ_n - g) ⇝ N(0, E γ(X)²)`.
* `gini_tight_iff`: for `X ≥ 0` and `0 < E X < ∞`, `√n (ĝ_n - g)` is tight iff `E X² < ∞`.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal NNReal

attribute [local instance] Core.fact_one_ne_top

section Kernel

variable {μ : Measure ℝ}

/-- `∫_0^1 L = (1 - g)/2`. -/
theorem integral_lorenzK_eq (μ : Measure ℝ) :
    ∫ u in Ioo (0 : ℝ) 1, lorenzK (cdf μ) u = (1 - gini μ) / 2 := by
  rw [gini_eq, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have : ∫ u in Ioo (0 : ℝ) 1, lorenzK (cdf μ) u = ∫ u in Ioo (0 : ℝ) 1, lorenz μ u :=
    setIntegral_congr_fun measurableSet_Ioo fun u hu => lorenzK_of_mem hu
  rw [this]
  ring

/-- The Gini influence function `γ(x) = ((1 - g)(x - m) - 2 (K(x) - E K(X)))/m`,
`m = E X`, `K = intSurvivalFn (cdf μ)`. -/
noncomputable def giniInfl (μ : Measure ℝ) (x : ℝ) : ℝ :=
  ((1 - gini μ) * (x - ∫ y, y ∂μ) -
    2 * (intSurvivalFn (cdf μ) x - ∫ y, intSurvivalFn (cdf μ) y ∂μ)) / ∫ y, y ∂μ

variable [IsProbabilityMeasure μ]

/-- `-2 ∫_0^1 ℓ_x = γ(x)`. -/
theorem neg_two_mul_primL1_ellL1_one (hint : Integrable id μ) (x : ℝ) :
    -2 * primL1 (ellL1 μ x) 1 = giniInfl μ x := by
  have hψ : Integrable (psiL μ x) unifP :=
    (memLp_psiL (condW_of_integrable hint) x).integrable le_rfl
  have hK : Integrable (lorenzK (cdf μ)) unifP :=
    (memLp_lorenzK (integrableOn_genLorenz_of_integrable hint)).integrable le_rfl
  rw [ellL1_eq_toLp hint, primL1_toLp, Set.Icc.coe_one]
  change -2 * ∫ u, ellL μ x u ∂unifP = _
  simp only [ellL]
  rw [integral_const_mul, integral_sub hψ (hK.const_mul _), integral_const_mul,
    integral_psiL_eq_of_integrable hint, integral_lorenzK_eq, giniInfl]
  field_simp
  ring

end Kernel

/-! ### The Gini functional -/

/-- `f ↦ -2 ∫_0^1 f` as a continuous linear functional on `L¹(0, 1)`. -/
noncomputable def giniFunctional : StrongDual ℝ (Lp ℝ 1 unifP) :=
  (-2 : ℝ) • ((ContinuousMap.evalCLM ℝ (1 : unitInterval)).comp primL1)

theorem giniFunctional_apply (f : Lp ℝ 1 unifP) : giniFunctional f = -2 * primL1 f 1 := rfl

section Gini

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- `giniFunctional ℓ_x = γ(x)`. -/
theorem giniFunctional_ellL1 (hint : Integrable id μ) (x : ℝ) :
    giniFunctional (ellL1 μ x) = giniInfl μ x := by
  rw [giniFunctional_apply, neg_two_mul_primL1_ellL1_one hint]

theorem measurable_giniInfl (hint : Integrable id μ) : Measurable (giniInfl μ) := by
  have e : giniInfl μ = fun x => giniFunctional (ellL1 μ x) :=
    funext fun x => (giniFunctional_ellL1 hint x).symm
  rw [e]
  exact (giniFunctional.continuous.comp (continuous_ellL1 hint)).measurable

/-- `E γ(X) = 0`. -/
theorem integral_giniInfl (hint : Integrable id μ) : ∫ y, giniInfl μ y ∂μ = 0 := by
  obtain ⟨hi, h0⟩ := integrable_ellL1_and_integral_eq_zero hint
  have e : giniInfl μ = fun y => giniFunctional (ellL1 μ y) :=
    funext fun y => (giniFunctional_ellL1 hint y).symm
  rw [e, giniFunctional.integral_comp_comm hi, h0, map_zero]

/-- `Var γ(X) = E γ(X)²`, the variance of `giniFunctional ℓ_X`. -/
theorem variance_giniFunctional_ellL1 (hint : Integrable id μ) :
    Var[fun y => giniFunctional (ellL1 μ y); μ] = ∫ y, giniInfl μ y ^ 2 ∂μ := by
  have e : (fun y => giniFunctional (ellL1 μ y)) = giniInfl μ :=
    funext fun y => giniFunctional_ellL1 hint y
  rw [e, variance_of_integral_eq_zero (measurable_giniInfl hint).aemeasurable
    (integral_giniInfl hint)]

/-- `√n (ĝ_n - g) = -2 ∫_0^1 𝕃_n`. -/
theorem sqrt_mul_empGini_sub (hint : Integrable id μ) (x : ℕ → ℝ) (n : ℕ) :
    √(n : ℝ) * (empGini x n - gini μ) = -2 * primL1 (lorenzProcL1 μ x n) 1 := by
  have h1 : IntervalIntegrable (empLorenz x n) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (memLp_one_iff_integrable.mp (memLp_empLorenz x n))
  have h2 : IntervalIntegrable (lorenz μ) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (memLp_one_iff_integrable.mp
        (memLp_lorenzFn (integrableOn_genLorenz_of_integrable hint)))
  have e : ∫ u in Ioo (0 : ℝ) 1, lorenzProc μ x n u = √(n : ℝ) *
      ((∫ u in (0 : ℝ)..1, empLorenz x n u) - ∫ u in (0 : ℝ)..1, lorenz μ u) := by
    rw [← intervalIntegral.integral_sub h1 h2, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    rfl
  rw [primL1_lorenzProcL1_one hint, empGini, gini_eq, e]
  ring

/-- `√n (ĝ_n - g) = giniFunctional 𝕃_n`. -/
theorem sqrt_mul_empGini_sub_eq_giniFunctional (hint : Integrable id μ) (x : ℕ → ℝ) (n : ℕ) :
    √(n : ℝ) * (empGini x n - gini μ) = giniFunctional (lorenzProcL1 μ x n) := by
  rw [giniFunctional_apply, sqrt_mul_empGini_sub hint]

end Gini

section Process

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} {X : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure P] in
theorem measurable_sqrt_mul_empGini_sub [IsProbabilityMeasure μ] (hX : ∀ i, Measurable (X i))
    (hint : Integrable id μ) (hμ : ∫ x, x ∂μ ≠ 0) (n : ℕ) :
    Measurable fun ω => √(n : ℝ) * (empGini (fun i => X i ω) n - gini μ) := by
  simp_rw [sqrt_mul_empGini_sub_eq_giniFunctional hint]
  exact giniFunctional.continuous.measurable.comp (measurable_lorenzProcL1 hX hint hμ n)

/-- **The Gini limit**: for an i.i.d. sample with law `μ`, `E X ≠ 0` and `E X² < ∞` (nonnegativity
is not used), `√n (ĝ_n - g) ⇝ N(0, E γ(X)²)`. The variance may be `0`. -/
theorem gini_limit (hX : IIDSample μ P X) (hμ : ∫ x, x ∂μ ≠ 0) (h2 : MemLp id 2 μ) :
    TendstoInDistribution
      (fun (n : ℕ) ω => √(n : ℝ) * (empGini (fun i => X i ω) n - gini μ)) atTop id
      (fun _ => P) (gaussianReal 0 (∫ y, giniInfl μ y ^ 2 ∂μ).toNNReal) := by
  have := hX.isProbabilityMeasure
  have hint : Integrable id μ := h2.integrable one_le_two
  obtain ⟨ν, hG, -, hS, hconv⟩ := lorenz_l1_clt hX hμ h2
  have hmap := map_dual_eq_gaussianReal_ellL1 hX h2 hS giniFunctional
  rw [variance_giniFunctional_ellL1 hint] at hmap
  have h := Core.tendstoInDistribution_map_id (hconv.continuous_comp giniFunctional.continuous)
  rw [Function.comp_id] at h
  refine (tendstoInDistribution_congr_measure h hmap).congr
    (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun _ => rfl)
  simp only [Function.comp_apply, sqrt_mul_empGini_sub_eq_giniFunctional hint]

/-- **Tightness of the Gini coefficient**: for an i.i.d. sample with law `μ`, `X ≥ 0` `μ`-almost
surely and `0 < E X < ∞`, `√n (ĝ_n - g)` is tight iff `E X² < ∞`. -/
theorem gini_tight_iff (hX : IIDSample μ P X) (hpos : ∀ᵐ x ∂μ, 0 ≤ x)
    (hint : Integrable id μ) (hμ : 0 < ∫ x, x ∂μ) :
    IsTightMeasureSet (range fun (n : ℕ) =>
      P.map fun ω => √(n : ℝ) * (empGini (fun i => X i ω) n - gini μ)) ↔ MemLp id 2 μ := by
  have := hX.isProbabilityMeasure
  have hm : ∀ n : ℕ, Measurable fun ω => √(n : ℝ) * (empGini (fun i => X i ω) n - gini μ) :=
    measurable_sqrt_mul_empGini_sub hX.measurable hint hμ.ne'
  constructor
  · intro h
    have e : (fun (n : ℕ) => P.map fun ω => √(n : ℝ) * (empGini (fun i => X i ω) n - gini μ)) =
        fun n => P.map fun ω => -2 * primL1 (lorenzProcL1 μ (fun i => X i ω) n) 1 := by
      funext n
      simp_rw [sqrt_mul_empGini_sub hint]
    rw [e] at h
    have hAm : ∀ n, Measurable fun ω => primL1 (lorenzProcL1 μ (fun i => X i ω) n) 1 := fun n =>
      ((continuous_eval_const (1 : unitInterval)).comp primL1.continuous).measurable.comp
        (measurable_lorenzProcL1 hX.measurable hint hμ.ne' n)
    exact ((lorenz_exact_integral hX hpos hint hμ).out 6 1).mp
      (isTightMeasureSet_range_map_of_const_mul hAm (by norm_num : (-2 : ℝ) ≠ 0) h)
  · intro h2
    exact isTightMeasureSet_range_map_of_tendstoInDistribution hm (gini_limit hX hμ.ne' h2)

/-- `gini_tight_iff` under pointwise nonnegativity `X i ω ≥ 0`. -/
theorem gini_tight_iff_of_forall_nonneg (hX : IIDSample μ P X) (hpos : ∀ i ω, 0 ≤ X i ω)
    (hint : Integrable id μ) (hμ : 0 < ∫ x, x ∂μ) :
    IsTightMeasureSet (range fun (n : ℕ) =>
      P.map fun ω => √(n : ℝ) * (empGini (fun i => X i ω) n - gini μ)) ↔ MemLp id 2 μ := by
  have hpos' : ∀ᵐ x ∂μ, 0 ≤ x := by
    rw [← hX.map_eq]
    exact (ae_map_iff (hX.measurable 0).aemeasurable
      (measurableSet_le measurable_const measurable_id)).mpr (ae_of_all _ (hpos 0))
  exact gini_tight_iff hX hpos' hint hμ

end Process

end QuantileProcess.IntegratedQuantile
