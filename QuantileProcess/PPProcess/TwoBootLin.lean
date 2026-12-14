/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.PPProcess.TwoCLT
import QuantileProcess.PPProcess.TwoBootDBL
import QuantileProcess.Core.Bootstrap.L1

/-!
# The bootstrap of the two linear terms

With independent index maps `I : Fin m → Fin m` and `J : Fin n → Fin n`, the bootstrap linear
terms are `A_m^*(I) = m^{-1/2} ∑_j (ψ₁(X_{I_j}) - ψ₁(X_j))` (`linXBoot`) and
`B_n^*(J) = n^{-1/2} ∑_j (ψ₂(Y_{J_j}) - ψ₂(Y_j))` (`linYBoot`). If `A_m → ν₁` and `B_n → ν₂`, then
almost surely `d_BL(𝓛*(A_m^*), ν₁) → 0` and `d_BL(𝓛*(B_n^*), ν₂) → 0` (Core's
`banachBootstrap_l1`).

`map_prod_eq_of_projections`: the law of `c V₁ + V₂`, `(V₁, V₂) ∼ ν₁ ⊗ ν₂`, has projections
`N(0, c² E L(ψ₁(X))² + E L(ψ₂(Y))²)`, so it is the limit law of the two-sample theorem.
-/

namespace QuantileProcess.PPProcess

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
  QuantileProcess.QuantileL1 Complex
open scoped ENNReal

variable {μX μY : Measure ℝ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
  (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1)
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ}

variable (μX μY) in
/-- `A_m^*(I) = m^{-1/2} ∑_j (ψ₁(x_{I_j}) - ψ₁(x_j))`. -/
noncomputable def linXBoot (x : ℕ → ℝ) (m : ℕ) (I : Fin m → Fin m) : L1Unit :=
  (√(m : ℝ))⁻¹ • ∑ j : Fin m, (psi1L μX μY (x (I j)) - psi1L μX μY (x j))

/-- `B_n^*(J) = n^{-1/2} ∑_j (ψ₂(y_{J_j}) - ψ₂(y_j))`. -/
noncomputable def linYBoot (y : ℕ → ℝ) (n : ℕ) (J : Fin n → Fin n) : L1Unit :=
  (√(n : ℝ))⁻¹ • ∑ j : Fin n, (psi2L hR (y (J j)) - psi2L hR (y j))

omit [IsProbabilityMeasure μX] in
theorem linXBoot_eq (x : ℕ → ℝ) (m : ℕ) (I : Fin m → Fin m) :
    linXBoot μX μY x m I = linX μX μY (resample x m I) m - linX μX μY x m := by
  unfold linXBoot linX
  rw [← smul_sub, ← Fin.sum_univ_eq_sum_range (fun i => psi1L μX μY (resample x m I i)) m,
    ← Fin.sum_univ_eq_sum_range (fun i => psi1L μX μY (x i)) m, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [resample]

omit [IsProbabilityMeasure μX] in
theorem linYBoot_eq (y : ℕ → ℝ) (n : ℕ) (J : Fin n → Fin n) :
    linYBoot hR y n J = linY hR (resample y n J) n - linY hR y n := by
  unfold linYBoot linY
  rw [← smul_sub, ← Fin.sum_univ_eq_sum_range (fun i => psi2L hR (resample y n J i)) n,
    ← Fin.sum_univ_eq_sum_range (fun i => psi2L hR (y i)) n, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [resample]

omit [IsProbabilityMeasure μX] in
theorem lintegral_psi1_pregaussian (_hX : IIDSample μX P X) :
    ∫⁻ s, (∫⁻ ω, ENNReal.ofReal (psi1 μX μY (X 0 ω) s ^ 2) ∂P) ^ ((1 : ℝ) / 2) ∂unifP < ∞ := by
  have hb : ∀ s, (∫⁻ ω, ENNReal.ofReal (psi1 μX μY (X 0 ω) s ^ 2) ∂P) ^ ((1 : ℝ) / 2) ≤ 1 := by
    intro s
    have hsq : ∀ ω, ENNReal.ofReal (psi1 μX μY (X 0 ω) s ^ 2) ≤ 1 := fun ω => by
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (abs_psi1_le μX μY _ s)
    calc (∫⁻ ω, ENNReal.ofReal (psi1 μX μY (X 0 ω) s ^ 2) ∂P) ^ ((1 : ℝ) / 2)
        ≤ 1 ^ ((1 : ℝ) / 2) := by
          gcongr
          exact (lintegral_mono hsq).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
      _ = 1 := ENNReal.one_rpow _
  refine (lintegral_mono hb).trans_lt ?_
  rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.one_lt_top

omit [IsProbabilityMeasure μX] in
include hR in
theorem lintegral_psi2_pregaussian (_hY : IIDSample μY P Y) :
    ∫⁻ s, (∫⁻ ω, ENNReal.ofReal (psi2 μX μY (Y 0 ω) s ^ 2) ∂P) ^ ((1 : ℝ) / 2) ∂unifP < ∞ := by
  set r := deriv (ppCurve μX μY)
  have hb : ∀ s, (∫⁻ ω, ENNReal.ofReal (psi2 μX μY (Y 0 ω) s ^ 2) ∂P) ^ ((1 : ℝ) / 2) ≤
      ENNReal.ofReal |r s| := by
    intro s
    have hsq : ∀ ω, ENNReal.ofReal (psi2 μX μY (Y 0 ω) s ^ 2) ≤ ENNReal.ofReal (|r s| ^ 2) :=
      fun ω => by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_psi2_le μX μY _ s) 2
    calc (∫⁻ ω, ENNReal.ofReal (psi2 μX μY (Y 0 ω) s ^ 2) ∂P) ^ ((1 : ℝ) / 2)
        ≤ (ENNReal.ofReal (|r s| ^ 2)) ^ ((1 : ℝ) / 2) := by
          gcongr
          exact (lintegral_mono hsq).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
      _ = ENNReal.ofReal |r s| := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
            Real.sqrt_sq (abs_nonneg _)]
  exact (lintegral_mono hb).trans_lt (integrableOn_deriv_ppCurve hR).abs.lintegral_lt_top

omit [IsProbabilityMeasure μX] in
/-- **Bootstrap of `A_m`**. -/
theorem ae_tendsto_dBL_linXBoot (hX : IIDSample μX P X) {ν : Measure L1Unit}
    [IsProbabilityMeasure ν]
    (hA : TendstoInDistribution (fun m ω => linX μX μY (fun i => X i ω) m) atTop id
      (fun _ => P) ν) :
    ∀ᵐ ω ∂P, Tendsto (fun m => dBL (bootLaw m fun I =>
      linXBoot μX μY (fun i => X i ω) m I) ν) atTop (𝓝 0) := by
  have hmean : ∀ᵐ s ∂unifP, Integrable (fun ω => psi1 μX μY (X 0 ω) s) P ∧
      ∫ ω, psi1 μX μY (X 0 ω) s ∂P = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact integral_psi1_eq_zero hX hs
  exact banachBootstrap_l1 P unifP X hX (fun x u => psi1 μX μY x u) (measurable_psi1 μX μY)
    (memLp_psi1 μX μY) hmean (lintegral_psi1_pregaussian hX) ν hA

omit [IsProbabilityMeasure μX] in
/-- **Bootstrap of `B_n`**. -/
theorem ae_tendsto_dBL_linYBoot (hY : IIDSample μY P Y) {ν : Measure L1Unit}
    [IsProbabilityMeasure ν]
    (hB : TendstoInDistribution (fun n ω => linY hR (fun i => Y i ω) n) atTop id
      (fun _ => P) ν) :
    ∀ᵐ ω ∂P, Tendsto (fun n => dBL (bootLaw n fun J =>
      linYBoot hR (fun i => Y i ω) n J) ν) atTop (𝓝 0) := by
  have hmean : ∀ᵐ s ∂unifP, Integrable (fun ω => psi2 μX μY (Y 0 ω) s) P ∧
      ∫ ω, psi2 μX μY (Y 0 ω) s ∂P = 0 :=
    ae_of_all _ fun s => integral_psi2_eq_zero hY s
  exact banachBootstrap_l1 P unifP Y hY (fun y u => psi2 μX μY y u) (measurable_psi2 μX μY)
    (memLp_psi2 hR) hmean (lintegral_psi2_pregaussian hR hY) ν hB

/-! ### The projections of the marginal limits -/

include hR in
theorem map_dual_linX_limit (hX : IIDSample μX P X) {ν : Measure L1Unit} [IsProbabilityMeasure ν]
    (hA : TendstoInDistribution (fun m ω => linX μX μY (fun i => X i ω) m) atTop id
      (fun _ => P) ν) (L : StrongDual ℝ L1Unit) :
    ν.map L = gaussianReal 0 (∫ x, L (psi1L μX μY x) ^ 2 ∂μX).toNNReal := by
  have hU := tendstoInDistribution_sum_of_bdd hX (measurable_dual_psi1L (μY := μY) L)
    (abs_dual_psi1L_le L) (integral_dual_psi12L_eq_zero hR L).1
  have hc := hA.continuous_comp L.continuous
  have heq : (fun m => ⇑L ∘ fun ω => linX μX μY (fun i => X i ω) m) =
      fun (m : ℕ) ω => (√(m : ℝ))⁻¹ * ∑ i ∈ Finset.range m, L (psi1L μX μY (X i ω)) := by
    funext m ω; exact dual_linX L _ m
  rw [heq] at hc
  simpa using tendstoInDistribution_unique _ hc hU

theorem map_dual_linY_limit (hY : IIDSample μY P Y) {ν : Measure L1Unit} [IsProbabilityMeasure ν]
    (hB : TendstoInDistribution (fun n ω => linY hR (fun i => Y i ω) n) atTop id
      (fun _ => P) ν) (L : StrongDual ℝ L1Unit) :
    ν.map L = gaussianReal 0 (∫ y, L (psi2L hR y) ^ 2 ∂μY).toNNReal := by
  have hU := tendstoInDistribution_sum_of_bdd hY (measurable_dual_psi2L hR L)
    (abs_dual_psi2L_le hR L) (integral_dual_psi12L_eq_zero hR L).2
  have hc := hB.continuous_comp L.continuous
  have heq : (fun n => ⇑L ∘ fun ω => linY hR (fun i => Y i ω) n) =
      fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, L (psi2L hR (Y j ω)) := by
    funext n ω; exact dual_linY hR L _ n
  rw [heq] at hc
  simpa using tendstoInDistribution_unique _ hc hU

/-- The law of `c V₁ + V₂` for `(V₁, V₂) ∼ ν₁ ⊗ ν₂` is the law `μ₀` with projections
`N(0, E_π L(ψ^c)²)`. -/
theorem map_prod_eq_of_projections {ν₁ ν₂ μ₀ : Measure L1Unit} [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] [IsProbabilityMeasure μ₀] (c : ℝ)
    (h₁ : ∀ L : StrongDual ℝ L1Unit,
      ν₁.map L = gaussianReal 0 (∫ x, L (psi1L μX μY x) ^ 2 ∂μX).toNNReal)
    (h₂ : ∀ L : StrongDual ℝ L1Unit,
      ν₂.map L = gaussianReal 0 (∫ y, L (psi2L hR y) ^ 2 ∂μY).toNNReal)
    (h₀ : ∀ L : StrongDual ℝ L1Unit,
      μ₀.map L = gaussianReal 0 (∫ q, L (psiAL hR c q) ^ 2 ∂(μX.prod μY)).toNNReal) :
    (ν₁.prod ν₂).map (fun p => c • p.1 + p.2) = μ₀ := by
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  set v₁ := ∫ x, L (psi1L μX μY x) ^ 2 ∂μX
  set v₂ := ∫ y, L (psi2L hR y) ^ 2 ∂μY
  have hv₁ : 0 ≤ v₁ := integral_nonneg fun x => sq_nonneg _
  have hv₂ : 0 ≤ v₂ := integral_nonneg fun y => sq_nonneg _
  have hmap : ((ν₁.prod ν₂).map (fun p => c • p.1 + p.2)).map L =
      (((ν₁.map L).map (c * ·)).prod (ν₂.map L)).map fun p => p.1 + p.2 := by
    rw [Measure.map_map L.continuous.measurable (by fun_prop),
      Measure.map_map (measurable_const_mul c) L.continuous.measurable,
      show ν₂.map L = (ν₂.map L).map id from Measure.map_id.symm,
      Measure.map_map measurable_id L.continuous.measurable,
      Measure.map_prod_map _ _ ((measurable_const_mul c).comp L.continuous.measurable)
        (measurable_id.comp L.continuous.measurable),
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext p
    simp [map_add, map_smul, smul_eq_mul]
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one, hmap,
    charFun_map_add_prod_eq_mul, Pi.mul_apply, charFun_map_mul, h₁ L, h₂ L, h₀ L,
    integral_sq_dual_psiAL_prod hR L c, charFun_gaussianReal_zero hv₁,
    charFun_gaussianReal_zero hv₂, charFun_gaussianReal_zero (by positivity), ← Complex.exp_add]
  congr 1
  push_cast
  ring

end QuantileProcess.PPProcess
