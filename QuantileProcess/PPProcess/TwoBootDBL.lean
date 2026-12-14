/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.Core.Weak.DBL
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bounded Lipschitz distances for sums over independent index maps

For finite index sets `W₁, W₂` and maps `a : W₁ → E`, `b : W₂ → E` into a normed space:

* `dBL_unifLaw_add_le`: `d_BL(𝓛(a_I + b_J), 𝓛(V₁ + V₂)) ≤ d_BL(𝓛(a_I), 𝓛(V₁)) + d_BL(𝓛(b_J), 𝓛(V₂))`
  for `(I, J)` uniform on `W₁ × W₂` and `(V₁, V₂) ∼ ν₁ ⊗ ν₂`.
* `dBL_map_smul_le`: `d_BL(μ ∘ (c ·)⁻¹, ν ∘ (c ·)⁻¹) ≤ max(1, |c|) d_BL(μ, ν)`.
* `avg_min_two_le`: `E*[2 ∧ δ ‖a_I‖] ≤ max(2, δ) d_BL(𝓛(a_I), ν) + ∫ 2 ∧ δ ‖z‖ dν`.
* `dBL_unifLaw_smul_add_le` combines them for the two-sample bootstrap
  `c' a_I + b_J`, with limit `c V₁ + V₂`.
-/

namespace QuantileProcess.PPProcess

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- `x ↦ φ(x + y)` stays in `BL₁`. -/
theorem comp_add_right_mem_BL1 {φ : E → ℝ} (hφ : φ ∈ BL1 E) (y : E) :
    (fun x => φ (x + y)) ∈ BL1 E :=
  ⟨fun x => hφ.1 _, LipschitzWith.of_dist_le_mul fun x x' => by
    have := hφ.2.dist_le_mul (x + y) (x' + y)
    simpa [dist_add_right] using this⟩

theorem comp_add_left_mem_BL1 {φ : E → ℝ} (hφ : φ ∈ BL1 E) (x : E) :
    (fun y => φ (x + y)) ∈ BL1 E :=
  ⟨fun y => hφ.1 _, LipschitzWith.of_dist_le_mul fun y y' => by
    have := hφ.2.dist_le_mul (x + y) (x + y')
    simpa [dist_add_left] using this⟩

variable {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂] [Nonempty W₁] [Nonempty W₂]

theorem integral_unifLaw_prod {g : E → ℝ} (hg : Continuous g) (a : W₁ → E) (b : W₂ → E) :
    ∫ z, g z ∂(unifLaw fun w : W₁ × W₂ => a w.1 + b w.2) =
      (Fintype.card W₁ : ℝ)⁻¹ * ∑ i, (Fintype.card W₂ : ℝ)⁻¹ * ∑ j, g (a i + b j) := by
  rw [integral_unifLaw _ hg, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, mul_inv,
    mul_assoc]
  congr 1
  simp only [Finset.mul_sum]

/-- **Sums of independent bootstrap terms**. -/
theorem dBL_unifLaw_add_le (a : W₁ → E) (b : W₂ → E) (ν₁ ν₂ : Measure E)
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    dBL (unifLaw fun w : W₁ × W₂ => a w.1 + b w.2) ((ν₁.prod ν₂).map fun p => p.1 + p.2) ≤
      dBL (unifLaw a) ν₁ + dBL (unifLaw b) ν₂ := by
  refine Real.iSup_le (fun φ => ?_) (add_nonneg (dBL_nonneg _ _) (dBL_nonneg _ _))
  have hφ := φ.2
  set f : E → ℝ := φ.1
  have hcont : Continuous f := hφ.2.continuous
  have hbd : ∀ z, |f z| ≤ 1 := hφ.1
  have hUa : ∀ y, ∫ x, f (x + y) ∂(unifLaw a) = (Fintype.card W₁ : ℝ)⁻¹ * ∑ i, f (a i + y) :=
    fun y => integral_unifLaw a (g := fun x => f (x + y)) (hcont.comp (continuous_id.add continuous_const : Continuous fun x : E => x + y))
  have hUb : ∀ x, ∫ y, f (x + y) ∂(unifLaw b) = (Fintype.card W₂ : ℝ)⁻¹ * ∑ j, f (x + b j) :=
    fun x => integral_unifLaw b (g := fun y => f (x + y)) (hcont.comp (continuous_const.add continuous_id : Continuous fun y : E => x + y))
  have hc1 : 0 < (Fintype.card W₁ : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hsum1 : (Fintype.card W₁ : ℝ)⁻¹ * ∑ _i : W₁, (1 : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  -- the limit side as an iterated integral
  have hint : Integrable (fun p : E × E => f (p.1 + p.2)) (ν₁.prod ν₂) :=
    Integrable.of_bound (hcont.comp continuous_add).aestronglyMeasurable 1
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hbd _)
  have hT2 : ∫ z, f z ∂((ν₁.prod ν₂).map fun p => p.1 + p.2) =
      ∫ y, (∫ x, f (x + y) ∂ν₁) ∂ν₂ := by
    rw [integral_map (by fun_prop) hcont.aestronglyMeasurable, integral_prod_symm _ hint]
  -- the intermediate quantity
  set M := (Fintype.card W₁ : ℝ)⁻¹ * ∑ i, ∫ y, f (a i + y) ∂ν₂ with hM
  have hM' : M = ∫ y, (∫ x, f (x + y) ∂(unifLaw a)) ∂ν₂ := by
    have hi : ∀ i, Integrable (fun y => f (a i + y)) ν₂ := fun i =>
      Integrable.of_bound (hcont.comp (continuous_const.add continuous_id)).aestronglyMeasurable 1
        (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hbd _)
    simp_rw [hUa]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hi i]
  rw [integral_unifLaw_prod hcont, hT2]
  calc |(Fintype.card W₁ : ℝ)⁻¹ * ∑ i, (Fintype.card W₂ : ℝ)⁻¹ * ∑ j, f (a i + b j) -
        ∫ y, (∫ x, f (x + y) ∂ν₁) ∂ν₂|
      ≤ |(Fintype.card W₁ : ℝ)⁻¹ * ∑ i, (Fintype.card W₂ : ℝ)⁻¹ * ∑ j, f (a i + b j) - M| +
        |M - ∫ y, (∫ x, f (x + y) ∂ν₁) ∂ν₂| := abs_sub_le _ _ _
    _ ≤ dBL (unifLaw b) ν₂ + dBL (unifLaw a) ν₁ := by
        gcongr
        · rw [hM, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos hc1]
          calc (Fintype.card W₁ : ℝ)⁻¹ * |∑ i, ((Fintype.card W₂ : ℝ)⁻¹ * ∑ j, f (a i + b j) -
                ∫ y, f (a i + y) ∂ν₂)|
              ≤ (Fintype.card W₁ : ℝ)⁻¹ * ∑ _i : W₁, dBL (unifLaw b) ν₂ := by
                refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun i _ => ?_)) hc1.le
                have h := abs_integral_sub_le_dBL (μ := unifLaw b) (ν := ν₂)
                  (comp_add_left_mem_BL1 hφ (a i))
                rwa [hUb] at h
            _ = dBL (unifLaw b) ν₂ := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
                  inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
        · rw [hM', ← integral_sub]
          · refine (abs_integral_le_integral_abs).trans ?_
            calc ∫ y, |∫ x, f (x + y) ∂(unifLaw a) - ∫ x, f (x + y) ∂ν₁| ∂ν₂
                ≤ ∫ _y, dBL (unifLaw a) ν₁ ∂ν₂ := by
                  refine integral_mono_of_nonneg (ae_of_all _ fun y => abs_nonneg _)
                    (integrable_const _) (ae_of_all _ fun y => ?_)
                  exact abs_integral_sub_le_dBL (comp_add_right_mem_BL1 hφ y)
              _ = dBL (unifLaw a) ν₁ := by
                  rw [integral_const, probReal_univ, one_smul]
          · exact Integrable.of_bound
              (by
                simp_rw [hUa]
                exact (Continuous.const_mul (continuous_finsetSum _ fun i _ =>
                  hcont.comp (continuous_const.add continuous_id : Continuous fun y : E => a i + y)) _).aestronglyMeasurable) 1
              (ae_of_all _ fun y => by
                rw [Real.norm_eq_abs]
                exact abs_integral_le_one_of_mem_BL1 (comp_add_right_mem_BL1 hφ y))
          · exact Integrable.of_bound
              ((hcont.comp continuous_add).stronglyMeasurable.integral_prod_left'
                (μ := ν₁)).aestronglyMeasurable 1
              (ae_of_all _ fun y => by
                rw [Real.norm_eq_abs]
                exact abs_integral_le_one_of_mem_BL1 (comp_add_right_mem_BL1 hφ y))
    _ = dBL (unifLaw a) ν₁ + dBL (unifLaw b) ν₂ := add_comm _ _

omit [SecondCountableTopology E] in
/-- **Scaling**: `d_BL(𝓛(c a_I), ν ∘ (c ·)⁻¹) ≤ max(1, |c|) d_BL(𝓛(a_I), ν)`. -/
theorem dBL_unifLaw_smul_le (a : W₁ → E) (ν : Measure E) [IsProbabilityMeasure ν] (c : ℝ) :
    dBL (unifLaw fun i => c • a i) (ν.map (c • ·)) ≤ max 1 |c| * dBL (unifLaw a) ν := by
  set k := max 1 |c| with hk
  have hk1 : 1 ≤ k := le_max_left _ _
  have hk0 : 0 < k := lt_of_lt_of_le one_pos hk1
  refine Real.iSup_le (fun φ => ?_) (mul_nonneg hk0.le (dBL_nonneg _ _))
  have hφ := φ.2
  set f : E → ℝ := φ.1
  have hcont : Continuous f := hφ.2.continuous
  set ψ : E → ℝ := fun x => f (c • x) / k with hψ
  have hψBL : ψ ∈ BL1 E := by
    refine ⟨fun x => ?_, LipschitzWith.of_dist_le_mul fun x x' => ?_⟩
    · rw [hψ, abs_div, abs_of_pos hk0, div_le_one hk0]
      exact (hφ.1 _).trans hk1
    · rw [Real.dist_eq, hψ, ← sub_div, abs_div, abs_of_pos hk0, div_le_iff₀ hk0]
      have := hφ.2.dist_le_mul (c • x) (c • x')
      rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_smul₀, Real.norm_eq_abs] at this
      calc |f (c • x) - f (c • x')| ≤ |c| * dist x x' := this
        _ ≤ k * dist x x' := by gcongr; exact le_max_right _ _
        _ = ↑(1 : NNReal) * dist x x' * k := by push_cast; ring
  have hψc : Continuous ψ := (hcont.comp (continuous_const_smul c)).div_const k
  have h := abs_integral_sub_le_dBL (μ := unifLaw a) (ν := ν) hψBL
  rw [integral_unifLaw a hψc] at h
  rw [integral_unifLaw _ hcont, integral_map (by fun_prop) hcont.aestronglyMeasurable]
  have e1 : (Fintype.card W₁ : ℝ)⁻¹ * ∑ i, f (c • a i) =
      k * ((Fintype.card W₁ : ℝ)⁻¹ * ∑ i, ψ (a i)) := by
    simp only [hψ, ← Finset.sum_div]; field_simp
  have e2 : ∫ x, f (c • x) ∂ν = k * ∫ x, ψ x ∂ν := by
    simp only [hψ]; rw [integral_div]; field_simp
  rw [e1, e2, ← mul_sub, abs_mul, abs_of_pos hk0]
  exact mul_le_mul_of_nonneg_left h hk0.le

omit [SecondCountableTopology E] in
/-- `E*[2 ∧ δ ‖a_I‖] ≤ max(2, δ) d_BL(𝓛(a_I), ν) + ∫ 2 ∧ δ ‖z‖ dν`. -/
theorem avg_min_two_le (a : W₁ → E) (ν : Measure E) [IsProbabilityMeasure ν] {δ : ℝ}
    (hδ : 0 ≤ δ) :
    (Fintype.card W₁ : ℝ)⁻¹ * ∑ i, min 2 (δ * ‖a i‖) ≤
      max 2 δ * dBL (unifLaw a) ν + ∫ z, min 2 (δ * ‖z‖) ∂ν := by
  set k := max 2 δ with hk
  have hk0 : 0 < k := lt_of_lt_of_le two_pos (le_max_left _ _)
  set g : E → ℝ := fun z => min 2 (δ * ‖z‖) / k with hg
  have hgc : Continuous g := ((continuous_const.min (continuous_const.mul continuous_norm))).div_const k
  have hgBL : g ∈ BL1 E := by
    refine ⟨fun z => ?_, LipschitzWith.of_dist_le_mul fun z z' => ?_⟩
    · rw [hg, abs_div, abs_of_pos hk0, div_le_one hk0,
        abs_of_nonneg (le_min zero_le_two (by positivity))]
      exact (min_le_left _ _).trans (le_max_left _ _)
    · rw [Real.dist_eq, hg, ← sub_div, abs_div, abs_of_pos hk0, div_le_iff₀ hk0]
      calc |min 2 (δ * ‖z‖) - min 2 (δ * ‖z'‖)| ≤ |δ * ‖z‖ - δ * ‖z'‖| := abs_min_sub_min_le_max _ _ _ _ |>.trans (by simp)
        _ = δ * |‖z‖ - ‖z'‖| := by rw [← mul_sub, abs_mul, abs_of_nonneg hδ]
        _ ≤ δ * dist z z' := by gcongr; exact abs_norm_sub_norm_le z z' |>.trans (by rw [dist_eq_norm])
        _ ≤ k * dist z z' := by gcongr; exact le_max_right _ _
        _ = ↑(1 : NNReal) * dist z z' * k := by push_cast; ring
  have h := abs_integral_sub_le_dBL (μ := unifLaw a) (ν := ν) hgBL
  rw [integral_unifLaw a hgc] at h
  have e1 : (Fintype.card W₁ : ℝ)⁻¹ * ∑ i, min 2 (δ * ‖a i‖) =
      k * ((Fintype.card W₁ : ℝ)⁻¹ * ∑ i, g (a i)) := by
    simp only [hg, ← Finset.sum_div]; field_simp
  have e2 : ∫ z, min 2 (δ * ‖z‖) ∂ν = k * ∫ z, g z ∂ν := by
    simp only [hg]; rw [integral_div]; field_simp
  rw [e1, e2]
  have := (le_abs_self _).trans h
  nlinarith

/-- **The two-sample bootstrap bound**:
`d_BL(𝓛(c' a_I + b_J), 𝓛(c V₁ + V₂)) ≤ E*[2 ∧ |c' - c| ‖a_I‖] + max(1, |c|) d_BL(𝓛(a_I), ν₁) +
d_BL(𝓛(b_J), ν₂)`. -/
theorem dBL_unifLaw_smul_add_le (a : W₁ → E) (b : W₂ → E) (c' c : ℝ) (ν₁ ν₂ : Measure E)
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    dBL (unifLaw fun w : W₁ × W₂ => c' • a w.1 + b w.2)
        ((ν₁.prod ν₂).map fun p => c • p.1 + p.2) ≤
      (Fintype.card W₁ : ℝ)⁻¹ * ∑ i, min 2 (|c' - c| * ‖a i‖) +
        max 1 |c| * dBL (unifLaw a) ν₁ + dBL (unifLaw b) ν₂ := by
  have hmap : (ν₁.prod ν₂).map (fun p => c • p.1 + p.2) =
      ((ν₁.map (c • ·)).prod ν₂).map fun p => p.1 + p.2 := by
    rw [show ν₂ = ν₂.map id from Measure.map_id.symm, Measure.map_prod_map _ _
      (measurable_const_smul c) measurable_id, Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_id]
    rfl
  have h1 : dBL (unifLaw fun w : W₁ × W₂ => c' • a w.1 + b w.2)
      (unifLaw fun w : W₁ × W₂ => c • a w.1 + b w.2) ≤
      (Fintype.card W₁ : ℝ)⁻¹ * ∑ i, min 2 (|c' - c| * ‖a i‖) := by
    refine (dBL_unifLaw_le _ _).trans (le_of_eq ?_)
    have e : ∀ w : W₁ × W₂, dist (c' • a w.1 + b w.2) (c • a w.1 + b w.2) = |c' - c| * ‖a w.1‖ :=
      fun w => by rw [dist_add_right, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
    simp_rw [e]
    rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, mul_inv]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    have hc2 : (Fintype.card W₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp
  have h2 : dBL (unifLaw fun w : W₁ × W₂ => c • a w.1 + b w.2)
      ((ν₁.prod ν₂).map fun p => c • p.1 + p.2) ≤
      max 1 |c| * dBL (unifLaw a) ν₁ + dBL (unifLaw b) ν₂ := by
    rw [hmap]
    refine (dBL_unifLaw_add_le (fun i => c • a i) b (ν₁.map (c • ·)) ν₂).trans ?_
    gcongr
    exact dBL_unifLaw_smul_le a ν₁ c
  have := dBL_triangle (unifLaw fun w : W₁ × W₂ => c' • a w.1 + b w.2)
    (unifLaw fun w : W₁ × W₂ => c • a w.1 + b w.2) ((ν₁.prod ν₂).map fun p => c • p.1 + p.2)
  linarith

end QuantileProcess.PPProcess
