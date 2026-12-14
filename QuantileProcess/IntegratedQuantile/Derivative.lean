/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.Core.Cdf.Quantile
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UnitInterval

/-!
# The derivative of the inverse map

At the primitive level the derivative of `G̃ ↦ G⁻¹` at `F̃` in the direction `h ∈ A` is
`u ↦ (Jh)(α_F) - (Jh)(Q(u))` on `[0, 1]`. With `H = Jh ∈ C(EReal, ℝ)`, the map
`H ↦ H(α_F) - H ∘ Q` is a continuous linear map into `C([0, 1])` of norm at most `2`, whose
values vanish at `0`.

`invDeriv F` is total: it is this map when the extended quantile `extQuantile F` is continuous
on `[0, 1]` (which holds when `F` is a cdf whose quantile is continuous on `(0, 1)`), and the
junk value `0` otherwise.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology QuantileProcess.Core

variable {F : ℝ → ℝ}

/-- The primitive of the derivative in the direction with primitive `H`:
`u ↦ H(α_F) - H(Q(u))`. -/
noncomputable def invDerivFun (F : ℝ → ℝ) (H : C(EReal, ℝ)) (u : ℝ) : ℝ :=
  H (lowerEnd F) - H (extQuantile F u)

@[simp] theorem invDerivFun_zero (H : C(EReal, ℝ)) : invDerivFun F H 0 = 0 := by
  simp [invDerivFun]

theorem abs_invDerivFun_le (H : C(EReal, ℝ)) (u : ℝ) : |invDerivFun F H u| ≤ 2 * ‖H‖ := by
  have h1 := H.norm_coe_le_norm (lowerEnd F)
  have h2 := H.norm_coe_le_norm (extQuantile F u)
  rw [Real.norm_eq_abs] at h1 h2
  unfold invDerivFun
  calc |H (lowerEnd F) - H (extQuantile F u)|
      ≤ |H (lowerEnd F)| + |H (extQuantile F u)| := abs_sub _ _
    _ ≤ 2 * ‖H‖ := by linarith

open Classical in
/-- The derivative of the inverse map at `F`: `H ↦ H(α_F) - H ∘ Q` as a continuous linear map
`C(EReal, ℝ) → C([0, 1], ℝ)` with operator norm at most `2`. It is defined when the extended
quantile of `F` is continuous on `[0, 1]`, and is `0` otherwise. -/
noncomputable def invDeriv (F : ℝ → ℝ) : C(EReal, ℝ) →L[ℝ] C(unitInterval, ℝ) :=
  if hc : ContinuousOn (extQuantile F) (Icc 0 1) then
    LinearMap.mkContinuous
      { toFun := fun H =>
          ⟨fun u => invDerivFun F H u, continuous_const.sub (H.continuous.comp hc.domRestrict)⟩
        map_add' := fun H K => by ext u; simp only [invDerivFun]; simp; ring
        map_smul' := fun c H => by ext u; simp only [invDerivFun]; simp; ring }
      2 fun H => (ContinuousMap.norm_le _ (by positivity)).mpr fun u => by
        rw [Real.norm_eq_abs]; exact abs_invDerivFun_le H u
  else 0

theorem invDeriv_apply (hF : IsCDF F) (hQ : ContinuousOn (quantileFn F) (Ioo 0 1))
    (H : C(EReal, ℝ)) (u : unitInterval) : invDeriv F H u = invDerivFun F H u := by
  rw [invDeriv, dite_eq_left (hF.continuousOn_extQuantile hQ)]
  rfl

theorem norm_invDeriv_le (F : ℝ → ℝ) : ‖invDeriv F‖ ≤ 2 := by
  unfold invDeriv
  split_ifs
  · exact LinearMap.mkContinuous_norm_le _ zero_le_two _
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun x => by simp

/-- The derivative takes values in `C₀([0, 1])`. -/
@[simp] theorem invDeriv_apply_zero (F : ℝ → ℝ) (H : C(EReal, ℝ)) : invDeriv F H 0 = 0 := by
  unfold invDeriv
  split_ifs
  · exact invDerivFun_zero H
  · rfl

end QuantileProcess.IntegratedQuantile
