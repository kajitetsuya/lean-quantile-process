/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.TailsRemarks
import QuantileProcess.IntegratedQuantile.TailsExact

/-!
# An example: convergence in the Alexiewicz norm but not in `L¹`

The law `μ_{1/2}` (`lawB (1/2)`, survival function `(1 + x)^{-2/3} (log(e + x))^{-1/2}` on
`[0, ∞)`) has an infinite mean; for an i.i.d. sample from it, `J_u𝓠_n` converges in
distribution in `A(0, 1)` to a centered Gaussian limit, `U_n(1) ⇝ N(0, Var K(X_1))`, and
`J_u𝓠_n` is not tight in `L¹(0, 1)` (`alexiewicz_not_l1`).

The interpretation: with exponent `β ≥ 0` in place of `1/2`, the Alexiewicz condition
`E[K(X_1)²] < ∞` holds if and only if `β > 1/3` (`condC3_lawB_iff_gt`), and the `L¹` condition
`E[X₋²] < ∞` and (R2) if and only if `β > 2/3` (`condC2_lawB_iff_gt`); see
`alexiewicz_not_l1_family`. Condition (R1) (`E[X₊^{2/3}] < ∞`) holds if and only if `β > 1`
(`condC1_lawB_iff_gt`).
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open TailsStrict (lawB)

namespace AlexNotL1

open TailsStrict

/-- `∫_0^∞ dx / ((e + x) L(x)^γ) < ∞` for `γ > 1`. -/
lemma integrableOn_inv_mul_logE_rpow_of_gt {γ : ℝ} (hγ : 1 < γ) :
    IntegrableOn (fun x => (Real.exp 1 + x)⁻¹ * logE x ^ (-γ)) (Ioi 0) := by
  have hγ1 : (0 : ℝ) < γ - 1 := by linarith
  refine integrableOn_Ioi_deriv_of_nonneg'
    (g := fun x => -(γ - 1)⁻¹ * logE x ^ (-(γ - 1)))
    (l := -(γ - 1)⁻¹ * 0) (fun x hx => ?_) (fun x hx => ?_) ?_
  · have hx0 : 0 ≤ x := hx
    have h := ((hasDerivAt_logE hx0).rpow_const (p := -(γ - 1))
      (Or.inl (logE_pos hx0).ne')).const_mul (-(γ - 1)⁻¹)
    convert h using 1
    rw [show (-(γ - 1) - 1) = -γ by ring]
    field_simp
  · have hx0 : 0 ≤ x := le_of_lt hx
    have h1 : (0 : ℝ) ≤ Real.exp 1 + x := by have := Real.exp_pos 1; linarith
    exact mul_nonneg (inv_nonneg.2 h1) (Real.rpow_nonneg (logE_pos hx0).le _)
  · exact ((tendsto_rpow_neg_atTop hγ1).comp tendsto_logE_atTop).const_mul _

/-- `G_β(x) = (1 + x)^{1/3} L(x)^{-β}`. -/
noncomputable def gG (β x : ℝ) : ℝ := (1 + x) ^ (1 / 3 : ℝ) * logE x ^ (-β)

/-- The derivative of `G_β`. -/
noncomputable def gGDeriv (β x : ℝ) : ℝ :=
  1 * (1 / 3 : ℝ) * (1 + x) ^ ((1 / 3 : ℝ) - 1) * logE x ^ (-β) +
    (1 + x) ^ (1 / 3 : ℝ) * ((Real.exp 1 + x)⁻¹ * (-β) * logE x ^ (-β - 1))

lemma hasDerivAt_gG (β : ℝ) {x : ℝ} (hx : 0 ≤ x) : HasDerivAt (gG β) (gGDeriv β x) x := by
  have hA : (0 : ℝ) < 1 + x := by linarith
  exact (((hasDerivAt_id' x).const_add 1).rpow_const (p := (1 / 3 : ℝ)) (Or.inl hA.ne')).mul
    ((hasDerivAt_logE hx).rpow_const (p := -β) (Or.inl (logE_pos hx).ne'))

lemma gG_nonneg (β : ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gG β x :=
  mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (logE_pos hx).le _)

lemma le_logE_of_exp_le {c x : ℝ} (hx : Real.exp c ≤ x) : c ≤ logE x := by
  unfold logE
  calc c = Real.log (Real.exp c) := (Real.log_exp c).symm
    _ ≤ Real.log (Real.exp 1 + x) :=
        Real.log_le_log (Real.exp_pos c) (by linarith [Real.exp_pos 1])

/-- For `x ≥ exp(6β)` (so `L(x) ≥ 6β`), `F̄_β(x) ≤ 6 G_β'(x)`. -/
lemma survT_le_gGDeriv {β x : ℝ} (hβ : 0 ≤ β) (hx : Real.exp (6 * β) ≤ x) :
    survT β x ≤ 6 * gGDeriv β x := by
  have hx0 : 0 ≤ x := le_trans (Real.exp_pos _).le hx
  have hA : (0 : ℝ) < 1 + x := by linarith
  have hL := logE_pos hx0
  have hL6 := le_logE_of_exp_le hx
  rw [survT_of_nonneg _ hx0]
  unfold survB gGDeriv
  have e3 : logE x ^ (-β - 1) = logE x ^ (-β) * (logE x)⁻¹ := by
    rw [Real.rpow_sub hL, Real.rpow_one]; exact div_eq_mul_inv _ _
  rw [show (1 / 3 : ℝ) - 1 = -(2 / 3) by norm_num, one_add_rpow_third hx0, e3]
  have hu : (1 + x) * (Real.exp 1 + x)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by linarith [Real.exp_pos 1])]
    linarith [one_le_exp_one]
  have hu0 : 0 ≤ (1 + x) * (Real.exp 1 + x)⁻¹ :=
    mul_nonneg hA.le (inv_nonneg.2 (by linarith [Real.exp_pos 1]))
  have hv : β * (logE x)⁻¹ ≤ 1 / 6 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hL]; linarith
  have hv0 : 0 ≤ β * (logE x)⁻¹ := mul_nonneg hβ (inv_nonneg.2 hL.le)
  have huv : (1 + x) * (Real.exp 1 + x)⁻¹ * (β * (logE x)⁻¹) ≤ 1 * (1 / 6) :=
    mul_le_mul hu hv hv0 zero_le_one
  have hp := Real.rpow_nonneg hA.le (-(2 / 3 : ℝ))
  have hq := Real.rpow_nonneg hL.le (-β)
  nlinarith [mul_nonneg (mul_nonneg hp hq) (sub_nonneg.2 huv)]

/-- `K_β ≤ K_β(exp(6β)) + 6 G_β` on `[0, ∞)`. -/
lemma kB_le_gG {β x : ℝ} (hβ : 0 ≤ β) (hx : 0 ≤ x) :
    kB β x ≤ kB β (Real.exp (6 * β)) + 6 * gG β x := by
  rcases le_total x (Real.exp (6 * β)) with h | h
  · have := kB_monotone β h
    have := gG_nonneg β hx
    linarith
  · have hd : ∀ y ∈ Ici (Real.exp (6 * β)), HasDerivAt (fun y => 6 * gG β y - kB β y)
        (6 * gGDeriv β y - survT β y) y := by
      intro y hy
      have hy0 : 0 ≤ y := le_trans (Real.exp_pos _).le hy
      exact ((hasDerivAt_gG β hy0).const_mul 6).sub (hasDerivAt_kB _ y)
    have hmono : MonotoneOn (fun y => 6 * gG β y - kB β y) (Ici (Real.exp (6 * β))) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun y => 6 * gGDeriv β y - survT β y) (convex_Ici _)
        (fun y hy => (hd y hy).continuousAt.continuousWithinAt) (fun y hy => ?_)
        (fun y hy => ?_)
      · rw [interior_Ici] at hy ⊢
        exact (hd y (mem_Ici.2 (le_of_lt (mem_Ioi.1 hy)))).hasDerivWithinAt
      · rw [interior_Ici] at hy
        have := survT_le_gGDeriv hβ (le_of_lt hy)
        linarith
    have h1 := hmono (mem_Ici.2 le_rfl) h h
    have h2 := gG_nonneg β (Real.exp_pos (6 * β)).le
    simp only at h1
    linarith

/-- (R3) holds for `β > 1/3`: `K F̄² ≤ C F̄² + 6 G F̄² ≤ C (1 + x)^{-4/3} + 6 (1 + x)^{-1}
L^{-3β}`. -/
theorem condC3_lawB_of_gt {β : ℝ} (hβ0 : 0 ≤ β) (hβ : 1 / 3 < β) :
    CondC3 (lawB β) := by
  rw [condC3_lawB_iff β hβ0]
  refine ((integrableOn_one_add_rpow.const_mul (2 * kB β (Real.exp (6 * β)))).add
      ((integrableOn_inv_mul_logE_rpow_of_gt (γ := β * 3) (by linarith)).const_mul
        (12 * Real.exp 1))).mono'
    (by fun_prop : Measurable fun t =>
      survT β t * (2 * kB β t * survT β t)).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)
  have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
  have hA : (0 : ℝ) < 1 + x := by linarith
  have hL := logE_pos hx0
  have hk0 := kB_nonneg β hx0
  have hC := kB_nonneg β (Real.exp_pos (6 * β)).le
  have hk : kB β x ≤ kB β (Real.exp (6 * β)) +
      6 * ((1 + x) * (1 + x) ^ (-(2 / 3 : ℝ)) * logE x ^ (-β)) := by
    have := kB_le_gG hβ0 hx0
    unfold gG at this
    rw [one_add_rpow_third hx0] at this
    exact this
  rw [Real.norm_of_nonneg (mul_nonneg (survT_pos _ x).le
    (mul_nonneg (mul_nonneg zero_le_two hk0) (survT_pos _ x).le)), survT_of_nonneg _ hx0]
  unfold survB
  simp only [Pi.add_apply]
  have hp2 : ((1 + x) ^ (-(2 / 3 : ℝ))) ^ 2 = (1 + x) ^ (-(4 / 3 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le,
      show -(2 / 3 : ℝ) * ((2 : ℕ) : ℝ) = -(4 / 3) by norm_num]
  have hp3 : (1 + x) * ((1 + x) ^ (-(2 / 3 : ℝ))) ^ 3 = (1 + x)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le,
      show -(2 / 3 : ℝ) * ((3 : ℕ) : ℝ) = -2 by norm_num, Real.rpow_neg hA.le, Real.rpow_two]
    field_simp
  have hq3 : (logE x ^ (-β)) ^ 3 = logE x ^ (-(β * 3)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    congr 1; push_cast; ring
  have hq1 : logE x ^ (-β) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_logE hx0) (by linarith)
  have hq0 : 0 ≤ logE x ^ (-β) := Real.rpow_nonneg hL.le _
  have hr0 : 0 ≤ logE x ^ (-(β * 3)) := Real.rpow_nonneg hL.le _
  have hI := inv_one_add_le hx0
  set p := (1 + x) ^ (-(2 / 3 : ℝ)) with hp
  set q := logE x ^ (-β) with hq
  set k := kB β x with hkdef
  set C := kB β (Real.exp (6 * β)) with hCdef
  have hq2 : p ^ 2 * q ^ 2 ≤ p ^ 2 := by
    have : q ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg p]
  calc p * q * (2 * k * (p * q)) = 2 * k * (p ^ 2 * q ^ 2) := by ring
    _ ≤ 2 * (C + 6 * ((1 + x) * p * q)) * (p ^ 2 * q ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 2 * C * (p ^ 2 * q ^ 2) + 12 * ((1 + x) * p ^ 3) * q ^ 3 := by ring
    _ ≤ 2 * C * p ^ 2 + 12 * ((1 + x) * p ^ 3) * q ^ 3 := by
        have := mul_le_mul_of_nonneg_left hq2 (by linarith : (0 : ℝ) ≤ 2 * C)
        linarith
    _ = 2 * C * (1 + x) ^ (-(4 / 3 : ℝ)) + 12 * ((1 + x)⁻¹ * logE x ^ (-(β * 3))) := by
        rw [hp2, hp3, hq3]; ring
    _ ≤ 2 * C * (1 + x) ^ (-(4 / 3 : ℝ)) +
        12 * Real.exp 1 * ((Real.exp 1 + x)⁻¹ * logE x ^ (-(β * 3))) := by
        nlinarith [mul_le_mul_of_nonneg_right hI hr0]

/-- (R2) holds for `β > 2/3`: `F̄_β^{3/2} = (1 + x)^{-1} L^{-3β/2}`. -/
theorem condC2_lawB_of_gt {β : ℝ} (hβ0 : 0 ≤ β) (hβ : 2 / 3 < β) :
    CondC2 (lawB β) := by
  unfold CondC2
  simp_rw [one_sub_cdf_lawB β hβ0]
  refine ((integrableOn_inv_mul_logE_rpow_of_gt (γ := β * (3 / 2)) (by linarith)).const_mul
      (Real.exp 1)).mono'
    (by fun_prop : Measurable fun x => survT β x ^ ((3 : ℝ) / 2)).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)
  have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
  have hL := logE_pos hx0
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (survT_pos β x).le _), survT_of_nonneg β hx0,
    survB_rpow β hx0, show (-(2 / 3 : ℝ) * (3 / 2)) = -1 by norm_num,
    show (-β * (3 / 2)) = -(β * (3 / 2)) by ring, Real.rpow_neg_one]
  have p := Real.rpow_nonneg hL.le (-(β * (3 / 2)))
  calc (1 + x)⁻¹ * logE x ^ (-(β * (3 / 2)))
      ≤ Real.exp 1 * (Real.exp 1 + x)⁻¹ * logE x ^ (-(β * (3 / 2))) :=
        mul_le_mul_of_nonneg_right (inv_one_add_le hx0) p
    _ = Real.exp 1 * ((Real.exp 1 + x)⁻¹ * logE x ^ (-(β * (3 / 2)))) := by ring

/-- (R1) holds for `β > 1`: `t^{-1/3} F̄_β(t) ≤ 2e (e + t)^{-1} L(t)^{-β}` for `t ≥ 1`. -/
theorem condC1_lawB_of_gt {β : ℝ} (hβ0 : 0 ≤ β) (hβ : 1 < β) :
    CondC1 (lawB β) := by
  unfold CondC1
  rw [integrable_pow_lawB_iff β hβ0 (by norm_num : (0 : ℝ) < 2 / 3),
    ← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  have hmeas : Measurable fun t => survT β t * t ^ ((2 : ℝ) / 3 - 1) := by fun_prop
  refine IntegrableOn.union ?_ ?_
  · have hi : IntegrableOn (fun t : ℝ => t ^ ((2 : ℝ) / 3 - 1)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    refine hi.mono' hmeas.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_)
    have h1 := survT_le_one hβ0 t
    have h2 := Real.rpow_nonneg ht.1.le ((2 : ℝ) / 3 - 1)
    rw [Real.norm_of_nonneg (mul_nonneg (survT_pos β t).le h2)]
    nlinarith
  · have hi : IntegrableOn (fun x => (Real.exp 1 + x)⁻¹ * logE x ^ (-β)) (Ioi 1) :=
      (integrableOn_inv_mul_logE_rpow_of_gt hβ).mono_set (Ioi_subset_Ioi zero_le_one)
    refine (hi.const_mul (2 * Real.exp 1)).mono' hmeas.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
    have ht1 : (1 : ℝ) < t := ht
    have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht1
    have hA : (0 : ℝ) < 1 + t := by linarith
    have hL := logE_pos ht0.le
    rw [Real.norm_of_nonneg (mul_nonneg (survT_pos β t).le (Real.rpow_nonneg ht0.le _)),
      survT_of_nonneg β ht0.le]
    unfold survB
    -- `t^{-1/3} ≤ ((1 + t)/2)^{-1/3} = 2^{1/3} (1 + t)^{-1/3} ≤ 2 (1 + t)^{-1/3}`
    have h1 : t ^ ((2 : ℝ) / 3 - 1) ≤ 2 * (1 + t) ^ (-(1 / 3 : ℝ)) := by
      rw [show (2 : ℝ) / 3 - 1 = -(1 / 3) by norm_num]
      have a1 : t ^ (-(1 / 3 : ℝ)) ≤ ((1 + t) / 2) ^ (-(1 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
      have a2 : ((1 + t) / 2) ^ (-(1 / 3 : ℝ)) =
          (1 + t) ^ (-(1 / 3 : ℝ)) * (2 : ℝ) ^ (1 / 3 : ℝ) := by
        rw [Real.div_rpow hA.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          div_eq_mul_inv, inv_inv]
      have a3 : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      have a4 := Real.rpow_nonneg hA.le (-(1 / 3 : ℝ))
      rw [a2] at a1
      nlinarith
    have h3 : (1 + t) ^ (-(2 / 3 : ℝ)) * (1 + t) ^ (-(1 / 3 : ℝ)) = (1 + t)⁻¹ := by
      rw [← Real.rpow_add hA, show (-(2 / 3 : ℝ) + -(1 / 3)) = -1 by norm_num,
        Real.rpow_neg_one]
    have hI := inv_one_add_le ht0.le
    have p1 : 0 ≤ (1 + t) ^ (-(2 / 3 : ℝ)) := Real.rpow_nonneg hA.le _
    have p2 : 0 ≤ logE t ^ (-β) := Real.rpow_nonneg hL.le _
    calc (1 + t) ^ (-(2 / 3 : ℝ)) * logE t ^ (-β) * t ^ ((2 : ℝ) / 3 - 1)
        ≤ (1 + t) ^ (-(2 / 3 : ℝ)) * logE t ^ (-β) * (2 * (1 + t) ^ (-(1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg p1 p2)
      _ = 2 * ((1 + t) ^ (-(2 / 3 : ℝ)) * (1 + t) ^ (-(1 / 3 : ℝ))) * logE t ^ (-β) := by
          ring
      _ = 2 * (1 + t)⁻¹ * logE t ^ (-β) := by rw [h3]
      _ ≤ 2 * (Real.exp 1 * (Real.exp 1 + t)⁻¹) * logE t ^ (-β) := by gcongr
      _ = 2 * Real.exp 1 * ((Real.exp 1 + t)⁻¹ * logE t ^ (-β)) := by ring

end AlexNotL1

theorem condC3_lawB_iff_gt {β : ℝ} (hβ : 0 ≤ β) : CondC3 (lawB β) ↔ 1 / 3 < β := by
  refine ⟨fun h => ?_, AlexNotL1.condC3_lawB_of_gt hβ⟩
  by_contra hle
  exact TailsStrict.not_condC3_lawB hβ (not_lt.1 hle) h

theorem condC2_lawB_iff_gt {β : ℝ} (hβ : 0 ≤ β) : CondC2 (lawB β) ↔ 2 / 3 < β := by
  refine ⟨fun h => ?_, AlexNotL1.condC2_lawB_of_gt hβ⟩
  by_contra hle
  exact TailsStrict.not_condC2_lawB hβ (not_lt.1 hle) h

/-- (R1) for `μ_β` holds if and only if `β > 1`. -/
theorem condC1_lawB_iff_gt {β : ℝ} (hβ : 0 ≤ β) : CondC1 (lawB β) ↔ 1 < β := by
  refine ⟨fun h => ?_, AlexNotL1.condC1_lawB_of_gt hβ⟩
  by_contra hle
  exact TailsStrict.not_condC1_lawB hβ (not_lt.1 hle) h

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ}

/-- **Alexiewicz but not `L¹`**, the interpretation: for the law `μ_β`, the exact condition in
`A(0, 1)` holds if and only if `β > 1/3`, and the exact condition in `L¹(0, 1)` if and only if
`β > 2/3`. -/
theorem alexiewicz_not_l1_family {X₀ : Ω → ℝ} (hm : Measurable X₀) {β : ℝ} (hβ : 0 ≤ β)
    (hlaw : P.map X₀ = lawB β) :
    (MemLp (fun ω => intSurvivalFn (cdf (lawB β)) (X₀ ω)) 2 P ↔ 1 / 3 < β) ∧
      (LeftSecondMoment (lawB β) ∧ CondC2 (lawB β) ↔ 2 / 3 < β) := by
  have h2 := leftSecondMoment_of_ae_nonneg (TailsStrict.ae_nonneg_lawB β hβ)
  constructor
  · have h := memLp_intSurvivalFn_iff (P := P) hm
    rw [hlaw] at h
    rw [h, condC3_lawB_iff_gt hβ]
    exact and_iff_right h2
  · rw [condC2_lawB_iff_gt hβ]
    exact and_iff_right h2

/-- `E[K(X₁)²] < ∞` for `μ_{1/2}`. -/
theorem memLp_intSurvivalFn_lawB_half (hX : IIDSample (lawB (1 / 2)) P X) :
    MemLp (fun ω => intSurvivalFn (cdf (lawB (1 / 2))) (X 0 ω)) 2 P := by
  have h := memLp_intSurvivalFn_iff (P := P) (hX.measurable 0)
  rw [hX.map_eq] at h
  exact h.mpr ⟨leftSecondMoment_of_ae_nonneg (TailsStrict.ae_nonneg_lawB _ (by norm_num)),
    TailsStrict.condC3_lawB_half⟩

/-- **Alexiewicz but not `L¹`, the non-tightness in `L¹(0, 1)`**: for an i.i.d. sample from
`μ_{1/2}`, `J_u𝓠_n` is not tight in `L¹(0, 1)` (since (R2) fails, by
`leftSecondMoment_condC2_of_isTightMeasureSet`). -/
theorem alexiewicz_not_l1_not_tight (hX : IIDSample (lawB (1 / 2)) P X) :
    ¬ IsTightMeasureSet
      (range fun n => P.map (fun ω => iqProcL1 (lawB (1 / 2)) (fun i => X i ω) n)) := fun ht =>
  TailsStrict.not_condC2_lawB (β := 1 / 2) (by norm_num) (by norm_num)
    (leftSecondMoment_condC2_of_isTightMeasureSet hX
      (TailsStrict.condW_lawB _ (by norm_num)) ht).2

/-- **Alexiewicz but not `L¹`**. The convergence in `A(0, 1)` uses the Donsker theorem for VC
classes (`DonskerVCContinuous`, proved as `External.donskerVCContinuous`); the non-tightness in
`L¹(0, 1)` is `alexiewicz_not_l1_not_tight`. -/
theorem alexiewicz_not_l1
    (hX : IIDSample (lawB (1 / 2)) P X) :
    (∀ᵐ ω ∂P, 0 ≤ X 0 ω) ∧ ¬ Integrable (X 0) P ∧ CondW (lawB (1 / 2)) ∧
      (∃ ν : Measure C(unitInterval, ℝ), ∃ _ : IsGaussian ν,
        (∀ L : StrongDual ℝ C(unitInterval, ℝ), ∫ g, L g ∂ν = 0) ∧
        (∀ᵐ g ∂ν, g 0 = 0) ∧
        TendstoInDistribution (fun n ω => primL1 (iqProcL1 (lawB (1 / 2)) (fun i => X i ω) n))
          atTop id (fun _ => P) ν ∧
        TendstoInDistribution
          (fun n ω => primL1 (iqProcL1 (lawB (1 / 2)) (fun i => X i ω) n) 1) atTop id
          (fun _ => P)
          (gaussianReal 0
            (Var[fun ω => intSurvivalFn (cdf (lawB (1 / 2))) (X 0 ω); P]).toNNReal)) ∧
      ¬ IsTightMeasureSet
        (range fun n => P.map (fun ω => iqProcL1 (lawB (1 / 2)) (fun i => X i ω) n)) := by
  have hm := hX.measurable 0
  have hpos : ∀ᵐ ω ∂P, 0 ≤ X 0 ω := by
    refine ae_of_ae_map hm.aemeasurable ?_
    rw [hX.map_eq]
    exact TailsStrict.ae_nonneg_lawB _ (by norm_num)
  refine ⟨hpos, fun hi => ?_, TailsStrict.condW_lawB _ (by norm_num),
    alexiewicz_exact_limit hX (memLp_intSurvivalFn_lawB_half hX),
    alexiewicz_not_l1_not_tight hX⟩
  refine TailsStrict.not_integrable_lawB (β := 1 / 2) (by norm_num) (by norm_num) ?_
  rw [← hX.map_eq]
  exact (integrable_map_measure aestronglyMeasurable_id hm.aemeasurable).mpr hi

end QuantileProcess.IntegratedQuantile
