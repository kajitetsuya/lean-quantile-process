/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.BootstrapIntegral
import QuantileProcess.IntegratedQuantile.TailsRemarks

/-!
# Remarks on the bootstrap: scope, the linear part in `A(0, 1)`, and the counts

**Scope of the integral bootstrap.**
* The law `lawTQ` (survival function `(1 + x)^{-3/4}` on `[0, ∞)`) has an
  infinite mean while `∫_0^∞ F̄^{3/2} = 8` (`not_integrable_lawTQ`, `integral_survTQ_rpow`).
  For `X₁ ~ lawTQ` the hypotheses of both `bootstrap_integral_l1` (`E[X₋²] < ∞` and (R2)) and
  `bootstrap_integral_alexiewicz` (`E[K(X₁)²] < ∞`) hold (`integral_scope_lawTQ`), so both
  conclusions apply, with the bootstrap limit equal to the limit of the process
  (`bootstrap_integral_lawTQ`).
* Evaluation at `u = 1` is continuous in neither norm: `not_exists_eval_one_L1` (`L¹(0, 1)`) and
  `not_exists_bound_eval_one_alexiewicz`, `not_exists_eval_one_alexiewicz` (`A(0, 1)`, with the
  norm `‖f‖_{A(0,1)} = ‖primL1 f‖_∞`).

**The linear part (a), (b) in `A(0, 1)`**.
* A function of constant sign has equal `L¹(0, 1)` and `A(0, 1)` norms
  (`norm_primL1_of_nonneg`, `norm_primL1_of_nonpos`), since its primitive is monotone.
* `‖φ_x - φ_y‖_{A(0,1)} = ‖φ_x - φ_y‖_{L¹} = |K(x) - K(y)|` (`norm_primL1_phiL_sub`) and
  `‖φ_x‖_{A(0,1)} = ‖φ_x‖_{L¹} = |K(x)|` (`norm_primL1_phiL`).
* `‖ψ_x‖_{A(0,1)} ≤ |K(x)| + ∫ |K| dμ` (`norm_primL1_psiL1_le`).

**The multinomial model.** With `M_a(I) = #{j : I_j = a}` (`idxCounts`; for `α = Fin n` this is
Core's `bootWeight`):
* `∏_a M_a! · #{I : Fin k → α | M(I) = m} = k!` whenever `∑_a m_a = k`
  (`prod_factorial_mul_card_idxCounts`), so the count is the multinomial coefficient
  (`card_idxCounts_eq_multinomial`) and, for `I` uniform on `Fin n → Fin n`,
  `P(M = m) = n^{-n} n! / ∏_i m_i!` (`bootLaw_idxCounts_singleton`).
* Sums over the resample depend on `I` only through the counts:
  `∑_j h(x_{I_j}) = ∑_i M_i h(x_i)` (`sum_range_resample_eq`), hence so do the empirical cdf of
  the resample (`empCdf_resample_eq`) and `J_u𝓠_n^*`.
* The conditional law of a statistic that depends on `I` only through the counts is the image of
  the multinomial law of the counts (`bootLaw_eq_map_idxCounts`).
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal Nat

/-! ### scope of the integral bootstrap: the law `lawTQ` -/

section LawTQ

/-- The survival function `F̄(x) = (1 + x ∨ 0)^{-3/4}`. -/
noncomputable def survTQ (x : ℝ) : ℝ := (1 + max x 0) ^ (-(3 / 4 : ℝ))

private theorem bootRemark_one_le (x : ℝ) : 1 ≤ 1 + max x 0 := by linarith [le_max_right x 0]

theorem survTQ_pos (x : ℝ) : 0 < survTQ x :=
  Real.rpow_pos_of_pos (by linarith [bootRemark_one_le x]) _

theorem survTQ_le_one (x : ℝ) : survTQ x ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (bootRemark_one_le x) (by norm_num)

theorem survTQ_of_nonpos {x : ℝ} (hx : x ≤ 0) : survTQ x = 1 := by
  simp [survTQ, max_eq_right hx]

theorem survTQ_of_nonneg {x : ℝ} (hx : 0 ≤ x) : survTQ x = (1 + x) ^ (-(3 / 4 : ℝ)) := by
  simp [survTQ, max_eq_left hx]

theorem survTQ_antitone : Antitone survTQ := fun x y hxy =>
  Real.rpow_le_rpow_of_nonpos (by linarith [bootRemark_one_le x])
    (by linarith [max_le_max hxy (le_refl (0 : ℝ))]) (by norm_num)

theorem continuous_survTQ : Continuous survTQ :=
  (continuous_const.add (continuous_id.max continuous_const)).rpow_const fun x =>
    Or.inl (by linarith [bootRemark_one_le x] : (0 : ℝ) < 1 + max x 0).ne'

theorem tendsto_survTQ_atTop : Tendsto survTQ atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => (1 + x) ^ (-(3 / 4 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
      (tendsto_atTop_add_const_left _ 1 tendsto_id)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  exact (survTQ_of_nonneg hx).symm

/-- The Stieltjes function `F = 1 - F̄`. -/
noncomputable def stTQ : StieltjesFunction ℝ where
  toFun x := 1 - survTQ x
  mono' := fun x y hxy => by linarith [survTQ_antitone hxy]
  right_continuous' := fun x =>
    (continuous_const.sub continuous_survTQ).continuousAt.continuousWithinAt

theorem tendsto_stTQ_atBot : Tendsto stTQ atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot 0] with x hx
  show (0 : ℝ) = 1 - survTQ x
  rw [survTQ_of_nonpos hx, sub_self]

theorem tendsto_stTQ_atTop : Tendsto stTQ atTop (𝓝 1) := by
  have := tendsto_survTQ_atTop.const_sub 1
  rw [sub_zero] at this
  exact this

/-- The law `lawTQ` (survival function `(1 + x)^{-3/4}` on `[0, ∞)`). -/
noncomputable def lawTQ : Measure ℝ := stTQ.measure

instance : IsProbabilityMeasure lawTQ :=
  stTQ.isProbabilityMeasure tendsto_stTQ_atBot tendsto_stTQ_atTop

theorem cdf_lawTQ (t : ℝ) : cdf lawTQ t = 1 - survTQ t := by
  have h := stTQ.measure_Iic tendsto_stTQ_atBot t
  rw [cdf_eq_real, measureReal_def]
  change (stTQ.measure (Iic t)).toReal = _
  have h0 : (0 : ℝ) ≤ stTQ t := show (0 : ℝ) ≤ 1 - survTQ t by linarith [survTQ_le_one t]
  rw [h, sub_zero, ENNReal.toReal_ofReal h0]
  rfl

theorem one_sub_cdf_lawTQ (t : ℝ) : 1 - cdf lawTQ t = survTQ t := by
  rw [cdf_lawTQ]; ring

theorem lawTQ_Ioi (t : ℝ) : lawTQ (Ioi t) = ENNReal.ofReal (survTQ t) := by
  rw [lawTQ, stTQ.measure_Ioi tendsto_stTQ_atTop t]
  congr 1
  show 1 - (1 - survTQ t) = survTQ t
  ring

/-- `lawTQ` has an infinite mean: `t F̄(t)` is unbounded, against Markov's inequality. -/
theorem not_integrable_lawTQ : ¬ Integrable id lawTQ := by
  intro hi
  set C := ∫ x, |x| ∂lawTQ
  obtain ⟨s, hs⟩ := exists_nat_gt (C + 1)
  have hC0 : 0 ≤ C := integral_nonneg fun x => abs_nonneg x
  have hs1 : (1 : ℝ) ≤ s := by linarith
  have hs0 : (0 : ℝ) < s := by linarith
  set ε : ℝ := (s : ℝ) ^ 4 - 1 with hε
  have hε0 : 0 ≤ ε := by
    have : (1 : ℝ) ≤ (s : ℝ) ^ 4 := one_le_pow₀ hs1
    linarith
  have hM := mul_meas_ge_le_integral_of_nonneg (μ := lawTQ) (f := fun x => |x|)
    (ae_of_all _ fun x => abs_nonneg x) hi.abs ε
  have hsub : Ioi ε ⊆ {x : ℝ | ε ≤ |x|} := fun x hx => by
    have hx' : ε < x := hx
    simp only [mem_ofPred_eq]
    rw [abs_of_nonneg (by linarith)]
    exact hx'.le
  have hmono : lawTQ.real (Ioi ε) ≤ lawTQ.real {x : ℝ | ε ≤ |x|} :=
    measureReal_mono hsub
  have hIoi : lawTQ.real (Ioi ε) = survTQ ε := by
    rw [measureReal_def, lawTQ_Ioi, ENNReal.toReal_ofReal (survTQ_pos ε).le]
  have hsurv : survTQ ε = ((s : ℝ) ^ 3)⁻¹ := by
    rw [survTQ_of_nonneg hε0, show 1 + ε = (s : ℝ) ^ 4 by rw [hε]; ring,
      ← Real.rpow_natCast, ← Real.rpow_mul hs0.le, show ((4 : ℕ) : ℝ) * -(3 / 4) = -(3 : ℕ) by
        norm_num, Real.rpow_neg hs0.le, Real.rpow_natCast]
  have h3 : ((s : ℝ) ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hs1)
  have hkey : ε * ((s : ℝ) ^ 3)⁻¹ = s - ((s : ℝ) ^ 3)⁻¹ := by
    rw [hε]
    field_simp
  have : ε * survTQ ε ≤ C := by
    rw [← hIoi]
    exact (mul_le_mul_of_nonneg_left hmono hε0).trans hM
  rw [hsurv, hkey] at this
  linarith

/-- `F̄^{3/2} = (1 + x)^{-9/8}` on `[0, ∞)`. -/
theorem survTQ_rpow {x : ℝ} (hx : 0 ≤ x) :
    survTQ x ^ ((3 : ℝ) / 2) = (1 + x) ^ (-(9 / 8 : ℝ)) := by
  rw [survTQ_of_nonneg hx, ← Real.rpow_mul (by linarith)]
  norm_num

private theorem bootRemark_hasDerivAt {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun y : ℝ => -8 * (1 + y) ^ (-(1 / 8 : ℝ))) ((1 + x) ^ (-(9 / 8 : ℝ))) x := by
  have hx0 : (0 : ℝ) < 1 + x := by linarith
  have h := (((hasDerivAt_id' x).const_add 1).rpow_const (p := -(1 / 8 : ℝ))
    (Or.inl hx0.ne')).const_mul (-8)
  convert h using 1
  rw [show (-(1 / 8 : ℝ) - 1) = -(9 / 8) by norm_num]
  ring

private theorem bootRemark_tendsto : Tendsto (fun y : ℝ => -8 * (1 + y) ^ (-(1 / 8 : ℝ))) atTop
    (𝓝 (-8 * 0)) :=
  ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
    (tendsto_atTop_add_const_left _ 1 tendsto_id)).const_mul (-8)

private theorem bootRemark_integrableOn : IntegrableOn (fun x : ℝ => (1 + x) ^ (-(9 / 8 : ℝ))) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun x hx => bootRemark_hasDerivAt hx)
    (fun x hx => Real.rpow_nonneg (by have : (0 : ℝ) < x := hx; linarith) _) bootRemark_tendsto

/-- `∫_0^∞ F̄^{3/2} = ∫_0^∞ (1 + x)^{-9/8} dx = 8`. -/
theorem integral_survTQ_rpow :
    ∫ x in Ioi 0, (1 - cdf lawTQ x) ^ ((3 : ℝ) / 2) = 8 := by
  have hc : ∫ x in Ioi 0, (1 - cdf lawTQ x) ^ ((3 : ℝ) / 2) =
      ∫ x in Ioi 0, (1 + x) ^ (-(9 / 8 : ℝ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx => by
      rw [one_sub_cdf_lawTQ, survTQ_rpow (le_of_lt hx)]
  rw [hc, integral_Ioi_of_hasDerivAt_of_tendsto
    (bootRemark_hasDerivAt le_rfl).continuousAt.continuousWithinAt
    (fun x hx => bootRemark_hasDerivAt (le_of_lt hx)) bootRemark_integrableOn bootRemark_tendsto]
  norm_num

/-- (R2) holds for `lawTQ`. -/
theorem condC2_lawTQ : CondC2 lawTQ := by
  unfold CondC2
  refine bootRemark_integrableOn.congr_fun (fun x hx => ?_) measurableSet_Ioi
  rw [one_sub_cdf_lawTQ, survTQ_rpow (le_of_lt hx)]

/-- `lawTQ` lives on `[0, ∞)`. -/
theorem ae_nonneg_lawTQ : ∀ᵐ x ∂lawTQ, 0 ≤ x := by
  have h0 : cdf lawTQ 0 = 0 := by
    rw [cdf_lawTQ, survTQ_of_nonpos le_rfl, sub_self]
  rw [cdf_eq_real] at h0
  have h1 : lawTQ (Iic 0) = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h0
  refine ae_iff.mpr (measure_mono_null (fun x hx => ?_) h1)
  simp only [mem_ofPred_eq, not_le] at hx
  exact mem_Iic.mpr hx.le

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ} {X₀ : Ω → ℝ}

/-- **Scope of the integral bootstrap**: for `X₁ ~ lawTQ`, `E X₁ = ∞` while `∫_0^∞ F̄^{3/2} = 8`;
the hypotheses of `bootstrap_integral_l1` (`E[X₋²] < ∞` and (R2)) and of
`bootstrap_integral_alexiewicz` (`E[K(X₁)²] < ∞`) hold. -/
theorem integral_scope_lawTQ (hm : Measurable X₀) (hlaw : P.map X₀ = lawTQ) :
    ¬ Integrable X₀ P ∧ ∫ x in Ioi 0, (1 - cdf lawTQ x) ^ ((3 : ℝ) / 2) = 8 ∧
      (LeftSecondMoment lawTQ ∧ CondC2 lawTQ) ∧
      MemLp (fun ω => intSurvivalFn (cdf lawTQ) (X₀ ω)) 2 P := by
  have h2 := leftSecondMoment_of_ae_nonneg ae_nonneg_lawTQ
  have hC2 := condC2_lawTQ
  refine ⟨fun hi => not_integrable_lawTQ ?_, integral_survTQ_rpow, ⟨h2, hC2⟩, ?_⟩
  · rw [← hlaw]
    exact (integrable_map_measure aestronglyMeasurable_id hm.aemeasurable).mpr hi
  · have h := (memLp_intSurvivalFn_iff (P := P) hm).mpr (by
      rw [hlaw]
      exact ⟨h2, condC2_imp_condC3 hC2⟩)
    rwa [hlaw] at h

/-- **Scope of the integral bootstrap**: both parts of the integral bootstrap apply to i.i.d. draws
from `lawTQ`, although the mean is infinite: in `L¹(0, 1)` and in `A(0, 1)` (as `C([0, 1])`
after `primL1`) the process `J_u𝓠_n` converges in distribution to a Gaussian `ν`, and the
bootstrap law converges to the same `ν` in `d_BL`, in probability. -/
theorem bootstrap_integral_lawTQ
 (hX : IIDSample lawTQ P X) :
    ¬ Integrable (X 0) P ∧
      (∃ ν : Measure (Lp ℝ 1 unifP), ∃ _ : IsGaussian ν,
        TendstoInDistribution (fun n ω => iqProcL1 lawTQ (fun i => X i ω) n) atTop id
          (fun _ => P) ν ∧
        ∀ ε > 0, Tendsto (fun n => P {ω | ε < dBL (bootLaw n fun I =>
          contToL1 (bootIqProcC (fun i => X i ω) n I)) ν}) atTop (𝓝 0)) ∧
      (∃ ν : Measure C(unitInterval, ℝ), ∃ _ : IsGaussian ν,
        TendstoInDistribution (fun n ω => primL1 (iqProcL1 lawTQ (fun i => X i ω) n)) atTop id
          (fun _ => P) ν ∧
        ∀ ε > 0, Tendsto (fun n => P {ω | ε < dBL (bootLaw n fun I =>
          primL1 (contToL1 (bootIqProcC (fun i => X i ω) n I))) ν}) atTop (𝓝 0)) := by
  obtain ⟨hni, -, ⟨h2, hC2⟩, hK⟩ := integral_scope_lawTQ (hX.measurable 0) hX.map_eq
  obtain ⟨-, ν₁, hG₁, -, hc₁, -, -, -, h₁⟩ := bootstrap_integral_l1 hX h2 hC2
  obtain ⟨-, ν₂, hG₂, -, hc₂, -, -, -, h₂⟩ :=
    bootstrap_integral_alexiewicz hX hK
  exact ⟨hni, ⟨ν₁, hG₁, hc₁, h₁⟩, ⟨ν₂, hG₂, hc₂, h₂⟩⟩

end LawTQ

/-! ### scope of the integral bootstrap: evaluation at `1` in `A(0, 1)` -/

section EvalOne

/-- **Scope of the integral bootstrap**: evaluation at `u = 1` is not bounded in the Alexiewicz norm
`‖primL1 f‖_∞`, even on continuous functions. -/
theorem not_exists_bound_eval_one_alexiewicz :
    ¬ ∃ C : ℝ, ∀ g : ℝ → ℝ, Continuous g → ∀ hg : MemLp g 1 unifP,
      |g 1| ≤ C * ‖primL1 (hg.toLp g)‖ := by
  rintro ⟨C, hC⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (max C 0)
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (le_max_right C 0) hm
  have hm1 : 1 ≤ m := Nat.cast_pos.mp hm0
  have hc := continuous_endRamp m
  have hg : MemLp (endRamp m) 1 unifP :=
    memLp_one_iff_integrable.mpr ((hc.integrableOn_Icc (a := 0) (b := 1)).mono_set
      Ioo_subset_Icc_self)
  have hnorm : ‖hg.toLp (endRamp m)‖ = 1 / (2 * m) := by
    rw [L1.norm_eq_integral_norm, ← integral_abs_endRamp hm1]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with u hu
    rw [hu, Real.norm_eq_abs]
  have h1 := hC _ hc hg
  rw [endRamp_one hm1, abs_one] at h1
  have hA := norm_primL1_apply_le (hg.toLp (endRamp m))
  rw [hnorm] at hA
  have hA0 := norm_nonneg (primL1 (hg.toLp (endRamp m)))
  have h2 : C * ‖primL1 (hg.toLp (endRamp m))‖ ≤ max C 0 * (1 / (2 * m)) :=
    (mul_le_mul_of_nonneg_right (le_max_left C 0) hA0).trans
      (mul_le_mul_of_nonneg_left hA (le_max_right C 0))
  have h3 : max C 0 * (1 / (2 * m)) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith [le_max_right C 0]
  linarith

/-- **Scope of the integral bootstrap**: no continuous linear functional on `C([0, 1])` composed with the
primitive evaluates continuous functions at `1`. -/
theorem not_exists_eval_one_alexiewicz :
    ¬ ∃ Λ : StrongDual ℝ C(unitInterval, ℝ), ∀ g : ℝ → ℝ, Continuous g →
      ∀ hg : MemLp g 1 unifP, Λ (primL1 (hg.toLp g)) = g 1 := by
  rintro ⟨Λ, hΛ⟩
  refine not_exists_bound_eval_one_alexiewicz ⟨‖Λ‖, fun g hc hg => ?_⟩
  rw [← hΛ g hc hg, ← Real.norm_eq_abs]
  exact Λ.le_opNorm _

/-- **Scope of the integral bootstrap**: no linear functional on `L¹(0, 1)` that is continuous for the
Alexiewicz norm evaluates continuous functions at `1`. -/
theorem not_exists_linear_eval_one_alexiewicz :
    ¬ ∃ ℓ : Lp ℝ 1 unifP →ₗ[ℝ] ℝ, (∃ C : ℝ, ∀ f, |ℓ f| ≤ C * ‖primL1 f‖) ∧
      ∀ g : ℝ → ℝ, Continuous g → ∀ hg : MemLp g 1 unifP, ℓ (hg.toLp g) = g 1 := by
  rintro ⟨ℓ, ⟨C, hC⟩, hℓ⟩
  exact not_exists_bound_eval_one_alexiewicz ⟨C, fun g hc hg => by
    rw [← hℓ g hc hg]
    exact hC _⟩

end EvalOne

/-! ### The linear part (a), (b) in `A(0, 1)` -/

section LinearPartA

/-- A function of constant sign has equal `L¹(0, 1)` and `A(0, 1)` norms. -/
theorem norm_primL1_of_nonneg {f : Lp ℝ 1 unifP} (hf : 0 ≤ᵐ[unifP] f) :
    ‖primL1 f‖ = ‖f‖ := by
  refine le_antisymm (norm_primL1_apply_le f) ?_
  have h1 : primL1 f 1 = ∫ v, f v ∂unifP := by
    rw [primL1_apply]
    simp
  have h2 : ‖f‖ = ∫ v, f v ∂unifP := by
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [hf] with v hv
    exact Real.norm_of_nonneg hv
  rw [h2, ← h1]
  exact (le_abs_self _).trans (by
    rw [← Real.norm_eq_abs]
    exact ContinuousMap.norm_coe_le_norm _ _)

theorem norm_primL1_of_nonpos {f : Lp ℝ 1 unifP} (hf : f ≤ᵐ[unifP] 0) :
    ‖primL1 f‖ = ‖f‖ := by
  have h : 0 ≤ᵐ[unifP] (-f : Lp ℝ 1 unifP) := by
    filter_upwards [Lp.coeFn_neg f, hf] with v h1 h2
    rw [h1, Pi.neg_apply, Pi.zero_apply]
    have : f v ≤ 0 := h2
    linarith
  have := norm_primL1_of_nonneg h
  rwa [map_neg, norm_neg, norm_neg] at this

variable {F : ℝ → ℝ}

private theorem bootRemark_phiL_sub_sign (x y u : ℝ) :
    (y ≤ x → 0 ≤ phiL F x u - phiL F y u) ∧ (x ≤ y → phiL F x u - phiL F y u ≤ 0) := by
  unfold phiL
  split_ifs
  · exact ⟨fun h => by linarith [min_le_min h (le_refl (quantileFn F u))],
      fun h => by linarith [min_le_min h (le_refl (quantileFn F u))]⟩
  · simp

/-- **The linear part (a)** in `A(0, 1)`: `φ_x - φ_y` has the sign of `x - y`, so
`‖φ_x - φ_y‖_{A(0,1)} = ‖φ_x - φ_y‖_{L¹} = |K(x) - K(y)| ≤ |x - y|`. -/
theorem norm_primL1_phiL_sub (hF : IsCDF F) (x y : ℝ) :
    ‖primL1 ((memLp_phiL hF x).toLp (phiL F x) - (memLp_phiL hF y).toLp (phiL F y))‖ =
        ‖(memLp_phiL hF x).toLp (phiL F x) - (memLp_phiL hF y).toLp (phiL F y)‖ ∧
      ‖(memLp_phiL hF x).toLp (phiL F x) - (memLp_phiL hF y).toLp (phiL F y)‖ =
        |intSurvivalFn F x - intSurvivalFn F y| ∧
      |intSurvivalFn F x - intSurvivalFn F y| ≤ |x - y| := by
  set f := (memLp_phiL hF x).toLp (phiL F x) - (memLp_phiL hF y).toLp (phiL F y)
  have hcoe : (f : ℝ → ℝ) =ᵐ[unifP] fun u => phiL F x u - phiL F y u := by
    filter_upwards [Lp.coeFn_sub ((memLp_phiL hF x).toLp (phiL F x))
      ((memLp_phiL hF y).toLp (phiL F y)), (memLp_phiL hF x).coeFn_toLp,
      (memLp_phiL hF y).coeFn_toLp] with u h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  refine ⟨?_, ?_, (integral_abs_phiL_sub hF x y).2⟩
  · rcases le_total y x with h | h
    · refine norm_primL1_of_nonneg ?_
      filter_upwards [hcoe] with u hu
      rw [Pi.zero_apply, hu]
      exact (bootRemark_phiL_sub_sign x y u).1 h
    · refine norm_primL1_of_nonpos ?_
      filter_upwards [hcoe] with u hu
      rw [Pi.zero_apply, hu]
      exact (bootRemark_phiL_sub_sign x y u).2 h
  · rw [L1.norm_eq_integral_norm, ← (integral_abs_phiL_sub hF x y).1]
    refine integral_congr_ae ?_
    filter_upwards [hcoe] with u hu
    rw [hu, Real.norm_eq_abs]

/-- **The linear part (a)** in `A(0, 1)`: `‖φ_x‖_{A(0,1)} = ‖φ_x‖_{L¹} = |K(x)|`. -/
theorem norm_primL1_phiL (hF : IsCDF F) (x : ℝ) :
    ‖primL1 ((memLp_phiL hF x).toLp (phiL F x))‖ = ‖(memLp_phiL hF x).toLp (phiL F x)‖ ∧
      ‖(memLp_phiL hF x).toLp (phiL F x)‖ = |intSurvivalFn F x| := by
  have h0 : (memLp_phiL hF 0).toLp (phiL F 0) = 0 := by
    have hz : phiL F 0 = 0 := funext fun u => by simp [phiL]
    rw [MemLp.toLp_congr (memLp_phiL hF 0) MemLp.zero (Filter.EventuallyEq.of_eq hz)]
    exact MemLp.toLp_zero _
  have hK0 : intSurvivalFn F 0 = 0 := intervalIntegral.integral_same
  have h := norm_primL1_phiL_sub hF x 0
  rw [h0, sub_zero, hK0, sub_zero] at h
  exact ⟨h.1, h.2.1⟩

/-- **The linear part (b)** in `A(0, 1)`: `‖ψ_x‖_{A(0,1)} ≤ |K(x)| + ∫ |K| dμ`. -/
theorem norm_primL1_psiL1_le {μ : Measure ℝ} [IsProbabilityMeasure μ] (hW : CondW μ) (x : ℝ) :
    ‖primL1 (psiL1 μ x)‖ ≤ |intSurvivalFn (cdf μ) x| + ∫ y, |intSurvivalFn (cdf μ) y| ∂μ :=
  (norm_primL1_apply_le _).trans ((psiL1_props hW).2.2.2 x)

end LinearPartA

/-! ### The multinomial model of the resample -/

section Multinomial

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The counts `M_a(I) = #{j : I_j = a}` of an index map `I : Fin k → α`. -/
def idxCounts {k : ℕ} (I : Fin k → α) (a : α) : ℕ :=
  (Finset.univ.filter fun j => I j = a).card

omit [Fintype α] in
theorem idxCounts_cons {k : ℕ} (a : α) (J : Fin k → α) (b : α) :
    idxCounts (Fin.cons a J : Fin (k + 1) → α) b = idxCounts J b + if a = b then 1 else 0 := by
  simp only [idxCounts, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

theorem sum_idxCounts {k : ℕ} (I : Fin k → α) : ∑ a, idxCounts I a = k := by
  simp only [idxCounts]
  rw [← Finset.card_eq_sum_card_fiberwise (fun j _ => Finset.mem_univ (I j)), Finset.card_univ,
    Fintype.card_fin]

private theorem bootRemark_card_succ (k : ℕ) (m : α → ℕ) :
    (Finset.univ.filter fun I : Fin (k + 1) → α => idxCounts I = m).card =
      ∑ a, (Finset.univ.filter fun J : Fin k → α =>
        idxCounts (Fin.cons a J : Fin (k + 1) → α) = m).card := by
  simp only [Finset.card_filter]
  rw [← Fintype.sum_prod_type' (f := fun a (J : Fin k → α) =>
    if idxCounts (Fin.cons a J : Fin (k + 1) → α) = m then 1 else 0)]
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => α) _ _ fun p => rfl).symm

/-- `∏_a m_a! · #{I : Fin k → α | M(I) = m} = k!` whenever `∑_a m_a = k`. -/
theorem prod_factorial_mul_card_idxCounts (k : ℕ) (m : α → ℕ) (hm : ∑ a, m a = k) :
    (∏ a, (m a)!) * (Finset.univ.filter fun I : Fin k → α => idxCounts I = m).card = k ! := by
  induction k generalizing m with
  | zero =>
    have hm0 : m = 0 := funext fun a => (Finset.sum_eq_zero_iff.mp hm) a (Finset.mem_univ a)
    subst hm0
    have h : ∀ I : Fin 0 → α, idxCounts I = 0 := fun I => funext fun a => by simp [idxCounts]
    simp [h]
  | succ k ih =>
    rw [bootRemark_card_succ, Finset.mul_sum]
    have key : ∀ a, (∏ b, (m b)!) * (Finset.univ.filter fun J : Fin k → α =>
        idxCounts (Fin.cons a J : Fin (k + 1) → α) = m).card = m a * k ! := by
      intro a
      rcases hma : m a with _ | s
      · have : (Finset.univ.filter fun J : Fin k → α =>
            idxCounts (Fin.cons a J : Fin (k + 1) → α) = m) = ∅ := by
          refine Finset.filter_false_of_mem fun J _ hJ => ?_
          have := congrFun hJ a
          rw [idxCounts_cons, hma] at this
          simp at this
        rw [this, Finset.card_empty, mul_zero, zero_mul]
      · set m' := Function.update m a s with hm'
        have hfilt : (Finset.univ.filter fun J : Fin k → α =>
            idxCounts (Fin.cons a J : Fin (k + 1) → α) = m) =
            Finset.univ.filter fun J : Fin k → α => idxCounts J = m' := by
          refine Finset.filter_congr fun J _ => ?_
          constructor
          · intro hJ
            funext b
            have := congrFun hJ b
            rw [idxCounts_cons] at this
            by_cases hb : b = a
            · subst hb
              rw [hm', Function.update_self]
              simp only [↓reduceIte] at this
              omega
            · rw [hm', Function.update_of_ne hb]
              simp only [Ne.symm hb, ↓reduceIte, add_zero] at this
              exact this
          · intro hJ
            funext b
            rw [idxCounts_cons, hJ]
            by_cases hb : b = a
            · subst hb
              rw [hm', Function.update_self]
              simp [hma]
            · rw [hm', Function.update_of_ne hb]
              simp [Ne.symm hb]
        have hsum : ∑ b, m' b = k := by
          have e1 := Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ a) m
          have e2 := Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ a) m'
          have e3 : ∑ b ∈ Finset.univ \ {a}, m' b = ∑ b ∈ Finset.univ \ {a}, m b :=
            Finset.sum_congr rfl fun b hb => by
              rw [hm', Function.update_of_ne (by simpa using hb)]
          rw [e2, e3, hm', Function.update_self]
          rw [hm, hma] at e1
          omega
        have hprod : (∏ b, (m b)!) = (s + 1) * ∏ b, (m' b)! := by
          rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ a),
            Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ a) (fun b => (m' b)!)]
          have e3 : ∏ b ∈ Finset.univ \ {a}, (m' b)! = ∏ b ∈ Finset.univ \ {a}, (m b)! :=
            Finset.prod_congr rfl fun b hb => by
              rw [hm', Function.update_of_ne (by simpa using hb)]
          rw [e3, hma, hm', Function.update_self, Nat.factorial_succ]
          ring
        rw [hfilt, hprod, mul_assoc, ih m' hsum]
    rw [Finset.sum_congr rfl fun a _ => key a, ← Finset.sum_mul, hm, Nat.factorial_succ]

/-- The number of index maps with counts `m` is the multinomial coefficient
`(∑_a m_a)! / ∏_a m_a!`. -/
theorem card_idxCounts_eq_multinomial (k : ℕ) (m : α → ℕ) (hm : ∑ a, m a = k) :
    (Finset.univ.filter fun I : Fin k → α => idxCounts I = m).card =
      Nat.multinomial Finset.univ m := by
  have h1 := prod_factorial_mul_card_idxCounts k m hm
  have h2 := Nat.multinomial_spec Finset.univ m
  rw [hm, ← h1] at h2
  exact (Nat.eq_of_mul_eq_mul_left (Finset.prod_pos fun a _ => Nat.factorial_pos (m a))
    h2).symm

/-- The uniform law of a finite family at a point: `#{w | f w = b} / #W`. -/
theorem unifLaw_singleton {W B : Type*} [Fintype W] [MeasurableSpace B]
    [MeasurableSingletonClass B] [DecidableEq B] (f : W → B) (b : B) :
    unifLaw f {b} = (Fintype.card W : ℝ≥0∞)⁻¹ *
      ((Finset.univ.filter fun w => f w = b).card : ℝ≥0∞) := by
  simp only [unifLaw, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.dirac_apply' _ (measurableSet_singleton b), smul_eq_mul]
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : f w = b
  · simp [h]
  · simp [h]

/-- **The multinomial model**: under the uniform resample `I : Fin n → Fin n`, the counts
`M = (M_0, …, M_{n-1})` are multinomial with `n` trials and cell probabilities `1/n`:
`P(M = m) = n^{-n} · n! / ∏_i m_i!` for `∑_i m_i = n`. -/
theorem bootLaw_idxCounts_singleton (n : ℕ) (m : Fin n → ℕ) (hm : ∑ i, m i = n) :
    bootLaw n (fun I => idxCounts I) {m} =
      ((n : ℝ≥0∞) ^ n)⁻¹ * (Nat.multinomial Finset.univ m : ℝ≥0∞) := by
  rw [bootLaw, unifLaw_singleton, card_idxCounts_eq_multinomial n m hm]
  simp

/-- `∑_j h(x_{I_j}) = ∑_i M_i h(x_i)`: a sum over the resample depends on `I` only through the
counts. -/
theorem sum_range_resample_eq (x : ℕ → ℝ) {n : ℕ} (I : Fin n → Fin n) (h : ℝ → ℝ) :
    ∑ j ∈ Finset.range n, h (resample x n I j) = ∑ i : Fin n, (idxCounts I i : ℝ) * h (x i) := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => h (resample x n I j)),
    ← Finset.sum_fiberwise Finset.univ I]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun j hj => by
    rw [resample_coe, (Finset.mem_filter.mp hj).2], Finset.sum_const, nsmul_eq_mul]
  rfl

/-- The empirical cdf of the resample is `n^{-1} ∑_i M_i 1{x_i ≤ t}`. -/
theorem empCdf_resample_eq (x : ℕ → ℝ) {n : ℕ} (I : Fin n → Fin n) (t : ℝ) :
    empCdf (resample x n I) n t =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (idxCounts I i : ℝ) * (if x i ≤ t then 1 else 0) := by
  rw [empCdf, sum_range_resample_eq x I fun y => if y ≤ t then 1 else 0]

theorem empCdf_resample_eq_of_idxCounts_eq (x : ℕ → ℝ) {n : ℕ} {I I' : Fin n → Fin n}
    (h : idxCounts I = idxCounts I') : empCdf (resample x n I) n = empCdf (resample x n I') n :=
  funext fun t => by rw [empCdf_resample_eq, empCdf_resample_eq, h]

/-- The conditional law of a statistic that depends on `I` only through the counts is the image
of the multinomial law of the counts. -/
theorem bootLaw_eq_map_idxCounts {n : ℕ} {B : Type*} [MeasurableSpace B]
    (T : (Fin n → Fin n) → B) (hT : ∀ I I', idxCounts I = idxCounts I' → T I = T I') :
    ∃ S : (Fin n → ℕ) → B, Measurable S ∧ T = S ∘ (fun I => idxCounts I) ∧
      bootLaw n T = (bootLaw n fun I => idxCounts I).map S := by
  classical
  let S : (Fin n → ℕ) → B := fun m =>
    if h : ∃ I : Fin n → Fin n, idxCounts I = m then T h.choose else T id
  have hS : Measurable S := measurable_of_countable S
  have hTS : T = S ∘ fun I => idxCounts I := by
    funext I
    have h : ∃ I' : Fin n → Fin n, idxCounts I' = idxCounts I := ⟨I, rfl⟩
    simp only [Function.comp_apply, S, dite_eq_left_of_eq_true (eq_true h)]
    exact hT _ _ (of_eq_true (eq_true h)).choose_spec.symm
  refine ⟨S, hS, hTS, ?_⟩
  rw [bootLaw, bootLaw, BootstrapL1.map_unifLaw _ hS, ← hTS]

end Multinomial

end QuantileProcess.IntegratedQuantile
