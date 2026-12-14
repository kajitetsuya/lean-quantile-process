/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.TailsExact
import QuantileProcess.IntegratedQuantile.TailsBeta

/-!
# Remarks on the exact conditions

Let `X₁, X₂, …` be i.i.d. with law `μ`, cdf `F`, quantile function `Q`, and let
`W_n = √n (GL_n - GL)` be the integrated quantile process (`iqProc μ x n`, and `iqProcL1 μ x n`
in `L¹(0, 1)`). The Alexiewicz space `A(0, 1)` is represented by primitives through `primL1`.

* `separation`, `separation_lawB`: a law with `E[X₋²] < ∞` and (R3) but not (R2) has an infinite
  mean, and for it `W_n` converges in `A(0, 1)` but is not tight in `L¹(0, 1)`. The law `μ_{1/2}`
  (survival function `(1 + x)^{-2/3} (log (e + x))^{-1/2}` on `[0, ∞)`) is such a law.
* The endpoint `u = 1`:
  - `endRamp m` is the convex function `e_m(u) = m (u - 1 + 1/m)₊` with `e_m(0) = 0`,
    `e_m(1) = 1` and `‖e_m‖_{L¹(0,1)} = 1/(2m)`, so evaluation at `1` is not a continuous linear
    functional on `L¹(0, 1)` (`not_exists_eval_one_L1`);
  - `integral_mul_iqProc_eq`: `∫_0^1 φ W_n = √n ∫_0^1 H_φ (Q_n - Q)` with `H_φ(v) = ∫_v^1 φ`,
    and `|H_φ(v)| ≤ ‖φ‖_∞ (1 - v)` (`abs_integral_Ioo_le`);
  - `iqProc_one_eq`: under a finite mean, `W_n(1) = n^{-1/2} ∑_{i<n} (X_i - E X_1)`.
* Tails:
  - `tails_finite_mean`: under a finite mean, `W_n` converges in `L¹(0, 1)`, and in `A(0, 1)`, if
    and only if `E[X₋²] < ∞`; `tails_nonneg`: it always converges for nonnegative variables with
    a finite mean;
  - `leftSecondMoment_of_isTightMeasureSet`: under (W), `E[X₋²] < ∞` is necessary for tightness
    in both topologies;
  - `tails_lawB_one`: for the law `μ_1` (survival function `(1 + x)^{-2/3} / log(e + x)` on
    `[0, ∞)`; nonnegative, (R2) holds, `E[X₊^r] = ∞` for every `r ≥ 2/3`, in particular an
    infinite mean), `W_n` converges in `L¹(0, 1)` to a centered Gaussian limit.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal
open TailsStrict (lawB)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} {X : ℕ → Ω → ℝ}

/-- A law carried by `[0, ∞)` has `E[X₋²] = 0 < ∞`. -/
theorem leftSecondMoment_of_ae_nonneg {μ : Measure ℝ} (hpos : ∀ᵐ x ∂μ, 0 ≤ x) :
    LeftSecondMoment μ := by
  refine MemLp.zero.ae_eq ?_
  filter_upwards [hpos] with x hx
  rw [Pi.zero_apply]
  exact (max_eq_right (by linarith)).symm

/-! ### Separation of the two topologies -/

/-- **Separation.** If `E[X₋²] < ∞` and (R3) hold but (R2) fails, then (W) holds, `W_n`
converges in distribution in `A(0, 1)`, `W_n` is not tight in `L¹(0, 1)`, and the mean is
infinite. -/
theorem separation
    (hX : IIDSample μ P X) (h2 : LeftSecondMoment μ) (hC3 : CondC3 μ) (hC2 : ¬ CondC2 μ) :
    CondW μ ∧
      (∃ ν : Measure C(unitInterval, ℝ), ∃ _ : IsProbabilityMeasure ν,
        TendstoInDistribution (fun n ω => primL1 (iqProcL1 μ (fun i => X i ω) n)) atTop id
          (fun _ => P) ν) ∧
      ¬ IsTightMeasureSet (range fun n => P.map (fun ω => iqProcL1 μ (fun i => X i ω) n)) ∧
      ¬ Integrable (X 0) P := by
  have hK : MemLp (fun ω => intSurvivalFn (cdf μ) (X 0 ω)) 2 P := by
    obtain ⟨hXm, -, -, rfl⟩ := hX
    exact (memLp_intSurvivalFn_iff (hXm 0)).mpr ⟨h2, hC3⟩
  have hW : CondW μ := by
    obtain ⟨hXm, -, -, rfl⟩ := hX
    exact condW_of_memLp_intSurvivalFn (hXm 0) hK
  have := hX.isProbabilityMeasure
  obtain ⟨ν, hG, -, -, hconv, -⟩ := alexiewicz_exact_limit hX hK
  refine ⟨hW, ⟨ν, inferInstance, hconv⟩, fun ht => hC2 (leftSecondMoment_condC2_of_isTightMeasureSet hX hW ht).2,
    fun hi => hC2 (condC2_of_integrable ?_)⟩
  rw [← hX.map_eq]
  exact (integrable_map_measure aestronglyMeasurable_id (hX.measurable 0).aemeasurable).mpr hi

/-- **Separation** for the law `μ_{1/2}`. -/
theorem separation_lawB
    (hX : IIDSample (lawB (1 / 2)) P X) :
    CondW (lawB (1 / 2)) ∧
      (∃ ν : Measure C(unitInterval, ℝ), ∃ _ : IsProbabilityMeasure ν,
        TendstoInDistribution
          (fun n ω => primL1 (iqProcL1 (lawB (1 / 2)) (fun i => X i ω) n)) atTop id
          (fun _ => P) ν) ∧
      ¬ IsTightMeasureSet
        (range fun n => P.map (fun ω => iqProcL1 (lawB (1 / 2)) (fun i => X i ω) n)) ∧
      ¬ Integrable (X 0) P :=
  separation hX
    (leftSecondMoment_of_ae_nonneg (TailsStrict.ae_nonneg_lawB _ (by norm_num)))
    TailsStrict.condC3_lawB_half (TailsStrict.not_condC2_lawB (by norm_num) (by norm_num))

/-! ### The endpoint `u = 1` -/

/-- `e_m(u) = m (u - 1 + 1/m)₊`. -/
noncomputable def endRamp (m : ℕ) (u : ℝ) : ℝ := m * max (u - 1 + (m : ℝ)⁻¹) 0

theorem endRamp_zero {m : ℕ} (hm : 1 ≤ m) : endRamp m 0 = 0 := by
  have hinv : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hm)
  simp only [endRamp]
  rw [max_eq_right (by linarith), mul_zero]

theorem endRamp_one {m : ℕ} (hm : 1 ≤ m) : endRamp m 1 = 1 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  simp only [endRamp]
  rw [sub_self, zero_add, max_eq_left (inv_nonneg.mpr hm0.le), mul_inv_cancel₀ hm0.ne']

theorem continuous_endRamp (m : ℕ) : Continuous (endRamp m) := by
  unfold endRamp
  exact continuous_const.mul
    (((continuous_id.sub continuous_const).add continuous_const).max continuous_const)

theorem convexOn_endRamp (m : ℕ) : ConvexOn ℝ univ (endRamp m) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [endRamp, smul_eq_mul]
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set c : ℝ := (m : ℝ)⁻¹ with hc
  have hx := mul_le_mul_of_nonneg_left (le_max_left (x - 1 + c) 0) ha
  have hy := mul_le_mul_of_nonneg_left (le_max_left (y - 1 + c) 0) hb
  have hx0 := mul_nonneg ha (le_max_right (x - 1 + c) 0)
  have hy0 := mul_nonneg hb (le_max_right (y - 1 + c) 0)
  have key : max (a * x + b * y - 1 + c) 0 ≤
      a * max (x - 1 + c) 0 + b * max (y - 1 + c) 0 := by
    refine max_le ?_ (by linarith)
    have e : a * x + b * y - 1 + c = a * (x - 1 + c) + b * (y - 1 + c) := by
      linear_combination (1 - c) * hab
    linarith
  calc (m : ℝ) * max (a * x + b * y - 1 + c) 0
      ≤ m * (a * max (x - 1 + c) 0 + b * max (y - 1 + c) 0) :=
        mul_le_mul_of_nonneg_left key hm
    _ = a * (m * max (x - 1 + c) 0) + b * (m * max (y - 1 + c) 0) := by ring

theorem integral_abs_endRamp {m : ℕ} (hm : 1 ≤ m) :
    ∫ u in Ioo 0 1, |endRamp m u| = 1 / (2 * m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hinv : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hm)
  have hinv0 : 0 < (m : ℝ)⁻¹ := inv_pos.mpr hm0
  have habs : (fun u => |endRamp m u|) = endRamp m := funext fun u =>
    abs_of_nonneg (mul_nonneg hm0.le (le_max_right _ _))
  rw [habs, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hc := continuous_endRamp m
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 - (m : ℝ)⁻¹)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h1 : ∫ u in (0 : ℝ)..(1 - (m : ℝ)⁻¹), endRamp m u = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
    · simp
    intro u hu
    rw [uIcc_of_le (by linarith)] at hu
    simp only [endRamp]
    rw [max_eq_right (by linarith [hu.2]), mul_zero]
  have h2 : ∫ u in (1 - (m : ℝ)⁻¹)..1, endRamp m u =
      ∫ u in (1 - (m : ℝ)⁻¹)..1, (m : ℝ) * (u - (1 - (m : ℝ)⁻¹)) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (by linarith)] at hu
    simp only [endRamp]
    rw [max_eq_left (by linarith [hu.1])]
    ring
  have h3 := intervalIntegral.integral_comp_sub_right (a := 1 - (m : ℝ)⁻¹) (b := 1)
    (fun x : ℝ => x) (1 - (m : ℝ)⁻¹)
  rw [h1, h2, zero_add, intervalIntegral.integral_const_mul, h3, integral_id]
  field_simp
  ring

/-- Evaluation at `1` is not a continuous linear functional on `L¹(0, 1)`: no continuous linear
`Λ` satisfies `Λ g = g(1)` for every continuous `g`. -/
theorem not_exists_eval_one_L1 :
    ¬ ∃ Λ : StrongDual ℝ (Lp ℝ 1 unifP), ∀ g : ℝ → ℝ, Continuous g →
      ∀ hg : MemLp g 1 unifP, Λ (hg.toLp g) = g 1 := by
  rintro ⟨Λ, hΛ⟩
  obtain ⟨m, hm⟩ := exists_nat_gt ‖Λ‖
  have hΛ0 := norm_nonneg Λ
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1 : 1 ≤ m := Nat.cast_pos.mp hm0
  have hc := continuous_endRamp m
  have hg : MemLp (endRamp m) 1 unifP :=
    memLp_one_iff_integrable.mpr ((hc.integrableOn_Icc (a := 0) (b := 1)).mono_set
      Ioo_subset_Icc_self)
  have h1 := hΛ _ hc hg
  rw [endRamp_one hm1] at h1
  have hnorm : ‖hg.toLp (endRamp m)‖ = 1 / (2 * m) := by
    rw [L1.norm_eq_integral_norm, ← integral_abs_endRamp hm1]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with u hu
    rw [hu, Real.norm_eq_abs]
  have hle := Λ.le_opNorm (hg.toLp (endRamp m))
  rw [h1, hnorm, norm_one] at hle
  have hlt : ‖Λ‖ * (1 / (2 * m)) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  linarith

/-- `|∫_v^1 φ| ≤ C (1 - v)` for `|φ| ≤ C` and `v ≤ 1`. -/
theorem abs_integral_Ioo_le {φ : ℝ → ℝ} {C : ℝ} (hφ : ∀ u, |φ u| ≤ C) {v : ℝ} (hv1 : v ≤ 1) :
    |∫ u in Ioo v 1, φ u| ≤ C * (1 - v) := by
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo v 1) (f := φ)
    measure_Ioo_lt_top fun u _ => (Real.norm_eq_abs _).trans_le (hφ u)
  rwa [Real.norm_eq_abs, Real.volume_real_Ioo_of_le hv1] at h

/-- Fubini on `(0, 1)²`: `∫_0^1 φ(u) ∫_0^u h = ∫_0^1 (∫_v^1 φ) h(v)` for bounded measurable `φ`
and `(1 - v) h(v)` integrable. -/
theorem integral_mul_integral_Ioo_eq {φ h : ℝ → ℝ} (hφm : Measurable φ) {C : ℝ}
    (hφ : ∀ u, |φ u| ≤ C) (hhm : AEStronglyMeasurable h unifP)
    (hwh : IntegrableOn (fun v => (1 - v) * |h v|) (Ioo 0 1)) :
    ∫ u in Ioo 0 1, φ u * ∫ v in Ioo 0 u, h v =
      ∫ v in Ioo 0 1, (∫ u in Ioo v 1, φ u) * h v := by
  have hsI : ∀ v ∈ Ioo (0 : ℝ) 1, Ioo 0 1 ∩ Ioi v = Ioo v 1 := by
    intro v hv; ext u; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨hv.1.trans h1, h2⟩, h1⟩
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ → ℝ, F = fun u v => if v < u then φ u * h v else 0 := ⟨_, rfl⟩
  have hFu : ∀ u v, F u v = if v < u then φ u * h v else 0 := fun u v => by rw [hF]
  have hfm : AEStronglyMeasurable (Function.uncurry F) (unifP.prod unifP) := by
    have e : Function.uncurry F =
        {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p => φ p.1 * h p.2) := by
      funext ⟨u, v⟩
      by_cases huv : v < u <;> simp [hFu, huv]
    rw [e]
    exact ((hφm.comp measurable_fst).aestronglyMeasurable.mul hhm.comp_snd).indicator
      (measurableSet_lt measurable_snd measurable_fst)
  have hfi : Integrable (Function.uncurry F) (unifP.prod unifP) := by
    rw [integrable_prod_iff' hfm]
    refine ⟨ae_of_all _ fun v => ?_, ?_⟩
    · have e : (fun u => Function.uncurry F (u, v)) = (Ioi v).indicator (fun u => φ u * h v) := by
        funext u; by_cases huv : v < u <;> simp [hFu, huv]
      rw [e]
      refine Integrable.of_bound ((hφm.mul_const _).indicator measurableSet_Ioi).aestronglyMeasurable
        (C * |h v|) (ae_of_all _ fun u => ?_)
      by_cases huv : v < u
      · rw [indicator_of_mem (show u ∈ Ioi v from huv), Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hφ u) (abs_nonneg _)
      · rw [indicator_of_notMem (show u ∉ Ioi v from huv), norm_zero]
        exact mul_nonneg ((abs_nonneg _).trans (hφ 0)) (abs_nonneg _)
    · refine (hwh.const_mul C).mono' hfm.norm.prod_swap.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      have e : (fun u => ‖Function.uncurry F (u, v)‖) =
          (Ioi v).indicator (fun u => ‖φ u * h v‖) := by
        funext u; by_cases huv : v < u <;> simp [hFu, huv]
      rw [e, setIntegral_indicator measurableSet_Ioi, hsI v hv]
      refine (norm_setIntegral_le_of_norm_le_const (C := C * |h v|) measure_Ioo_lt_top
        fun u _ => ?_).trans (le_of_eq ?_)
      · rw [norm_norm, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hφ u) (abs_nonneg _)
      · rw [Real.volume_real_Ioo_of_le hv.2.le]
        ring
  calc ∫ u in Ioo 0 1, φ u * ∫ v in Ioo 0 u, h v
      = ∫ u in Ioo 0 1, ∫ v in Ioo 0 1, F u v := by
        refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
        have e : (fun v => F u v) = fun v => φ u * (Iio u).indicator h v := by
          funext v; by_cases hvu : v < u <;> simp [hFu, hvu]
        rw [e, integral_const_mul, setIntegral_indicator measurableSet_Iio, Ioo_inter_Iio,
          min_eq_right hu.2.le]
    _ = ∫ v in Ioo 0 1, ∫ u in Ioo 0 1, F u v := integral_integral_swap hfi
    _ = ∫ v in Ioo 0 1, (∫ u in Ioo v 1, φ u) * h v := by
        refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
        have e : (fun u => F u v) = fun u => (Ioi v).indicator φ u * h v := by
          funext u; by_cases huv : v < u <;> simp [hFu, huv]
        rw [e, integral_mul_const, setIntegral_indicator measurableSet_Ioi, hsI v hv]

/-- **Fubini for the integrated quantile process.** Under (W), for bounded measurable `φ`, every
sample `x` and every `n`, `∫_0^1 φ W_n = √n ∫_0^1 H_φ (Q_n - Q)` with `H_φ(v) = ∫_v^1 φ`. -/
theorem integral_mul_iqProc_eq [IsProbabilityMeasure μ] (hW : CondW μ) (x : ℕ → ℝ) (n : ℕ)
    {φ : ℝ → ℝ} (hφm : Measurable φ) {C : ℝ} (hφ : ∀ u, |φ u| ≤ C) :
    ∫ u in Ioo 0 1, φ u * iqProc μ x n u =
      √(n : ℝ) * ∫ v in Ioo 0 1, (∫ u in Ioo v 1, φ u) *
        (quantileFn (empCdf x n) v - quantileFn (cdf μ) v) := by
  have hF := isCDF_cdf μ
  have hQnI : IntegrableOn (quantileFn (empCdf x n)) (Ioc 0 1) :=
    integrableOn_quantile_empCdf x n
  have hQnI' := hQnI.mono_set Ioo_subset_Ioc_self
  have hwQ : IntegrableOn (fun v => (1 - v) * |quantileFn (cdf μ) v|) (Ioo 0 1) := by
    refine ⟨(continuous_const.sub continuous_id).aestronglyMeasurable.mul
      (continuous_abs.comp_aestronglyMeasurable hF.aemeasurable_quantileFn.aestronglyMeasurable),
      ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioo fun v hv =>
      mul_nonneg (by linarith [hv.2]) (abs_nonneg _)), lintegral_one_sub_mul_abs_quantile_cdf]
    refine ENNReal.add_lt_top.mpr ⟨?_, (hW.2.div_const 2).lintegral_lt_top⟩
    calc _ ≤ ∫⁻ x in Iic 0, ENNReal.ofReal (cdf μ x) :=
          lintegral_mono fun x => ENNReal.ofReal_le_ofReal
            (by nlinarith [sq_nonneg (cdf μ x)])
      _ < ∞ := (integrableOn_cdf_Iic hW.1 0).lintegral_lt_top
  have hhm : AEStronglyMeasurable
      (fun v => quantileFn (empCdf x n) v - quantileFn (cdf μ) v) unifP :=
    hQnI'.aestronglyMeasurable.sub hF.aemeasurable_quantileFn.aestronglyMeasurable
  have hwh : IntegrableOn (fun v => (1 - v) *
      |quantileFn (empCdf x n) v - quantileFn (cdf μ) v|) (Ioo 0 1) := by
    refine (hQnI'.norm.add hwQ).mono'
      ((continuous_const.sub continuous_id).aestronglyMeasurable.mul
        (continuous_abs.comp_aestronglyMeasurable hhm)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have h1 : 0 ≤ 1 - v := by linarith [hv.2]
    have h2 : 1 - v ≤ 1 := by linarith [hv.1]
    have key : ∀ a b : ℝ, (1 - v) * |a - b| ≤ |a| + (1 - v) * |b| := by
      intro a b
      have hab : |a - b| ≤ |a| + |b| := by
        rw [sub_eq_add_neg]
        exact (abs_add_le a (-b)).trans_eq (by rw [abs_neg])
      have ha := abs_nonneg a
      nlinarith [mul_le_mul_of_nonneg_left hab h1]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 (abs_nonneg _)), Pi.add_apply,
      Real.norm_eq_abs]
    exact key _ _
  have hL : ∀ u ∈ Ioo (0 : ℝ) 1, φ u * iqProc μ x n u = √(n : ℝ) * (φ u *
      ∫ v in Ioo 0 u, (quantileFn (empCdf x n) v - quantileFn (cdf μ) v)) := by
    intro u hu
    have hI1 : IntegrableOn (quantileFn (empCdf x n)) (Ioc 0 u) :=
      hQnI.mono_set (Ioc_subset_Ioc_right hu.2.le)
    have hI2 := integrableOn_quantile_cdf hW.1 hu.2
    rw [iqProc, empIntQuantile, genLorenz, intQuantileFn, intQuantileFn,
      intervalIntegral.integral_of_le hu.1.le, intervalIntegral.integral_of_le hu.1.le,
      ← integral_sub hI1 hI2, integral_Ioc_eq_integral_Ioo]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hL, integral_const_mul,
    integral_mul_integral_Ioo_eq hφm hφ hhm hwh]

/-- **The endpoint value.** Under a finite mean, for `n ≥ 1` and every sample `x`,
`W_n(1) = n^{-1/2} ∑_{i<n} (x_i - ∫ y dμ)`. -/
theorem iqProc_one_eq [IsProbabilityMeasure μ] (hμ : Integrable id μ) (x : ℕ → ℝ) {n : ℕ}
    (hn : 0 < n) :
    iqProc μ x n 1 = (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (x i - ∫ y, y ∂μ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0 : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn0
  have hs : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn0.le
  have e1 : √(n : ℝ) * (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ := by
    calc √(n : ℝ) * (n : ℝ)⁻¹ = √(n : ℝ) * (√(n : ℝ) * √(n : ℝ))⁻¹ := by rw [hs]
      _ = (√(n : ℝ))⁻¹ := by rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hs0.ne', one_mul]
  have e2 : √(n : ℝ) = (√(n : ℝ))⁻¹ * n := by
    calc √(n : ℝ) = (√(n : ℝ))⁻¹ * (√(n : ℝ) * √(n : ℝ)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hs0.ne', one_mul]
      _ = (√(n : ℝ))⁻¹ * n := by rw [hs]
  rw [iqProc, empIntQuantile, intQuantileFn_empCdf_one hn, genLorenz_one hμ,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linear_combination (∑ i ∈ Finset.range n, x i) * e1 - (∫ y, y ∂μ) * e2

/-! ### Tails -/

/-- **Finite mean.** Under `E|X₁| < ∞`, `W_n` converges in distribution in `L¹(0, 1)`, and in
`A(0, 1)`, if and only if `E[X₋²] < ∞`. -/
theorem tails_finite_mean
    (hX : IIDSample μ P X) (hX₀ : Integrable (X 0) P) :
    ((∃ ν : Measure (Lp ℝ 1 unifP), ∃ _ : IsProbabilityMeasure ν,
        TendstoInDistribution (fun n ω => iqProcL1 μ (fun i => X i ω) n) atTop id
          (fun _ => P) ν) ↔ LeftSecondMoment μ) ∧
      ((∃ ν : Measure C(unitInterval, ℝ), ∃ _ : IsProbabilityMeasure ν,
        TendstoInDistribution (fun n ω => primL1 (iqProcL1 μ (fun i => X i ω) n)) atTop id
          (fun _ => P) ν) ↔ LeftSecondMoment μ) := by
  have hT := finite_mean_exact hX hX₀
  exact ⟨hT.out 3 1, hT.out 5 1⟩

/-- **Nonnegative variables.** For nonnegative variables with a finite mean, `W_n` converges in
distribution in `L¹(0, 1)` and in `A(0, 1)`. -/
theorem tails_nonneg
    (hX : IIDSample μ P X) (hX₀ : Integrable (X 0) P) (hpos : ∀ᵐ ω ∂P, 0 ≤ X 0 ω) :
    (∃ ν : Measure (Lp ℝ 1 unifP), ∃ _ : IsProbabilityMeasure ν,
        TendstoInDistribution (fun n ω => iqProcL1 μ (fun i => X i ω) n) atTop id
          (fun _ => P) ν) ∧
      ∃ ν : Measure C(unitInterval, ℝ), ∃ _ : IsProbabilityMeasure ν,
        TendstoInDistribution (fun n ω => primL1 (iqProcL1 μ (fun i => X i ω) n)) atTop id
          (fun _ => P) ν := by
  have hposμ : ∀ᵐ y ∂μ, 0 ≤ y := by
    rw [← hX.map_eq]
    exact (ae_map_iff (hX.measurable 0).aemeasurable measurableSet_Ici).mpr hpos
  have h2 := leftSecondMoment_of_ae_nonneg hposμ
  have hT := finite_mean_exact hX hX₀
  exact ⟨(hT.out 1 3).mp h2, (hT.out 1 5).mp h2⟩

/-- **Necessity of `E[X₋²] < ∞`.** Under (W), `E[X₋²] < ∞` is necessary for tightness of `W_n`
in `L¹(0, 1)` and in `A(0, 1)`. -/
theorem leftSecondMoment_of_isTightMeasureSet (hX : IIDSample μ P X) (hW : CondW μ) :
    (IsTightMeasureSet (range fun n => P.map (fun ω => iqProcL1 μ (fun i => X i ω) n)) →
        LeftSecondMoment μ) ∧
      (IsTightMeasureSet
          (range fun n => P.map (fun ω => primL1 (iqProcL1 μ (fun i => X i ω) n))) →
        LeftSecondMoment μ) := by
  have hA : IsTightMeasureSet
      (range fun n => P.map (fun ω => primL1 (iqProcL1 μ (fun i => X i ω) n))) →
      LeftSecondMoment μ := fun h => by
    have hU := IsTightMeasureSet.range_map_comp
      (fun n => measurable_primL1_iqProcL1 μ hX.measurable n) h
      (continuous_eval_const (1 : unitInterval))
    have hK : MemLp (fun ω => intSurvivalFn (cdf μ) (X 0 ω)) 2 P := by
      by_contra hK
      exact not_isTightMeasureSet_of_not_memLp hX hW hK hU
    obtain ⟨hXm, -, -, rfl⟩ := hX
    exact ((memLp_intSurvivalFn_iff (hXm 0)).mp hK).1
  exact ⟨fun h => hA (IsTightMeasureSet.range_map_comp
    (fun n => measurable_iqProcL1 μ hX.measurable n) h primL1.continuous), hA⟩

/-- **The law `μ_1`.** For an i.i.d. sample with law `μ_1` (survival function
`(1 + x)^{-2/3} / log(e + x)` on `[0, ∞)`), `E[X₊^r] = ∞` for every `r ≥ 2/3` (so the mean is
infinite), yet (W) holds and `W_n` converges in distribution in `L¹(0, 1)` to a centered
Gaussian limit. -/
theorem tails_lawB_one (hX : IIDSample (lawB 1) P X) :
    (∀ r : ℝ, 2 / 3 ≤ r → ¬ Integrable (fun ω => max (X 0 ω) 0 ^ r) P) ∧
      ¬ Integrable (X 0) P ∧
      CondW (lawB 1) ∧ ∃ ν : Measure (Lp ℝ 1 unifP), ∃ _ : IsGaussian ν,
        (∀ L : StrongDual ℝ (Lp ℝ 1 unifP), ∫ f, L f ∂ν = 0) ∧
        TendstoInDistribution (fun n ω => iqProcL1 (lawB 1) (fun i => X i ω) n) atTop id
          (fun _ => P) ν := by
  have hm := hX.measurable 0
  have hmap := hX.map_eq
  refine ⟨fun r hr hi => ?_, fun hi => ?_, ?_⟩
  · apply TailsStrict.not_condC1_lawB (β := 1) zero_le_one le_rfl
    rw [← hmap, condC1_map_iff hm]
    refine (hi.add (integrable_const 1)).mono'
      ((hm.max measurable_const).pow_const _).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    have hy : 0 ≤ max (X 0 ω) 0 := le_max_right _ _
    rw [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hy _)]
    have hr0 := Real.rpow_nonneg hy r
    rcases le_total 1 (max (X 0 ω) 0) with h | h
    · have := Real.rpow_le_rpow_of_exponent_le h hr
      linarith
    · have := Real.rpow_le_one hy h (by norm_num : (0 : ℝ) ≤ 2 / 3)
      linarith
  · refine TailsStrict.not_integrable_lawB (β := 1) zero_le_one le_rfl ?_
    rw [← hmap]
    exact (integrable_map_measure aestronglyMeasurable_id hm.aemeasurable).mpr hi
  · exact primitive_l1 hX (leftSecondMoment_of_ae_nonneg (TailsStrict.ae_nonneg_lawB 1 zero_le_one))
      TailsStrict.condC2_lawB_one

end QuantileProcess.IntegratedQuantile
