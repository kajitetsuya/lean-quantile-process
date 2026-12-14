/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.ParetoStable

/-!
# The stable limit for the Pareto law: the characteristic-function computation

* `eq_paretoMeasure_of_paretoTail`: a probability law with `μ(x, ∞) = x^{-α}` for `x ≥ 1` is
  `paretoMeasure 1 α`;
* `integral_paretoMeasure_exp_sub_scale`: for `r > 0`,
  `E(e^{irtX} - 1 - irtX) = α r^α ∫_r^∞ (e^{ity} - 1 - ity) y^{-α-1} dy` under
  `paretoMeasure 1 α`;
* `charFun_map_sub_integral`: the characteristic function of a centred variable;
* `tendsto_setIntegral_Ioi_of_tendsto_zero`: `∫_{r_n}^∞ K → ∫_0^∞ K` for `r_n ↓ 0`;
* `exists_tendstoInDistribution_of_tendsto_charFun`: the existence direction of Lévy's continuity
  theorem on `ℝ`.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### The Pareto law -/

theorem paretoMeasure_one_Ioi {α a : ℝ} (hα : 0 < α) (ha : 1 ≤ a) :
    paretoMeasure 1 α (Ioi a) = ENNReal.ofReal (a ^ (-α)) := by
  have ha0 : 0 < a := by linarith
  rw [paretoMeasure, withDensity_apply _ measurableSet_Ioi]
  have e : ∫⁻ x in Ioi a, paretoPDF 1 α x =
      ∫⁻ x in Ioi a, ENNReal.ofReal (α * x ^ (-(α + 1))) := by
    refine setLIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    rw [paretoPDF_of_le (by linarith [mem_Ioi.mp hx] : (1 : ℝ) ≤ x), Real.one_rpow, mul_one]
  have hint : IntegrableOn (fun x : ℝ => α * x ^ (-(α + 1))) (Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) ha0).const_mul α
  rw [e, ← ofReal_integral_eq_lintegral_ofReal hint]
  · congr 1
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) ha0,
      show -(α + 1) + 1 = -α by ring]
    field_simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := ha0.trans hx
    exact mul_nonneg hα.le (Real.rpow_nonneg hx0.le _)

/-- A probability law with `μ(x, ∞) = x^{-α}` for `x ≥ 1` is `paretoMeasure 1 α`. -/
theorem eq_paretoMeasure_of_paretoTail {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}
    (hα : 0 < α) (hPar : ∀ x : ℝ, 1 ≤ x → μ (Ioi x) = ENNReal.ofReal (x ^ (-α))) :
    μ = paretoMeasure 1 α := by
  have := isProbabilityMeasure_paretoMeasure one_pos hα
  have hIoi : ∀ a, 1 ≤ a → μ (Ioi a) = paretoMeasure 1 α (Ioi a) := by
    intro a ha
    rw [paretoMeasure_one_Ioi hα ha]
    exact hPar a ha
  refine Measure.ext_of_Iic _ _ fun a => ?_
  rcases le_or_gt 1 a with ha | ha
  · rw [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi,
      prob_compl_eq_one_sub measurableSet_Ioi, hIoi a ha]
  · have h1 : μ (Iic a) = 0 := by
      refine measure_mono_null (Iic_subset_Iic.mpr ha.le) ?_
      rw [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi, hIoi 1 le_rfl,
        paretoMeasure_one_Ioi hα le_rfl, Real.one_rpow, ENNReal.ofReal_one, tsub_self]
    have h2 : paretoMeasure 1 α (Iic a) = 0 := by
      refine measure_mono_null (Iic_subset_Iio.mpr ha) ?_
      rw [paretoMeasure, withDensity_apply _ measurableSet_Iio]
      exact lintegral_paretoPDF_of_le le_rfl
    rw [h1, h2]

theorem integral_paretoMeasure_one {α : ℝ} (hα : 0 < α) (g : ℝ → ℂ) :
    ∫ x, g x ∂(paretoMeasure 1 α) = ∫ x in Ioi (1 : ℝ), ((α * x ^ (-(α + 1)) : ℝ) : ℂ) * g x := by
  unfold paretoMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (f := paretoPDF 1 α)
    (measurable_paretoPDFReal 1 α).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  calc ∫ x, (paretoPDF 1 α x).toReal • g x
      = ∫ x in Ici (1 : ℝ), (paretoPDF 1 α x).toReal • g x :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
          simp [paretoPDF_of_lt (not_le.mp hx)])).symm
    _ = ∫ x in Ici (1 : ℝ), ((α * x ^ (-(α + 1)) : ℝ) : ℂ) * g x := by
        refine setIntegral_congr_fun measurableSet_Ici (fun x hx => ?_)
        have hx1 : (1 : ℝ) ≤ x := hx
        rw [paretoPDF_of_le hx1, ENNReal.toReal_ofReal, Real.one_rpow, mul_one, Complex.real_smul]
        exact mul_nonneg (mul_nonneg hα.le (Real.rpow_nonneg zero_le_one _))
          (Real.rpow_nonneg (by linarith) _)
    _ = _ := integral_Ici_eq_integral_Ioi

/-- The scaling identity: for `r > 0`,
`E(e^{irtX} - 1 - irtX) = α r^α ∫_r^∞ (e^{ity} - 1 - ity) y^{-α-1} dy` under
`paretoMeasure 1 α`. -/
theorem integral_paretoMeasure_exp_sub_scale {α : ℝ} (hα : 0 < α) {r : ℝ} (hr : 0 < r)
    (t : ℝ) :
    ∫ x, (Complex.exp (↑(r * t) * ↑x * Complex.I) - 1 - ↑(r * t) * ↑x * Complex.I)
        ∂(paretoMeasure 1 α) =
      ((α * r ^ α : ℝ) : ℂ) * ∫ y in Ioi r, paretoStableKernel α t y := by
  rw [integral_paretoMeasure_one hα]
  set h : ℝ → ℂ := fun x => ((α * x ^ (-(α + 1)) : ℝ) : ℂ) *
    (Complex.exp (↑(r * t) * ↑x * Complex.I) - 1 - ↑(r * t) * ↑x * Complex.I) with hh
  have hsub := integral_comp_mul_left_Ioi h r (inv_pos.mpr hr)
  rw [inv_mul_cancel₀ hr.ne', inv_inv] at hsub
  have hpt : ∀ y ∈ Ioi r, h (r⁻¹ * y) =
      ((α * r ^ (α + 1) : ℝ) : ℂ) * paretoStableKernel α t y := by
    intro y hy
    have hy0 : 0 < y := hr.trans hy
    simp only [hh, paretoStableKernel]
    rw [Real.mul_rpow (inv_nonneg.mpr hr.le) hy0.le, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le,
      neg_neg, show -(α + 1) = -α - 1 by ring]
    have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have e : (↑(r * t) : ℂ) * ↑(r⁻¹ * y) = ↑t * ↑y := by
      push_cast
      field_simp
    rw [e]
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul] at hsub
  have hfin : ∫ x in Ioi (1 : ℝ), h x =
      (r⁻¹ : ℝ) • (((α * r ^ (α + 1) : ℝ) : ℂ) * ∫ y in Ioi r, paretoStableKernel α t y) := by
    rw [hsub, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  rw [hfin, Complex.real_smul, ← mul_assoc]
  congr 1
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [Real.rpow_add hr, Real.rpow_one]
  push_cast
  field_simp

/-! ### The characteristic function of a centred variable -/

theorem charFun_map_sub_integral (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hi : Integrable id ρ) (s : ℝ) :
    charFun (ρ.map (fun x => x - ∫ y, y ∂ρ)) s =
      Complex.exp (-(↑s * ↑(∫ y, y ∂ρ) * Complex.I)) *
        (1 + ↑s * ↑(∫ y, y ∂ρ) * Complex.I +
          ∫ x, (Complex.exp (↑s * ↑x * Complex.I) - 1 - ↑s * ↑x * Complex.I) ∂ρ) := by
  set m := ∫ y, y ∂ρ
  rw [charFun_apply_real, integral_map (measurable_sub_const m).aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))]
  have e : ∀ x : ℝ, Complex.exp (↑s * ↑(x - m) * Complex.I) =
      Complex.exp (-(↑s * ↑m * Complex.I)) * Complex.exp (↑s * ↑x * Complex.I) := by
    intro x
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [e]
  rw [integral_const_mul]
  congr 1
  have hexp : Integrable (fun x : ℝ => Complex.exp (↑s * ↑x * Complex.I)) ρ := by
    refine (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun x => ?_)
    rw [show (↑s * ↑x : ℂ) = ((s * x : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hlin : Integrable (fun x : ℝ => (↑s * ↑x * Complex.I : ℂ)) ρ :=
    ((hi.ofReal (𝕜 := ℂ)).const_mul (s : ℂ)).mul_const Complex.I
  have hexp1 : Integrable (fun x : ℝ => Complex.exp (↑s * ↑x * Complex.I) - 1) ρ :=
    hexp.sub (integrable_const 1)
  rw [integral_sub hexp1 hlin, integral_sub hexp (integrable_const 1),
    integral_const, integral_mul_const, integral_const_mul]
  have hm : ∫ x, ((x : ℝ) : ℂ) ∂ρ = (m : ℂ) := integral_ofReal
  rw [hm]
  simp

/-! ### Convergence of truncated kernel integrals -/

theorem tendsto_setIntegral_Ioi_of_tendsto_zero {K : ℝ → ℂ} (hK : IntegrableOn K (Ioi 0))
    {r : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n) (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => ∫ y in Ioi (r n), K y) atTop (𝓝 (∫ y in Ioi 0, K y)) := by
  have e : ∀ n, ∫ y in Ioi (r n), K y = ∫ y in Ioi 0, (Ioi (r n)).indicator K y := by
    intro n
    rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right (hr0 n)]
  simp_rw [e]
  refine tendsto_integral_of_dominated_convergence (fun y => ‖K y‖)
    (fun n => hK.aestronglyMeasurable.indicator measurableSet_Ioi) hK.norm
    (fun n => ae_of_all _ fun y => norm_indicator_le_norm_self _ _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy0 : 0 < y := hy
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(hr.eventually (gt_mem_nhds hy0))] with n hn
  rw [indicator_of_mem (mem_Ioi.mpr hn)]

/-! ### Existence in Lévy's continuity theorem -/

/-- **Lévy's continuity theorem, existence direction** (on `ℝ`): if the characteristic functions
of `Y n` converge pointwise to a function continuous at `0`, then the limit is the characteristic
function of a probability law `ν`, and `Y n ⇝ ν`. Proved from mathlib's tightness criterion,
Prokhorov's theorem and Lévy's convergence theorem. -/
theorem exists_tendstoInDistribution_of_tendsto_charFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hY : ∀ n, AEMeasurable (Y n) P)
    {f : ℝ → ℂ} (hf : ContinuousAt f 0)
    (h : ∀ t, Tendsto (fun n => charFun (P.map (Y n)) t) atTop (𝓝 (f t))) :
    ∃ ν : ProbabilityMeasure ℝ, (∀ t, charFun (ν : Measure ℝ) t = f t) ∧
      TendstoInDistribution Y atTop id (fun _ => P) (ν : Measure ℝ) := by
  let μs : ℕ → ProbabilityMeasure ℝ := fun n => ⟨P.map (Y n), inferInstance⟩
  have h' : ∀ t, Tendsto (fun n => charFun (μs n : Measure ℝ) t) atTop (𝓝 (f t)) := h
  have htight : IsTightMeasureSet (range fun n => (μs n : Measure ℝ)) :=
    isTightMeasureSet_of_tendsto_charFun hf h'
  have hset : {((μ : ProbabilityMeasure ℝ) : Measure ℝ) | μ ∈ range μs} =
      range fun n => (μs n : Measure ℝ) := by
    ext m
    simp
  have hcomp : IsCompact (closure (range μs)) :=
    isCompact_closure_of_isTightMeasureSet (by rw [hset]; exact htight)
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hle : ↑(U.map μs) ≤ 𝓟 (closure (range μs)) := by
    rw [Ultrafilter.coe_map]
    refine le_trans ?_ (principal_mono.mpr subset_closure)
    rw [le_principal_iff]
    exact mem_map.mpr (univ_mem' fun n => mem_range_self n)
  obtain ⟨ν, -, hν⟩ := hcomp.ultrafilter_le_nhds (U.map μs) hle
  have hT : Tendsto μs (U : Filter ℕ) (𝓝 ν) := by
    rw [Ultrafilter.coe_map] at hν
    exact hν
  have hcfν : ∀ t, charFun (ν : Measure ℝ) t = f t := by
    intro t
    have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hT
      (BoundedContinuousFunction.innerProbChar t)
    simp only [← charFun_eq_integral_innerProbChar] at h1
    exact tendsto_nhds_unique h1 ((h' t).mono_left hU)
  refine ⟨ν, hcfν, ?_⟩
  refine TendstoInDistribution.of_tendsto_charFun hY aemeasurable_id fun t => ?_
  rw [Measure.map_id, hcfν]
  exact h t

end QuantileProcess.IntegratedQuantile
