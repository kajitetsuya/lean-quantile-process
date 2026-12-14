/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Probability.CDF
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import EmpiricalProcess.Bootstrap.BL
import EmpiricalProcess.Bootstrap.Mixture

/-!
# Finite mixtures and the bounded Lipschitz distance

The uniform finite mixture and the bounded Lipschitz distance are those of the separate
empirical-process package `EmpiricalProcess`, exported into this namespace:

* `unifLaw f = (#W)⁻¹ ∑_w δ_{f w}` (`EmpiricalProcess.unifLaw`): the uniform finite mixture, the
  conditional law of a statistic `f(w)` given the data when `w` is drawn uniformly from a finite
  set (van der Vaart and Wellner 2023, §3.7.1, pp. 492–493).
* `BL1 B` and `dBL μ ν = sup_{f ∈ BL₁(B)} |∫ f dμ - ∫ f dν|` (`EmpiricalProcess.BL1`,
  `EmpiricalProcess.dBL`; van der Vaart and Wellner 2023, §1.12, p. 72), with `dBL_nonneg`,
  `dBL_comm`, `dBL_triangle` and `abs_integral_sub_le_dBL` from `EmpiricalProcess`.

Proved here:

* `integral_unifLaw`: the integral of a continuous function against `unifLaw f`, without
  measurable singletons.
* `dBL_unifLaw_le`: the coupling bound `d_BL(𝓛*(S), 𝓛*(T)) ≤ E*[2 ∧ ‖S - T‖]`.
* `measurable_dBL_unifLaw`, `measurable_integral_unifLaw`, `measurable_condQuantile`:
  conditional laws of finite mixtures are measurable in the data.
-/

namespace QuantileProcess.Core

export EmpiricalProcess (unifLaw BL1 dBL dBL_nonneg dBL_comm dBL_triangle
  abs_integral_sub_le_dBL)

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

section Basic

variable {W B : Type*} [Fintype W] [Nonempty W]

instance [MeasurableSpace B] (f : W → B) : IsProbabilityMeasure (unifLaw f) :=
  EmpiricalProcess.isProbabilityMeasure_unifLaw f

omit [Nonempty W] in
/-- The integral of a continuous function against `unifLaw f`:
`∫ g d(unifLaw f) = (#W)⁻¹ ∑_w g(f w)`. -/
theorem integral_unifLaw [MeasurableSpace B] [TopologicalSpace B] [OpensMeasurableSpace B]
    (f : W → B) {g : B → ℝ} (hg : Continuous g) :
    ∫ x, g x ∂(unifLaw f) = (Fintype.card W : ℝ)⁻¹ * ∑ w, g (f w) := by
  have hsm : StronglyMeasurable g := hg.measurable.stronglyMeasurable
  rw [unifLaw, integral_smul_measure,
    integral_finsetSum_measure (fun w _ => integrable_dirac' hsm enorm_lt_top)]
  simp only [integral_dirac' _ _ hsm, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]

variable [PseudoMetricSpace B] [MeasurableSpace B] [OpensMeasurableSpace B]

omit [OpensMeasurableSpace B] in
/-- `|∫ f dμ| ≤ 1` for `f ∈ BL₁` and a probability measure `μ`
(`EmpiricalProcess.abs_integral_BL1_le_one`). -/
theorem abs_integral_le_one_of_mem_BL1 {μ : Measure B} [IsProbabilityMeasure μ] {f : B → ℝ}
    (hf : f ∈ BL1 B) : |∫ x, f x ∂μ| ≤ 1 :=
  EmpiricalProcess.abs_integral_BL1_le_one hf

omit [Nonempty W] in
/-- The coupling bound `d_BL(𝓛*(f), 𝓛*(g)) ≤ E*[2 ∧ d(f, g)]`. -/
theorem dBL_unifLaw_le (f g : W → B) :
    dBL (unifLaw f) (unifLaw g) ≤ (Fintype.card W : ℝ)⁻¹ * ∑ w, min 2 (dist (f w) (g w)) := by
  have hc : 0 ≤ (Fintype.card W : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  refine Real.iSup_le (fun φ => ?_)
    (mul_nonneg hc (Finset.sum_nonneg fun w _ => le_min (by norm_num) dist_nonneg))
  have hφ := φ.2
  have hcont : Continuous (φ : B → ℝ) := hφ.2.continuous
  rw [integral_unifLaw _ hcont, integral_unifLaw _ hcont, ← mul_sub, ← Finset.sum_sub_distrib,
    abs_mul, abs_of_nonneg hc]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun w _ => le_min ?_ ?_)) hc
  · exact (abs_sub _ _).trans (by linarith [hφ.1 (f w), hφ.1 (g w)])
  · have := hφ.2.dist_le_mul (f w) (g w)
    rw [Real.dist_eq] at this
    simpa using this

end Basic

/-! ### Measurability of conditional laws -/

section Kernel

variable {Ω : Type*} [MeasurableSpace Ω] {W B : Type*} [Fintype W] [Nonempty W]

/-- `ω ↦ d_BL(𝓛*(T(ω, ·)), ν)` is a random variable. -/
theorem measurable_dBL_unifLaw [PseudoMetricSpace B] [SecondCountableTopology B]
    [MeasurableSpace B] [BorelSpace B] {T : W → Ω → B} (hT : ∀ w, Measurable (T w))
    (ν : Measure B) [IsProbabilityMeasure ν] :
    Measurable fun ω => dBL (unifLaw fun w => T w ω) ν := by
  have hL : LipschitzWith 1 fun y : W → B => dBL (unifLaw y) ν := by
    refine LipschitzWith.of_le_add fun y y' => ?_
    have hd : dBL (unifLaw y) (unifLaw y') ≤ dist y y' := by
      refine (dBL_unifLaw_le y y').trans ?_
      have hcard : (0 : ℝ) < Fintype.card W := Nat.cast_pos.mpr Fintype.card_pos
      calc (Fintype.card W : ℝ)⁻¹ * ∑ w, min 2 (dist (y w) (y' w))
          ≤ (Fintype.card W : ℝ)⁻¹ * ∑ _w : W, dist y y' :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ =>
              (min_le_right _ _).trans (dist_le_pi_dist y y' w)) (inv_nonneg.mpr hcard.le)
        _ = dist y y' := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hcard.ne', one_mul]
    exact (dBL_triangle _ (unifLaw y') _).trans (by linarith)
  exact hL.continuous.measurable.comp (measurable_pi_iff.mpr hT)

omit [Nonempty W] in
/-- `ω ↦ E* f(T(ω, ·))` is a random variable for bounded Borel `f`. -/
theorem measurable_integral_unifLaw [MeasurableSpace B] [MeasurableSingletonClass B]
    {T : W → Ω → B} (hT : ∀ w, Measurable (T w)) {f : B → ℝ} (hf : Measurable f) :
    Measurable fun ω => ∫ x, f x ∂(unifLaw fun w => T w ω) := by
  have h : (fun ω => ∫ x, f x ∂(unifLaw fun w => T w ω)) =
      fun ω => (Fintype.card W : ℝ)⁻¹ * ∑ w, f (T w ω) :=
    funext fun ω => by rw [EmpiricalProcess.integral_unifLaw, smul_eq_mul]
  rw [h]
  exact (Finset.measurable_sum _ fun w _ => hf.comp (hT w)).const_mul _

/-- the conditional `γ`-quantile of a real bootstrap statistic is a random
variable. -/
theorem measurable_condQuantile {T : W → Ω → ℝ} (hT : ∀ w, Measurable (T w)) {γ : ℝ}
    (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    Measurable fun ω => sInf {y : ℝ | γ ≤ (unifLaw fun w => T w ω).real (Iic y)} := by
  -- the Galois connection `c*(ω) ≤ y ↔ γ ≤ F*(y)` for the right-continuous cdf `F*` of `𝓛*`
  have hG : ∀ ω y, sInf {y : ℝ | γ ≤ (unifLaw fun w => T w ω).real (Iic y)} ≤ y ↔
      γ ≤ (unifLaw fun w => T w ω).real (Iic y) := by
    intro ω y
    set μ := unifLaw fun w => T w ω
    simp only [← cdf_eq_real]
    have hne : {x | γ ≤ cdf μ x}.Nonempty :=
      ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hγ.2)).exists.imp fun _ h => h.le
    have hbdd : BddBelow {x | γ ≤ cdf μ x} := by
      obtain ⟨M, hM⟩ := eventually_atBot.mp ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds hγ.1))
      refine ⟨M, fun x hx => ?_⟩
      by_contra h
      exact absurd hx (not_le.mpr (hM x (not_le.mp h).le))
    constructor
    · intro hx
      refine le_trans ?_ (monotone_cdf μ hx)
      have hc : ContinuousWithinAt (cdf μ) (Ioi (sInf {x | γ ≤ cdf μ x}))
          (sInf {x | γ ≤ cdf μ x}) :=
        ((cdf μ).right_continuous _).mono Ioi_subset_Ici_self
      refine ge_of_tendsto hc (eventually_nhdsWithin_of_forall fun z hz => ?_)
      obtain ⟨s, hs, hsz⟩ := exists_lt_of_csInf_lt hne hz
      exact hs.trans (monotone_cdf μ hsz.le)
    · exact fun hx => csInf_le hbdd hx
  refine measurable_of_Iic fun y => ?_
  have hset : (fun ω => sInf {y : ℝ | γ ≤ (unifLaw fun w => T w ω).real (Iic y)}) ⁻¹' Iic y =
      {ω | γ ≤ (unifLaw fun w => T w ω).real (Iic y)} := by
    ext ω
    exact hG ω y
  rw [hset]
  have hm : Measurable fun ω => (unifLaw fun w => T w ω).real (Iic y) := by
    simp_rw [← integral_indicator_one (measurableSet_Iic (a := y))]
    exact measurable_integral_unifLaw hT (measurable_one.indicator measurableSet_Iic)
  exact measurableSet_le measurable_const hm

end Kernel

end QuantileProcess.Core
