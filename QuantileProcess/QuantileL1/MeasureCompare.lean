/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.QuantileL1.Density
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# Comparing measures on intervals, and absolute continuity of `Q`

* `Measure.le_of_forall_Ioo_le`: if two finite measures on `ℝ` satisfy `ρ(a, b) ≤ ν(a, b)` for
  all open intervals, then `ρ ≤ ν`. The proof builds the Stieltjes measure `σ` of
  `x ↦ ν(-∞, x] - ρ(-∞, x]`, which is monotone and right-continuous, and checks
  `ν = ρ + σ` on half-open intervals.
* `locallyAbsCont_of_absolutelyContinuous`: if the Lebesgue–Stieltjes measure `dQ` of a quantile
  function is absolutely continuous with respect to Lebesgue measure, then `Q` is absolutely
  continuous on every compact subinterval of `(0, 1)` (Radon–Nikodym on `[a, c)`).
-/

namespace QuantileProcess.QuantileL1

open Set Filter Topology MeasureTheory QuantileProcess.Core
open scoped ENNReal

/-- `x ↦ ν(-∞, x]` is right-continuous for a finite measure `ν` on `ℝ`. -/
theorem continuousWithinAt_toReal_measure_Iic (ν : Measure ℝ) [IsFiniteMeasure ν] (x : ℝ) :
    ContinuousWithinAt (fun y => (ν (Iic y)).toReal) (Ici x) x := by
  have hmono : Monotone fun y => (ν (Iic y)).toReal := fun y z h =>
    ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (Iic_subset_Iic.mpr h))
  have hlim : Tendsto (fun n : ℕ => ν (Iic (x + 1 / ((n : ℝ) + 1)))) atTop (𝓝 (ν (Iic x))) := by
    have e : (⋂ n : ℕ, Iic (x + 1 / ((n : ℝ) + 1))) = Iic x := by
      ext y
      simp only [mem_iInter, mem_Iic]
      refine ⟨fun h => le_of_forall_pos_lt_add fun ε hε => ?_, fun h n => ?_⟩
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        exact (h n).trans_lt (by linarith)
      · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [← e]
    refine tendsto_measure_iInter_atTop (fun n => measurableSet_Iic.nullMeasurableSet)
      (fun m n hmn => Iic_subset_Iic.mpr ?_) ⟨0, measure_ne_top ν _⟩
    gcongr
  have hlim' := (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp hlim
  refine Metric.continuousWithinAt_iff.mpr fun ε hε => ?_
  obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp hlim' ε hε)
  refine ⟨1 / ((n : ℝ) + 1), by positivity, fun y hy hyx => ?_⟩
  have hxy : x ≤ y := hy
  have hy' : y ≤ x + 1 / ((n : ℝ) + 1) := by
    rw [Real.dist_eq, abs_of_nonneg (by linarith)] at hyx; linarith
  have h1 := hn n le_rfl
  simp only [Function.comp_apply, Real.dist_eq] at h1 ⊢
  have h2 := hmono hxy
  have h3 := hmono hy'
  rw [abs_lt] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

/-- Two finite measures on `ℝ` with `ρ(a, b) ≤ ν(a, b)` on all open intervals satisfy `ρ ≤ ν`. -/
theorem _root_.MeasureTheory.Measure.le_of_forall_Ioo_le {ρ ν : Measure ℝ} [IsFiniteMeasure ρ]
    [IsFiniteMeasure ν] (h : ∀ a b : ℝ, a < b → ρ (Ioo a b) ≤ ν (Ioo a b)) : ρ ≤ ν := by
  -- half-open intervals
  have hIoc : ∀ a b : ℝ, ρ (Ioc a b) ≤ ν (Ioc a b) := by
    intro a b
    rcases le_or_gt b a with hab | hab
    · simp [Ioc_eq_empty_of_le hab]
    have e : (⋂ n : ℕ, Ioo a (b + 1 / ((n : ℝ) + 1))) = Ioc a b := by
      ext y
      simp only [mem_iInter, mem_Ioo, mem_Ioc]
      refine ⟨fun h => ⟨(h 0).1, le_of_forall_pos_lt_add fun ε hε => ?_⟩, fun h n => ⟨h.1, ?_⟩⟩
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        exact (h n).2.trans (by linarith)
      · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith [h.2]
    have hanti : Antitone fun n : ℕ => Ioo a (b + 1 / ((n : ℝ) + 1)) := fun m n hmn =>
      Ioo_subset_Ioo_right (by gcongr)
    have t1 := tendsto_measure_iInter_atTop (μ := ρ) (fun n => measurableSet_Ioo.nullMeasurableSet)
      hanti ⟨0, measure_ne_top ρ _⟩
    have t2 := tendsto_measure_iInter_atTop (μ := ν) (fun n => measurableSet_Ioo.nullMeasurableSet)
      hanti ⟨0, measure_ne_top ν _⟩
    rw [e] at t1 t2
    exact le_of_tendsto_of_tendsto' t1 t2 fun n =>
      h a _ (lt_add_of_lt_of_pos hab (by positivity))
  -- the Stieltjes function of the difference
  set f : ℝ → ℝ := fun x => (ν (Iic x)).toReal - (ρ (Iic x)).toReal with hfdef
  have hsplit : ∀ (κ : Measure ℝ) [IsFiniteMeasure κ] (a b : ℝ), a ≤ b →
      (κ (Iic b)).toReal = (κ (Iic a)).toReal + (κ (Ioc a b)).toReal := by
    intro κ _ a b hab
    rw [← Iic_union_Ioc_eq_Iic hab, measure_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
      ENNReal.toReal_add (measure_ne_top κ _) (measure_ne_top κ _)]
  have hdiff : ∀ a b : ℝ, a ≤ b →
      f b - f a = (ν (Ioc a b)).toReal - (ρ (Ioc a b)).toReal := by
    intro a b hab
    simp only [hfdef, hsplit ν a b hab, hsplit ρ a b hab]
    ring
  have hmono : Monotone f := fun a b hab => by
    have := hdiff a b hab
    have : (ρ (Ioc a b)).toReal ≤ (ν (Ioc a b)).toReal :=
      ENNReal.toReal_mono (measure_ne_top ν _) (hIoc a b)
    linarith
  have hrc : ∀ x, ContinuousWithinAt f (Ici x) x := fun x =>
    (continuousWithinAt_toReal_measure_Iic ν x).sub (continuousWithinAt_toReal_measure_Iic ρ x)
  let S : StieltjesFunction ℝ := ⟨f, hmono, hrc⟩
  have hS : ∀ a b : ℝ, S.measure (Ioc a b) =
      ENNReal.ofReal ((ν (Ioc a b)).toReal - (ρ (Ioc a b)).toReal) := by
    intro a b
    rw [StieltjesFunction.measure_Ioc]
    show ENNReal.ofReal (f b - f a) = _
    rcases le_total a b with hab | hab
    · exact congrArg ENNReal.ofReal (hdiff a b hab)
    · rw [Ioc_eq_empty_of_le hab, measure_empty, measure_empty, ENNReal.toReal_zero, sub_self,
        ENNReal.ofReal_zero]
      exact ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (hmono hab))
  have heq : ν = ρ + S.measure := by
    refine Measure.ext_of_Ioc' ν _ (fun a b _ => measure_ne_top ν _) fun a b _ => ?_
    rw [Measure.add_apply, hS, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top ν _), ENNReal.ofReal_toReal (measure_ne_top ρ _),
      add_tsub_cancel_of_le (hIoc a b)]
  rw [heq]
  exact Measure.le_add_right le_rfl

variable {F : ℝ → ℝ}

/-- If `dQ ≪ λ`, then `Q` is absolutely continuous on every compact subinterval of `(0, 1)`. -/
theorem locallyAbsCont_of_absolutelyContinuous (hF : IsCDF F) (hac : lsMeasure F ≪ volume) :
    LocallyAbsCont (quantileFn F) := by
  intro a b ha hab hb
  set c := (b + 1) / 2 with hc
  have hc1 : c < 1 := by linarith
  set κ := (lsMeasure F).restrict (Ico a c) with hκdef
  have : IsFiniteMeasure κ := ⟨by
    rw [Measure.restrict_apply_univ, hF.lsMeasure_Ico ha (by linarith) hc1]
    exact ENNReal.ofReal_lt_top⟩
  have hκ : κ ≪ volume := (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans hac
  set q : ℝ → ℝ := fun u => (κ.rnDeriv volume u).toReal with hqdef
  have hqi : Integrable q volume := Measure.integrable_toReal_rnDeriv
  have key : ∀ y ∈ Icc a b, quantileFn F y - quantileFn F a = ∫ v in a..y, q v := by
    intro y hy
    have hy1 : y < 1 := by linarith [hy.2]
    have hmono : quantileFn F a ≤ quantileFn F y := by
      have h1 : y ≤ F (quantileFn F y) :=
        (hF.le_apply_iff_quantileFn_le ⟨by linarith [hy.1], hy1⟩).mpr le_rfl
      exact (hF.le_apply_iff_quantileFn_le ⟨ha, by linarith⟩).mp (hy.1.trans h1)
    have hsub : Ico a y ⊆ Ico a c := Ico_subset_Ico_right (by linarith [hy.2])
    have h1 : κ (Ico a y) = ENNReal.ofReal (quantileFn F y - quantileFn F a) := by
      rw [hκdef, Measure.restrict_apply measurableSet_Ico, inter_eq_left.mpr hsub,
        hF.lsMeasure_Ico ha hy.1 hy1]
    have h2 : ∫⁻ v in Ico a y, κ.rnDeriv volume v = κ (Ico a y) :=
      Measure.setLIntegral_rnDeriv hκ _
    rw [intervalIntegral.integral_of_le hy.1, integral_Ioc_eq_integral_Ioo,
      ← integral_Ico_eq_integral_Ioo, hqdef,
      integral_toReal (Measure.measurable_rnDeriv _ _).aemeasurable
        (ae_restrict_of_ae (Measure.rnDeriv_lt_top κ volume)), h2, h1,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hmono)]
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => quantileFn F a) a b :=
    (LipschitzWith.const (quantileFn F a)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hint := (hqi.intervalIntegrable (a := a) (b := b)).absolutelyContinuousOnInterval_intervalIntegral
    (c := a) left_mem_uIcc
  refine (hconst.add hint).congr fun y hy => ?_
  rw [uIcc_of_le hab] at hy
  simp only [Pi.add_apply]
  rw [← key y hy]
  ring

end QuantileProcess.QuantileL1
