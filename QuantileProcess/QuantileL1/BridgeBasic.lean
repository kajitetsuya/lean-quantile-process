/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.QuantileL1.CharBound
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Brownian bridges and step functions in `L¹(ℝ)`

* `IsBrownianBridge B P`: `B` is a Brownian bridge on `[0, 1]`: a centred Gaussian process with
  `E B(s) B(t) = min(s, t) - s t`, continuous sample paths on `[0, 1]`, tied to zero at `0` and `1`
  (for every sample point, a version that exists for any Brownian bridge).
* Second moments: `E (B(b) - B(a))² = (b - a)(1 - (b - a))` for `a ≤ b`; joint measurability of
  `(ω, x) ↦ B(F(x), ω)`.
* `cellL1 k j`, `stepL1 k a = ∑_j a_j 1_{cell j}` and their representatives.
* `integral_sq_sum`: `E (∑_j c_j Y_j)² = ∑_{j, j'} c_j c_{j'} E Y_j Y_{j'}`.
-/

namespace QuantileProcess.QuantileL1

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

/-- A Brownian bridge on `[0, 1]`, with continuous paths tied to zero. -/
structure IsBrownianBridge {Ω : Type*} [MeasurableSpace Ω] (B : ℝ → Ω → ℝ) (P : Measure Ω) :
    Prop where
  measurable : ∀ t, Measurable (B t)
  gaussian : IsGaussianProcess (fun t : Icc (0 : ℝ) 1 => B t) P
  integral_eq_zero : ∀ t ∈ Icc (0 : ℝ) 1, ∫ ω, B t ω ∂P = 0
  integral_mul : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    ∫ ω, B s ω * B t ω ∂P = min s t - s * t
  continuousOn : ∀ ω, ContinuousOn (fun t => B t ω) (Icc 0 1)
  zero : ∀ ω, B 0 ω = 0
  one : ∀ ω, B 1 ω = 0

variable {F : ℝ → ℝ} {k : ℕ}

/-! ### Squares of finite sums -/

theorem integral_sq_sum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} (s : Finset ι)
    (c : ι → ℝ) {Y : ι → Ω → ℝ} (hY : ∀ j, MemLp (Y j) 2 P) :
    ∫ ω, (∑ j ∈ s, c j * Y j ω) ^ 2 ∂P =
      ∑ j ∈ s, ∑ j' ∈ s, c j * c j' * ∫ ω, Y j ω * Y j' ω ∂P := by
  have hi : ∀ j j', Integrable (fun ω => Y j ω * Y j' ω) P := fun j j' =>
    (hY j).integrable_mul (hY j')
  simp_rw [sq, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun j' _ =>
    ((hi j j').const_mul (c j * c j')).congr (ae_of_all _ fun ω => by ring)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun j' _ =>
    ((hi j j').const_mul (c j * c j')).congr (ae_of_all _ fun ω => by ring)]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext ω
  ring

/-! ### Step functions on the grid -/

theorem volume_cell_ne_top (k : ℕ) (j : ℤ) : volume (cell k j) ≠ ∞ := by
  rw [cell, Real.volume_Ico]; exact ENNReal.ofReal_ne_top

/-- The class of `1_{[j/k, (j+1)/k)}` in `L¹(ℝ)`. -/
noncomputable def cellL1 (k : ℕ) (j : ℤ) : L1Real :=
  indicatorConstLp 1 (measurableSet_cell k j) (volume_cell_ne_top k j) (1 : ℝ)

/-- `∑_j a_j 1_{cell j}` in `L¹(ℝ)`. -/
noncomputable def stepL1 (k : ℕ) (a : ℤ → ℝ) : L1Real :=
  ∑ j ∈ gridIdx k, a j • cellL1 k j

theorem coeFn_stepL1 (hk : 0 < k) (a : ℤ → ℝ) :
    (stepL1 k a : ℝ → ℝ) =ᵐ[volume]
      fun x => if x ∈ Ico (-(k : ℝ)) k then a ⌊(k : ℝ) * x⌋ else 0 := by
  have hall : ∀ᵐ x ∂(volume : Measure ℝ), ∀ j ∈ gridIdx k,
      ((a j • cellL1 k j : L1Real) : ℝ → ℝ) x = (cell k j).indicator (fun _ => a j) x := by
    refine (Filter.eventually_all_finset _).mpr fun j _ => ?_
    filter_upwards [Lp.coeFn_smul (a j) (cellL1 k j), indicatorConstLp_coeFn (p := 1)
      (hs := measurableSet_cell k j) (hμs := volume_cell_ne_top k j) (c := (1 : ℝ))]
      with x h1 h2
    rw [h1, Pi.smul_apply, cellL1, h2, smul_eq_mul]
    by_cases hx : x ∈ cell k j
    · simp [hx]
    · simp [hx]
  filter_upwards [Lp.coeFn_finsetSum (μ := volume) (p := 1) (gridIdx k)
    (fun j => a j • cellL1 k j), hall] with x h1 h2
  rw [stepL1, h1, Finset.sum_apply, Finset.sum_congr rfl h2, sum_cell_indicator hk]

theorem apply_stepL1 (L : StrongDual ℝ L1Real) (k : ℕ) (a : ℤ → ℝ) :
    L (stepL1 k a) = ∑ j ∈ gridIdx k, a j * L (cellL1 k j) := by
  simp [stepL1, map_sum, map_smul, smul_eq_mul]

/-! ### Brownian bridge moments -/

section Bridge

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ → Ω → ℝ} (hB : IsBrownianBridge B P)

include hB in
theorem IsBrownianBridge.memLp_two {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : MemLp (B t) 2 P :=
  (hB.gaussian.hasGaussianLaw_eval (t := ⟨t, ht⟩)).memLp_two

include hB in
theorem IsBrownianBridge.integral_sq {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    ∫ ω, B a ω ^ 2 ∂P = a * (1 - a) := by
  have := hB.integral_mul a ha a ha
  simp only [min_self] at this
  simp_rw [sq]
  rw [this]
  ring

include hB in
theorem IsBrownianBridge.integral_sq_sub {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) :
    ∫ ω, (B a ω - B b ω) ^ 2 ∂P = (b - a) * (1 - (b - a)) := by
  have h2a := hB.memLp_two ha
  have h2b := hB.memLp_two hb
  have e : (fun ω => (B a ω - B b ω) ^ 2) =
      fun ω => B a ω * B a ω - 2 * (B a ω * B b ω) + B b ω * B b ω := by
    funext ω; ring
  have i1 : Integrable (fun ω => B a ω * B a ω) P := h2a.integrable_mul h2a
  have i2 : Integrable (fun ω => 2 * (B a ω * B b ω)) P := (h2a.integrable_mul h2b).const_mul 2
  have i3 : Integrable (fun ω => B b ω * B b ω) P := h2b.integrable_mul h2b
  have i12 : Integrable (fun ω => B a ω * B a ω - 2 * (B a ω * B b ω)) P := i1.sub i2
  rw [e, integral_add i12 i3, integral_sub i1 i2, integral_const_mul, hB.integral_mul a ha a ha,
    hB.integral_mul a ha b hb, hB.integral_mul b hb b hb, min_self, min_self, min_eq_left hab]
  ring

omit [IsProbabilityMeasure P] in
include hB in
/-- `(ω, x) ↦ B(F(x), ω)` is jointly measurable. -/
theorem IsBrownianBridge.measurable_comp (hF : IsCDF F) :
    Measurable (Function.uncurry fun ω x => B (F x) ω) := by
  set B' : ℝ → Ω → ℝ := fun t ω => B (projIcc 0 1 zero_le_one t) ω with hB'
  have hcont : ∀ ω, Continuous fun t => B' t ω := fun ω =>
    (hB.continuousOn ω).comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun t => Subtype.mem _
  have hm : Measurable (Function.uncurry B') :=
    measurable_uncurry_of_continuous_of_measurable hcont fun t => hB.measurable _
  have hF01 : ∀ x, F x ∈ Icc (0 : ℝ) 1 := fun x => ⟨hF.nonneg x, hF.le_one x⟩
  have e : (Function.uncurry fun ω x => B (F x) ω) =
      Function.uncurry B' ∘ fun p : Ω × ℝ => (F p.2, p.1) := by
    funext p
    simp only [Function.uncurry_apply_pair, Function.comp_apply, hB',
      projIcc_of_mem zero_le_one (hF01 p.2)]
    rfl
  rw [e]
  exact hm.comp ((hF.measurable.comp measurable_snd).prodMk measurable_fst)

end Bridge

end QuantileProcess.QuantileL1
