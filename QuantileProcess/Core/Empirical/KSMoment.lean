/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.Core.Empirical.DonskerKS
import Mathlib.Analysis.PSeries

/-!
# A uniform second-moment bound for `√n ‖F_n - F‖_∞`

For an i.i.d. sequence with law `μ` on `ℝ`, `E (√n ‖F_n - F‖_∞)² ≤ ksSqBound` for every `n`,
with a constant that does not depend on `μ` or `n` (`lintegral_sq_sqrt_sup_le`). A uniform second-moment bound implies uniform integrability of
`{√n ‖F_n - F‖_∞}`; that consequence is not stated separately.

The bound comes from the chaining tail bound `P(√n ‖F_n - F‖_∞ > 10 c + 1) ≤ 22 / c⁴`, `c ≥ 1`
(`sampleLaw_sqrt_sup_gt_le`, transferred to i.i.d. sequences by `iid_sqrt_sup_gt_le`), and the
elementary inequality `E f ≤ ∑_{j ∈ ℕ} P(f > j)` for `f ≥ 0` (`lintegral_le_tsum_meas_gt`). No
Dvoretzky–Kiefer–Wolfowitz inequality is used. The proof needs no measurability of
`ω ↦ ‖F_n - F‖_∞`; for a non-measurable `f`, `∫⁻` is the lower integral, but the supremum is in
fact measurable (it is a supremum over the rationals), so the bound is a bound on the
expectation.
-/

namespace QuantileProcess.Core

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- **Tail bound for an i.i.d. sequence**: `P(√n ‖F_n - F‖_∞ > 10 c + 1) ≤ 22 / c⁴` for `c ≥ 1`. -/
theorem iid_sqrt_sup_gt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : IIDSample μ P X) {c : ℝ} (hc1 : 1 ≤ c)
    (n : ℕ) :
    P {ω | 10 * c + 1 < √(n : ℝ) * ⨆ t, |empCdf (fun i => X i ω) n t - cdf μ t|} ≤
      ENNReal.ofReal (22 / c ^ 4) := by
  have := hX.isProbabilityMeasure
  set Φ : Ω → Fin n → ℝ := fun ω i => X i ω with hΦdef
  have hΦ : Measurable Φ := measurable_pi_iff.mpr fun i => hX.measurable i
  have hset : {ω | 10 * c + 1 < √(n : ℝ) * ⨆ t, |empCdf (fun i => X i ω) n t - cdf μ t|} =
      Φ ⁻¹' {x | 10 * c + 1 < √(n : ℝ) * ⨆ t, |empCdf (finSeq x) n t - cdf μ t|} := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, hΦdef, empCdf_finSeq_restrict (fun i => X i ω)]
  rw [hset]
  calc P (Φ ⁻¹' _) ≤ P.map Φ _ := Measure.le_map_apply hΦ.aemeasurable _
    _ = sampleLaw μ n _ := by rw [hX.map_fin n]
    _ ≤ _ := sampleLaw_sqrt_sup_gt_le μ hc1 n

/-- `E f ≤ ∑_{j ∈ ℕ} P(f > j)` for `f ≥ 0`, without measurability of `f`. -/
theorem lintegral_le_tsum_meas_gt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : Ω → ℝ) :
    ∫⁻ ω, ENNReal.ofReal (f ω) ∂P ≤ ∑' j : ℕ, P {w | (j : ℝ) < f w} := by
  calc ∫⁻ ω, ENNReal.ofReal (f ω) ∂P
      ≤ ∫⁻ ω, ∑' j : ℕ, (toMeasurable P {w | (j : ℝ) < f w}).indicator 1 ω ∂P := by
        refine lintegral_mono fun ω => ?_
        calc ENNReal.ofReal (f ω) ≤ (⌈f ω⌉₊ : ℝ≥0∞) := by
              rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
          _ = ∑ _j ∈ Finset.range ⌈f ω⌉₊, (1 : ℝ≥0∞) := by simp
          _ ≤ ∑ j ∈ Finset.range ⌈f ω⌉₊, (toMeasurable P {w | (j : ℝ) < f w}).indicator 1 ω := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hmem : ω ∈ toMeasurable P {w | (j : ℝ) < f w} :=
                subset_toMeasurable _ _ (Nat.lt_ceil.1 (Finset.mem_range.1 hj))
              simp [indicator_of_mem hmem]
          _ ≤ _ := ENNReal.sum_le_tsum _
    _ = ∑' j : ℕ, ∫⁻ ω, (toMeasurable P {w | (j : ℝ) < f w}).indicator 1 ω ∂P :=
        lintegral_tsum fun j =>
          (measurable_one.indicator (measurableSet_toMeasurable _ _)).aemeasurable
    _ = ∑' j : ℕ, P {w | (j : ℝ) < f w} := by
        congr 1; ext j
        rw [lintegral_indicator_one (measurableSet_toMeasurable _ _), measure_toMeasurable]

/-- The summands of `ksSqBound`. -/
noncomputable def ksSqTerm (j : ℕ) : ℝ := if j < 484 then 1 else 3520000 / (j : ℝ) ^ 2

theorem ksSqTerm_nonneg (j : ℕ) : 0 ≤ ksSqTerm j := by
  unfold ksSqTerm; split_ifs <;> positivity

theorem summable_ksSqTerm : Summable ksSqTerm := by
  have h1 : Summable fun j : ℕ => 3520000 * (1 / (j : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow.2 one_lt_two).mul_left _
  have h2 : Summable fun j : ℕ => if j < 484 then (1 : ℝ) else 0 := by
    refine summable_of_ne_finset_zero (s := Finset.range 484) fun j hj => ?_
    rw [Finset.mem_range] at hj
    simp [hj]
  refine (h1.add h2).of_nonneg_of_le ksSqTerm_nonneg fun j => ?_
  unfold ksSqTerm
  split_ifs with h
  · have : 0 ≤ 3520000 * (1 / (j : ℝ) ^ 2) := by positivity
    linarith
  · rw [mul_one_div]; linarith

/-- The constant in the second-moment bound. -/
noncomputable def ksSqBound : ℝ := ∑' j, ksSqTerm j

/-- **Uniform second-moment bound**: `E (√n ‖F_n - F‖_∞)² ≤ ksSqBound` for every `n` and every law
`μ`. -/
theorem lintegral_sq_sqrt_sup_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : IIDSample μ P X) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal ((√(n : ℝ) * ⨆ t, |empCdf (fun i => X i ω) n t - cdf μ t|) ^ 2) ∂P ≤
      ENNReal.ofReal ksSqBound := by
  set S : Ω → ℝ := fun ω => √(n : ℝ) * ⨆ t, |empCdf (fun i => X i ω) n t - cdf μ t| with hSdef
  have hS0 : ∀ ω, 0 ≤ S ω := fun ω =>
    mul_nonneg (Real.sqrt_nonneg _) (Real.iSup_nonneg fun t => abs_nonneg _)
  refine (lintegral_le_tsum_meas_gt P fun ω => S ω ^ 2).trans ?_
  rw [ksSqBound, ENNReal.ofReal_tsum_of_nonneg ksSqTerm_nonneg summable_ksSqTerm]
  refine ENNReal.tsum_le_tsum fun j => ?_
  unfold ksSqTerm
  split_ifs with hj
  · rw [ENNReal.ofReal_one]; exact prob_le_one
  · rw [not_lt] at hj
    have hj' : (484 : ℝ) ≤ j := by exact_mod_cast hj
    set s := √(j : ℝ) with hsdef
    have hs22 : 22 ≤ s := by
      rw [hsdef, show (22 : ℝ) = √484 by
        rw [show (484 : ℝ) = 22 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hj'
    have hs2 : s ^ 2 = j := Real.sq_sqrt (by positivity)
    set c := (s - 1) / 10 with hcdef
    have hc1 : 1 ≤ c := by rw [hcdef, le_div_iff₀ (by norm_num)]; linarith
    have hsub : {w | (j : ℝ) < S w ^ 2} ⊆
        {ω | 10 * c + 1 < √(n : ℝ) * ⨆ t, |empCdf (fun i => X i ω) n t - cdf μ t|} := by
      intro w hw
      simp only [mem_ofPred_eq] at hw ⊢
      have h1 : s < S w := by
        have := Real.sqrt_lt_sqrt (Nat.cast_nonneg j) hw
        rwa [Real.sqrt_sq (hS0 w)] at this
      have h2 : 10 * c + 1 = s := by rw [hcdef]; ring
      rw [h2]; exact h1
    refine (measure_mono hsub).trans ((iid_sqrt_sup_gt_le hX hc1 n).trans ?_)
    refine ENNReal.ofReal_le_ofReal ?_
    have hc20 : s / 20 ≤ c := by rw [hcdef]; linarith
    have hc4 : (s / 20) ^ 4 ≤ c ^ 4 := pow_le_pow_left₀ (by positivity) hc20 4
    have hjpos : (0 : ℝ) < (j : ℝ) ^ 2 := by positivity
    have hcpos : (0 : ℝ) < c ^ 4 := by positivity
    rw [div_le_div_iff₀ hcpos hjpos]
    have hs4 : s ^ 4 = (j : ℝ) ^ 2 := by rw [← hs2]; ring
    nlinarith [hc4, hs4]

theorem ksSqBound_nonneg : 0 ≤ ksSqBound := tsum_nonneg ksSqTerm_nonneg

end QuantileProcess.Core
