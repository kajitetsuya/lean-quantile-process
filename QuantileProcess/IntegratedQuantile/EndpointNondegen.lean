/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.TailsExact

/-!
# Nondegeneracy of the endpoint limit

Let `F` be a cdf, `β_F = sup {x : F x < 1} ∈ (-∞, ∞]` its upper support endpoint (`upperEnd F`,
an `EReal`) and `K(x) = ∫_0^x (1 - F)` (`intSurvivalFn F`). For an i.i.d. sample with
`E[K(X₁)²] < ∞`, the endpoint of the primitive of the integrated quantile process satisfies
`U_n(1) ⇝ N(0, Var K(X₁))` (`alexiewicz_exact_limit`). This file shows that this variance is
positive unless `X₁` is almost surely constant.

* `coe_le_upperEnd_iff`: `x ≤ β_F ↔ ∀ y < x, F y < 1`.
* `intSurvivalFn_lt_intSurvivalFn`, `intSurvivalFn_strictMonoOn`: `K` is strictly increasing on
  `(-∞, β_F] ∩ ℝ`, closed at `β_F` when `β_F` is finite.
* `ae_coe_le_upperEnd`: `X ≤ β_F` almost surely.
* `variance_intSurvivalFn_pos_iff`: under `E[K(X)²] < ∞`, `0 < Var K(X)` iff `X` is not a.s.
  constant.
* `gaussianReal_variance_intSurvivalFn_ne_dirac`, `alexiewicz_exact_limit_nondegenerate`: the
  endpoint limit law is not a Dirac mass when `X₁` is not a.s. constant.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped NNReal

/-- `x ≤ β_F` iff `F y < 1` for every `y < x`. -/
theorem coe_le_upperEnd_iff {F : ℝ → ℝ} (hF : Monotone F) {x : ℝ} :
    (x : EReal) ≤ upperEnd F ↔ ∀ y < x, F y < 1 := by
  constructor
  · intro hx y hy
    have : (y : EReal) < upperEnd F := lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hy) hx
    obtain ⟨b, ⟨z, hz, rfl⟩, hyz⟩ := lt_sSup_iff.mp this
    exact lt_of_le_of_lt (hF (EReal.coe_lt_coe_iff.mp hyz).le) hz
  · intro h
    by_contra hlt
    push Not at hlt
    obtain ⟨y, hy1, hy2⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
    have hyx : y < x := EReal.coe_lt_coe_iff.mp hy2
    have : (y : EReal) ≤ upperEnd F := le_sSup ⟨y, h y hyx, rfl⟩
    exact absurd hy1 (not_lt.mpr this)

/-- `K y - K x = ∫_x^y F̄`. -/
theorem intSurvivalFn_sub_intSurvivalFn {F : ℝ → ℝ} (hF : IsCDF F) (x y : ℝ) :
    intSurvivalFn F y - intSurvivalFn F x = ∫ t in x..y, (1 - F t) := by
  rw [hF.intSurvivalFn_eq_add x y]
  ring

/-- `K x < K y` whenever `x < y ≤ β_F` (with `y ≤ β_F` written as `∀ t < y, F t < 1`). -/
theorem intSurvivalFn_lt_intSurvivalFn {F : ℝ → ℝ} (hF : IsCDF F) {x y : ℝ} (hxy : x < y)
    (hy : ∀ t < y, F t < 1) : intSurvivalFn F x < intSurvivalFn F y := by
  have h := intervalIntegral.intervalIntegral_pos_of_pos_on (hF.intervalIntegrable_fbar x y)
    (fun t ht => sub_pos.mpr (hy t ht.2)) hxy
  rw [← intSurvivalFn_sub_intSurvivalFn hF] at h
  linarith

/-- **`K` is strictly increasing on `(-∞, β_F] ∩ ℝ`.** -/
theorem intSurvivalFn_strictMonoOn {F : ℝ → ℝ} (hF : IsCDF F) :
    StrictMonoOn (intSurvivalFn F) {x : ℝ | (x : EReal) ≤ upperEnd F} := fun _ _ _ hy hxy =>
  intSurvivalFn_lt_intSurvivalFn hF hxy ((coe_le_upperEnd_iff hF.mono).mp hy)

section Variable

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X₀ : Ω → ℝ}

/-- `X ≤ β_F` almost surely. -/
theorem ae_coe_le_upperEnd (hX : Measurable X₀) :
    ∀ᵐ ω ∂P, ((X₀ ω : ℝ) : EReal) ≤ upperEnd (cdf (P.map X₀)) := by
  set F : ℝ → ℝ := ⇑(cdf (P.map X₀)) with hFdef
  have hFc : IsCDF F := isCDF_cdf _
  have hq : ∀ q : ℚ, ∀ᵐ ω ∂P, 1 ≤ F q → X₀ ω ≤ q := by
    intro q
    by_cases h1 : 1 ≤ F q
    · have hm : MeasurableSet {ω | X₀ ω ≤ q} := measurableSet_le hX measurable_const
      have hc := probReal_compl_eq_one_sub (μ := P) hm
      have hz : P.real {ω | X₀ ω ≤ q}ᶜ = 0 := by
        have h2 : P.real {ω | X₀ ω ≤ q} = F q := (cdf_map_eq_measureReal hX q).symm
        linarith [measureReal_nonneg (μ := P) (s := {ω | X₀ ω ≤ q}ᶜ)]
      rw [measureReal_eq_zero_iff] at hz
      rw [ae_iff]
      refine measure_mono_null (fun ω hω => ?_) hz
      simp only [mem_ofPred_eq, not_imp] at hω
      exact hω.2
    · exact Eventually.of_forall fun ω h => absurd h h1
  rw [← ae_all_iff] at hq
  filter_upwards [hq] with ω hω
  refine (coe_le_upperEnd_iff hFc.mono).mpr fun y hy => ?_
  by_contra hF1
  push Not at hF1
  obtain ⟨q, hyq, hqx⟩ := exists_rat_btwn hy
  have := hω q (hF1.trans (hFc.mono hyq.le))
  linarith

/-- If `X` is a.s. constant then `Var K(X) = 0` (no moment assumption). -/
theorem variance_intSurvivalFn_eq_zero_of_ae_const {c : ℝ} (hc : X₀ =ᵐ[P] fun _ => c) :
    Var[fun ω => intSurvivalFn (cdf (P.map X₀)) (X₀ ω); P] = 0 := by
  rw [variance_congr (show (fun ω => intSurvivalFn (cdf (P.map X₀)) (X₀ ω)) =ᵐ[P]
    fun _ => intSurvivalFn (cdf (P.map X₀)) c from hc.mono fun ω h => by simp only [h])]
  simp [variance, evariance]

/-- **Nondegeneracy.** Under `E[K(X)²] < ∞`, `Var K(X) > 0` iff `X` is not a.s. constant. -/
theorem variance_intSurvivalFn_pos_iff (hX : Measurable X₀)
    (hK : MemLp (fun ω => intSurvivalFn (cdf (P.map X₀)) (X₀ ω)) 2 P) :
    0 < Var[fun ω => intSurvivalFn (cdf (P.map X₀)) (X₀ ω); P] ↔
      ¬ ∃ c : ℝ, X₀ =ᵐ[P] fun _ => c := by
  constructor
  · rintro hpos ⟨c, hc⟩
    rw [variance_intSurvivalFn_eq_zero_of_ae_const hc] at hpos
    exact lt_irrefl _ hpos
  · intro hnc
    by_contra hpos
    have hV : Var[fun ω => intSurvivalFn (cdf (P.map X₀)) (X₀ ω); P] = 0 :=
      le_antisymm (not_lt.mp hpos) (variance_nonneg _ _)
    have h0 := ae_eq_integral_of_variance_eq_zero hK hV
    have hS := ae_coe_le_upperEnd (P := P) hX
    obtain ⟨ω₀, hω₀K, hω₀S⟩ := (h0.and hS).exists
    refine hnc ⟨X₀ ω₀, ?_⟩
    filter_upwards [h0, hS] with ω hωK hωS
    exact (intSurvivalFn_strictMonoOn (isCDF_cdf _)).injOn hωS hω₀S (hωK.trans hω₀K.symm)

/-- `0 < (Var K(X)).toNNReal` when `X` is not a.s. constant and `E[K(X)²] < ∞`. -/
theorem toNNReal_variance_intSurvivalFn_pos (hX : Measurable X₀)
    (hK : MemLp (fun ω => intSurvivalFn (cdf (P.map X₀)) (X₀ ω)) 2 P)
    (hnc : ¬ ∃ c : ℝ, X₀ =ᵐ[P] fun _ => c) :
    0 < (Var[fun ω => intSurvivalFn (cdf (P.map X₀)) (X₀ ω); P]).toNNReal :=
  Real.toNNReal_pos.mpr ((variance_intSurvivalFn_pos_iff hX hK).mpr hnc)

/-- The endpoint limit law `N(0, Var K(X))` is not a Dirac mass when `X` is not a.s. constant
and `E[K(X)²] < ∞`. -/
theorem gaussianReal_variance_intSurvivalFn_ne_dirac (hX : Measurable X₀)
    (hK : MemLp (fun ω => intSurvivalFn (cdf (P.map X₀)) (X₀ ω)) 2 P)
    (hnc : ¬ ∃ c : ℝ, X₀ =ᵐ[P] fun _ => c) (c : ℝ) :
    gaussianReal 0 (Var[fun ω => intSurvivalFn (cdf (P.map X₀)) (X₀ ω); P]).toNNReal ≠
      Measure.dirac c := by
  intro h
  have hv := toNNReal_variance_intSurvivalFn_pos hX hK hnc
  have := variance_id_gaussianReal (μ := 0)
    (v := (Var[fun ω => intSurvivalFn (cdf (P.map X₀)) (X₀ ω); P]).toNNReal)
  rw [h, variance_dirac] at this
  exact hv.ne (NNReal.coe_injective this)

end Variable

/-- **Endpoint limit with nondegeneracy**: for an i.i.d. sample with `E[K(X₁)²] < ∞`, if `X₁` is
not a.s. constant, then `U_n(1) ⇝ N(0, v)` with `v = Var K(X₁) > 0`, and the limit is not a
Dirac mass. -/
theorem alexiewicz_exact_limit_nondegenerate {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hX : IIDSample μ P X)
    (hK : MemLp (fun ω => intSurvivalFn (cdf μ) (X 0 ω)) 2 P)
    (hnc : ¬ ∃ c : ℝ, X 0 =ᵐ[P] fun _ => c) :
    0 < Var[fun ω => intSurvivalFn (cdf μ) (X 0 ω); P] ∧
      TendstoInDistribution (fun n ω => primL1 (iqProcL1 μ (fun i => X i ω) n) 1) atTop id
        (fun _ => P) (gaussianReal 0 (Var[fun ω => intSurvivalFn (cdf μ) (X 0 ω); P]).toNNReal) ∧
      ∀ c : ℝ, gaussianReal 0 (Var[fun ω => intSurvivalFn (cdf μ) (X 0 ω); P]).toNNReal ≠
        Measure.dirac c := by
  obtain ⟨-, -, -, -, -, hend⟩ := alexiewicz_exact_limit hX hK
  obtain ⟨hXm, -, -, rfl⟩ := hX
  exact ⟨(variance_intSurvivalFn_pos_iff (hXm 0) hK).mpr hnc, hend,
    gaussianReal_variance_intSurvivalFn_ne_dirac (hXm 0) hK hnc⟩

end QuantileProcess.IntegratedQuantile
