/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.TestFunction
import QuantileProcess.Core.Spaces.Defs
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Elements of `A` as distributions

Elements of the Alexiewicz space `A = {H' : H ∈ C_e}` are represented by their primitives in
`C_e = {H ∈ C(EReal, ℝ) : H(-∞) = 0}` (`Ce`); the distribution `H'` acts on a test function
`φ ∈ C_c^∞(ℝ)` by `L_φ(H) = -∫ H φ'` (`distPair`).

* `distPair_eq_zero_iff`: `H ∈ C_e` is determined by its derivative: `H' = 0` iff `H = 0`. Hence
  `J : A → C_e` is well defined and `‖H'‖_A = ‖H‖_∞` is a norm.
* `abs_distPair_le`: `|L_φ(H)| ≤ ‖H‖_∞ ‖φ'‖_{L¹}`, so `L_φ` is continuous (`distPairCLM`).
* `isGaussian_of_map_val`: a law on `C_e` whose image in `C(EReal, ℝ)` is Gaussian is Gaussian.
* `measure_eq_of_distPair`: Borel probability measures on `C_e` with the same laws of all finite
  families `(L_{φ_j})_j` are equal.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

/-- `L_φ(H) = -∫ H φ'`: the action of the distributional derivative `H'` on `φ`. -/
noncomputable def distPair (φ : ℝ → ℝ) (H : C(EReal, ℝ)) : ℝ :=
  -∫ x : ℝ, H x * deriv φ x

theorem continuous_comp_coe_ereal (H : C(EReal, ℝ)) : Continuous fun x : ℝ => H x :=
  H.continuous.comp continuous_coe_real_ereal

theorem abs_apply_le_norm (H : C(EReal, ℝ)) (x : EReal) : |H x| ≤ ‖H‖ := by
  simpa [Real.norm_eq_abs] using H.norm_coe_le_norm x

theorem integrable_mul_of_bdd {g u : ℝ → ℝ} (hg : Continuous g) {C : ℝ} (hb : ∀ x, |g x| ≤ C)
    (hu : Integrable u) : Integrable fun x => g x * u x :=
  hu.bdd_mul hg.aestronglyMeasurable (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)

theorem integrable_apply_mul (H : C(EReal, ℝ)) {u : ℝ → ℝ} (hu : Integrable u) :
    Integrable fun x : ℝ => H x * u x :=
  integrable_mul_of_bdd (continuous_comp_coe_ereal H) (fun x => abs_apply_le_norm H x) hu

theorem abs_integral_apply_mul_le (H : C(EReal, ℝ)) {u : ℝ → ℝ} (hu : Integrable u) :
    |∫ x : ℝ, H x * u x| ≤ ‖H‖ * ∫ x, |u x| := by
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hu.abs.const_mul _) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_apply_le_norm H x) (abs_nonneg _)

theorem one_le_infty : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  exact_mod_cast le_top

theorem IsTest.integrable_deriv {φ : ℝ → ℝ} (hφ : IsTest φ) : Integrable (deriv φ) :=
  (hφ.1.continuous_deriv one_le_infty).integrable_of_hasCompactSupport hφ.2.deriv

theorem abs_distPair_le {φ : ℝ → ℝ} (hφ : IsTest φ) (H : C(EReal, ℝ)) :
    |distPair φ H| ≤ ‖H‖ * ∫ x, |deriv φ x| := by
  rw [distPair, abs_neg]
  exact abs_integral_apply_mul_le H (IsTest.integrable_deriv hφ)

theorem distPair_add {φ : ℝ → ℝ} (hφ : IsTest φ) (H G : C(EReal, ℝ)) :
    distPair φ (H + G) = distPair φ H + distPair φ G := by
  simp only [distPair, ContinuousMap.add_apply, add_mul]
  rw [integral_add (integrable_apply_mul H (IsTest.integrable_deriv hφ))
    (integrable_apply_mul G (IsTest.integrable_deriv hφ)), neg_add]

theorem distPair_smul {φ : ℝ → ℝ} (_hφ : IsTest φ) (c : ℝ) (H : C(EReal, ℝ)) :
    distPair φ (c • H) = (RingHom.id ℝ) c • distPair φ H := by
  simp only [distPair, ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
  rw [integral_const_mul]
  ring

/-- `L_φ` as a continuous linear functional. -/
noncomputable def distPairCLM {φ : ℝ → ℝ} (hφ : IsTest φ) : C(EReal, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := distPair φ
      map_add' := distPair_add hφ
      map_smul' := distPair_smul hφ }
    (∫ x, |deriv φ x|) fun H => by
      rw [Real.norm_eq_abs, mul_comm]; exact abs_distPair_le hφ H

theorem distPairCLM_apply {φ : ℝ → ℝ} (hφ : IsTest φ) (H : C(EReal, ℝ)) :
    distPairCLM hφ H = distPair φ H := rfl

/-- `H ∈ C_e` is determined by its distributional derivative. -/
theorem exists_bound_of_hasCompactSupport {ψ : ℝ → ℝ} (hψ : HasCompactSupport ψ) :
    ∃ R : ℝ, ∀ t, R < |t| → ψ t = 0 := by
  obtain ⟨R, hR⟩ := hψ.isCompact.isBounded.subset_closedBall 0
  refine ⟨R, fun t ht => image_eq_zero_of_notMem_tsupport fun h => ?_⟩
  have := hR h
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
  linarith

/-- For a test function `ψ`, `x ↦ ∫_x^{x+c} ψ` is a test function with derivative
`ψ(x + c) - ψ(x)`. -/
theorem isTest_shift {ψ : ℝ → ℝ} (hψ : IsTest ψ) (c : ℝ) :
    IsTest (fun x => (∫ t in (0 : ℝ)..(x + c), ψ t) - ∫ t in (0 : ℝ)..x, ψ t) ∧
      deriv (fun x => (∫ t in (0 : ℝ)..(x + c), ψ t) - ∫ t in (0 : ℝ)..x, ψ t) =
        fun x => ψ (x + c) - ψ x := by
  have hc : Continuous ψ := hψ.1.continuous
  have hd : ∀ x, HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, ψ t) (ψ x) x := fun x =>
    (hc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hdΨ : deriv (fun x => ∫ t in (0 : ℝ)..x, ψ t) = ψ := funext fun x => (hd x).deriv
  have hΨs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => ∫ t in (0 : ℝ)..x, ψ t) :=
    contDiff_infty_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt, by rw [hdΨ]; exact hψ.1⟩
  have hdφ : ∀ x, HasDerivAt (fun x => (∫ t in (0 : ℝ)..(x + c), ψ t) - ∫ t in (0 : ℝ)..x, ψ t)
      (ψ (x + c) - ψ x) x := fun x => (HasDerivAt.comp_add_const x c (hd (x + c))).sub (hd x)
  refine ⟨⟨(hΨs.comp (contDiff_id.add contDiff_const)).sub hΨs, ?_⟩,
    funext fun x => (hdφ x).deriv⟩
  obtain ⟨R, hR⟩ := exists_bound_of_hasCompactSupport hψ.2
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (R + |c|)) fun x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hx
  have hz : ∀ t ∈ uIcc x (x + c), ψ t = 0 := fun t ht => hR t (by
    have h1 := abs_sub_left_of_mem_uIcc ht
    rw [add_sub_cancel_left] at h1
    have h2 := abs_sub_abs_le_abs_sub x t
    rw [abs_sub_comm] at h2
    linarith)
  rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), intervalIntegral.integral_congr hz]
  simp

theorem apply_sub_eq_of_distPair_eq_zero {H : C(EReal, ℝ)} (h : ∀ φ, IsTest φ → distPair φ H = 0) (c y : ℝ) :
    H ↑(y - c) = H y := by
  have hcH : Continuous fun y : ℝ => H ↑(y - c) :=
    (continuous_comp_coe_ereal H).comp (continuous_id.sub continuous_const)
  have key : ∀ ψ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ → HasCompactSupport ψ →
      ∫ y, ψ y • (H ↑(y - c) - H y) = 0 := by
    intro ψ hψs hψc
    obtain ⟨hT, hD⟩ := isTest_shift ⟨hψs, hψc⟩ c
    have h0 := h _ hT
    rw [distPair, hD, neg_eq_zero] at h0
    have hψi : Integrable ψ := hψs.continuous.integrable_of_hasCompactSupport hψc
    have hsh : Integrable fun x => ψ (x + c) := hψi.comp_add_right c
    simp_rw [mul_sub] at h0
    rw [integral_sub (integrable_apply_mul H hsh) (integrable_apply_mul H hψi), sub_eq_zero] at h0
    have hcv : ∫ x : ℝ, H x * ψ (x + c) = ∫ y : ℝ, H ↑(y - c) * ψ y := by
      rw [← integral_add_right_eq_self (fun y : ℝ => H ↑(y - c) * ψ y) c]
      simp
    have hi1 : Integrable fun y : ℝ => ψ y * H ↑(y - c) := by
      simpa only [mul_comm] using
        integrable_mul_of_bdd hcH (fun y => abs_apply_le_norm H _) hψi
    have hi2 : Integrable fun y : ℝ => ψ y * H y := by
      simpa only [mul_comm] using integrable_apply_mul H hψi
    simp_rw [smul_eq_mul, mul_sub]
    rw [integral_sub hi1 hi2, sub_eq_zero]
    simp_rw [mul_comm (ψ _)]
    rw [← hcv, h0]
  have hcont : Continuous fun y : ℝ => H ↑(y - c) - H y := hcH.sub (continuous_comp_coe_ereal H)
  have hae := ae_eq_zero_of_integral_contDiff_smul_eq_zero hcont.locallyIntegrable key
  have hfun : (fun y : ℝ => H ↑(y - c) - H y) = fun _ => 0 :=
    (hcont.ae_eq_iff_eq volume continuous_const).mp hae
  exact sub_eq_zero.mp (congrFun hfun y)

theorem bot_top_of_const {H : C(EReal, ℝ)} {a : ℝ} (h : ∀ x : ℝ, H x = a) :
    H ⊥ = a ∧ H ⊤ = a := by
  have hbot : Tendsto (fun x : ℝ => (x : EReal)) atBot (𝓝 ⊥) :=
    EReal.tendsto_nhds_bot_iff_real.mpr fun y =>
      (eventually_lt_atBot y).mono fun x hx => by exact_mod_cast hx
  have htop : Tendsto (fun x : ℝ => (x : EReal)) atTop (𝓝 ⊤) :=
    EReal.tendsto_nhds_top_iff_real.mpr fun y =>
      (eventually_gt_atTop y).mono fun x hx => by exact_mod_cast hx
  have hc : (fun x : ℝ => H x) = fun _ => a := funext h
  constructor
  · have := (H.continuous.tendsto ⊥).comp hbot
    rw [Function.comp_def, hc] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
  · have := (H.continuous.tendsto ⊤).comp htop
    rw [Function.comp_def, hc] at this
    exact tendsto_nhds_unique this tendsto_const_nhds

/-- `H ∈ C_e` is determined by its distributional derivative. -/
theorem distPair_eq_zero_iff {H : C(EReal, ℝ)} (hH : H ⊥ = 0) :
    (∀ φ, IsTest φ → distPair φ H = 0) ↔ H = 0 := by
  constructor
  · intro h
    have hconst : ∀ x : ℝ, H x = H ((0 : ℝ) : EReal) := fun x => by
      simpa using (apply_sub_eq_of_distPair_eq_zero h x x).symm
    obtain ⟨hb, ht⟩ := bot_top_of_const hconst
    have h0 : H ((0 : ℝ) : EReal) = 0 := hb.symm.trans hH
    ext e
    induction e using EReal.rec with
    | bot => exact hH
    | top => rw [ContinuousMap.zero_apply, ht, h0]
    | coe x => rw [ContinuousMap.zero_apply, hconst x, h0]
  · rintro rfl φ _
    simp [distPair]
theorem measurableEmbedding_Ce_val :
    MeasurableEmbedding (Subtype.val : Ce → C(EReal, ℝ)) :=
  MeasurableEmbedding.subtype_coe isClosed_Ce.measurableSet

theorem isClosedEmbedding_Ce_val : IsClosedEmbedding (Subtype.val : Ce → C(EReal, ℝ)) :=
  isClosed_Ce.isClosedEmbedding_subtypeVal

/-- A measure on `C_e` whose push-forward to `C(EReal, ℝ)` is Gaussian is Gaussian
(Hahn–Banach). -/
theorem isGaussian_of_map_val (ν : Measure C(EReal, ℝ)) [IsGaussian ν] (ν' : Measure Ce)
    (hmap : ν'.map Subtype.val = ν) : IsGaussian ν' where
  map_eq_gaussianReal L := by
    have hme := measurableEmbedding_Ce_val
    obtain ⟨g, hg, -⟩ := exists_extension_norm_eq Ce L
    have hL : (L : Ce → ℝ) = g ∘ Subtype.val := funext fun x => (hg x).symm
    have h1 : ν'.map L = ν.map g := by
      rw [hL, ← Measure.map_map g.continuous.measurable hme.measurable, hmap]
    have h2 : ∫ x, L x ∂ν' = ∫ x, g x ∂ν := by
      rw [← hmap, hme.integral_map]
      exact integral_congr_ae (ae_of_all _ fun x => (hg x).symm)
    have h3 : Var[L; ν'] = Var[g; ν] := by
      rw [hL, ← hmap, variance_map g.continuous.aemeasurable hme.measurable.aemeasurable]
    rw [h1, h2, h3]
    exact IsGaussian.map_eq_gaussianReal g

/-- `φ'` as an element of `L¹(ℝ)`. -/
noncomputable def derivL1 (φ : ℝ → ℝ) : ℝ →₁[volume] ℝ := by
  classical
  exact if h : Integrable (deriv φ) then Integrable.toL1 (deriv φ) h else 0

theorem derivL1_eq {φ : ℝ → ℝ} (hφ : IsTest φ) :
    derivL1 φ = Integrable.toL1 (deriv φ) (IsTest.integrable_deriv hφ) := by
  unfold derivL1
  split_ifs with h
  · rfl
  · exact absurd (IsTest.integrable_deriv hφ) h

theorem dist_derivL1 {φ ψ : ℝ → ℝ} (hφ : IsTest φ) (hψ : IsTest ψ) :
    dist (derivL1 φ) (derivL1 ψ) = ∫ x, |deriv φ x - deriv ψ x| := by
  rw [dist_eq_norm, derivL1_eq hφ, derivL1_eq hψ, ← Integrable.toL1_sub, L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [Integrable.coeFn_toL1
    ((IsTest.integrable_deriv hφ).sub (IsTest.integrable_deriv hψ))] with x hx
  rw [hx, Real.norm_eq_abs, Pi.sub_apply]

theorem abs_distPair_sub_le {φ ψ : ℝ → ℝ} (hφ : IsTest φ) (hψ : IsTest ψ)
    (H : C(EReal, ℝ)) :
    |distPair φ H - distPair ψ H| ≤ ‖H‖ * dist (derivL1 φ) (derivL1 ψ) := by
  rw [dist_derivL1 hφ hψ]
  have hi := (IsTest.integrable_deriv hφ).sub (IsTest.integrable_deriv hψ)
  have : distPair φ H - distPair ψ H = -∫ x : ℝ, H x * (deriv φ - deriv ψ) x := by
    simp only [distPair, Pi.sub_apply, mul_sub]
    rw [integral_sub (integrable_apply_mul H (IsTest.integrable_deriv hφ))
      (integrable_apply_mul H (IsTest.integrable_deriv hψ))]
    ring
  rw [this, abs_neg]
  exact abs_integral_apply_mul_le H hi

/-- A countable family of test functions whose derivatives are `L¹`-dense among derivatives of
test functions. -/
theorem exists_dense_test_family : ∃ Φ : ℕ → ℝ → ℝ, (∀ k, IsTest (Φ k)) ∧
    ∀ φ, IsTest φ → ∀ ε > 0, ∃ k, dist (derivL1 φ) (derivL1 (Φ k)) < ε := by
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (ℝ →₁[volume] ℝ)
  classical
  let Φ : ℕ → ℝ → ℝ := fun k =>
    if h : ∃ ψ, IsTest ψ ∧ dist (derivL1 ψ) (u k.unpair.1) < 1 / ((k.unpair.2 : ℝ) + 1) then
      h.choose else 0
  have h0 : IsTest (0 : ℝ → ℝ) := ⟨contDiff_const, HasCompactSupport.zero⟩
  refine ⟨Φ, fun k => ?_, fun φ hφ ε hε => ?_⟩
  · simp only [Φ]
    split_ifs with h
    · exact h.choose_spec.1
    · exact h0
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨j, hj⟩ := hu.exists_dist_lt (derivL1 φ)
      (show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity)
    have hex : ∃ ψ, IsTest ψ ∧ dist (derivL1 ψ) (u (Nat.pair j m).unpair.1) <
        1 / (((Nat.pair j m).unpair.2 : ℝ) + 1) := by
      rw [Nat.unpair_pair]
      exact ⟨φ, hφ, hj⟩
    refine ⟨Nat.pair j m, ?_⟩
    have hΦ : Φ (Nat.pair j m) = hex.choose := by
      simp only [Φ]
      split_ifs
      rfl
    have h2 : dist (derivL1 hex.choose) (u j) < 1 / ((m : ℝ) + 1) := by
      have := hex.choose_spec.2
      simpa only [Nat.unpair_pair] using this
    rw [hΦ]
    calc dist (derivL1 φ) (derivL1 hex.choose)
        ≤ dist (derivL1 φ) (u j) + dist (derivL1 hex.choose) (u j) := dist_triangle_right _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hj.trans hm) (h2.trans hm)
      _ = ε := add_halves ε

/-- A countable family of test functions separating the points of `C_e`. -/
theorem exists_separating_test_family : ∃ Φ : ℕ → ℝ → ℝ, (∀ k, IsTest (Φ k)) ∧
    ∀ H : C(EReal, ℝ), H ⊥ = 0 → (∀ k, distPair (Φ k) H = 0) → H = 0 := by
  obtain ⟨Φ, hΦ, happrox⟩ := exists_dense_test_family
  refine ⟨Φ, hΦ, fun H hH h0 => (distPair_eq_zero_iff hH).mp fun φ hφ => ?_⟩
  have hle : ∀ ε > 0, |distPair φ H| ≤ ‖H‖ * ε := by
    intro ε hε
    obtain ⟨k, hk⟩ := happrox φ hφ ε hε
    have := abs_distPair_sub_le hφ (hΦ k) H
    rw [h0 k, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left hk.le (norm_nonneg _))
  have habs : |distPair φ H| ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 := hle (ε / (‖H‖ + 1)) (by positivity)
    rw [zero_add]
    refine h1.trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg H]
  exact abs_nonpos_iff.mp habs

/-- The laws of the finite families `(L_{φ_j})_{j<k}` determine a Borel probability measure on
`C_e`. -/
theorem measure_eq_of_distPair (μ₁ μ₂ : Measure Ce) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂]
    (h : ∀ (k : ℕ) (φ : Fin k → ℝ → ℝ), (∀ j, IsTest (φ j)) →
      μ₁.map (fun (f : Ce) j => distPair (φ j) (f : C(EReal, ℝ))) =
        μ₂.map (fun (f : Ce) j => distPair (φ j) (f : C(EReal, ℝ)))) :
    μ₁ = μ₂ := by
  obtain ⟨Φ, hΦ, hsep⟩ := exists_separating_test_family
  let T : Ce → ℕ → ℝ := fun f k => distPair (Φ k) (f : C(EReal, ℝ))
  have hTc : Continuous T := continuous_pi fun k =>
    (distPairCLM (hΦ k)).continuous.comp continuous_subtype_val
  have hTi : Function.Injective T := by
    intro f g hfg
    have hsub : ∀ k, distPair (Φ k) ((f : C(EReal, ℝ)) - g) = 0 := fun k => by
      have := congrFun hfg k
      rw [← distPairCLM_apply (hΦ k), map_sub, distPairCLM_apply, distPairCLM_apply]
      exact sub_eq_zero.mpr this
    have hb : ((f : C(EReal, ℝ)) - g) ⊥ = 0 := by
      rw [ContinuousMap.sub_apply, mem_Ce.mp f.2, mem_Ce.mp g.2, sub_zero]
    exact Subtype.ext (sub_eq_zero.mp (hsep _ hb hsub))
  have hT : MeasurableEmbedding T := hTc.measurableEmbedding hTi
  have hfin : ∀ I : Finset ℕ, (μ₂.map T).map I.restrict = (μ₁.map T).map I.restrict := by
    intro I
    let e : (Fin I.card → ℝ) → (I → ℝ) := fun v i => v (I.equivFin i)
    have he : Measurable e := measurable_pi_iff.mpr fun i => measurable_pi_apply _
    let ψ : Fin I.card → ℝ → ℝ := fun j => Φ (I.equivFin.symm j)
    have hψ : ∀ j, IsTest (ψ j) := fun j => hΦ _
    have hTψ : Continuous fun (f : Ce) j => distPair (ψ j) (f : C(EReal, ℝ)) :=
      continuous_pi fun j => (distPairCLM (hψ j)).continuous.comp continuous_subtype_val
    have hcomp : I.restrict ∘ T = e ∘ fun (f : Ce) j => distPair (ψ j) (f : C(EReal, ℝ)) := by
      funext f i
      simp [T, e, ψ, Finset.restrict]
    rw [Measure.map_map (Finset.measurable_restrict _) hTc.measurable,
      Measure.map_map (Finset.measurable_restrict _) hTc.measurable, hcomp,
      ← Measure.map_map he hTψ.measurable, ← Measure.map_map he hTψ.measurable, h _ ψ hψ]
  have hmapT : μ₁.map T = μ₂.map T :=
    IsProjectiveLimit.unique (P := fun I => (μ₁.map T).map I.restrict) (fun _ => rfl) hfin
  rw [← hT.comap_map μ₁, ← hT.comap_map μ₂, hmapT]
end QuantileProcess.IntegratedQuantile
