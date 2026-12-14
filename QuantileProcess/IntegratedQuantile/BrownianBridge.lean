/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.QuantileL1.BridgeExists
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.MeasureTheory.Function.Floor
import QuantileProcess.Core.Spaces.Defs

/-!
# Brownian bridges with almost surely continuous paths, and their weighted integrals

* Second moments of weighted integrals `∫ w(x) g(x) dx` of a random field `g` with bounded second
  moments: mean, second moment and variance (`variance_wint`).
* `IsBrownianBridgeAE B P'`: a standard Brownian bridge on `[0, 1]` (Karatzas and Shreve 1991,
  Def. 5.6.12, p. 360, with `a = b = 0`, `T = 1`): a centered Gaussian process indexed by
  `[0, 1]` with covariance `κ(s, t) = s ∧ t - st` (`covKernel`) and almost surely continuous
  paths. Every Brownian bridge in the sense of `QuantileL1.IsBrownianBridge` (continuous paths
  on `[0, 1]` for every sample point) is one (`IsBrownianBridge.isBrownianBridgeAE`), so one
  exists given Brownian motion (`exists_isBrownianBridgeAE`).
* `bridgeF B F x = 𝔹(F(x))`.
* `IsBrownianBridgeAE.map_wint`: for an integrable weight `ψ` and a measurable time change
  `a : ℝ → [0, 1]`, `∫ ψ(x) 𝔹(a(x)) dx` is `N(0, ∫∫ ψ(x) ψ(y) κ(a(x), a(y)) dx dy)`.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped NNReal

/-! ### Second moments of weighted integrals of random fields

For a jointly measurable field `g : ℝ → Ω → ℝ` with `E g(x)² ≤ M` and an integrable weight `w`,
`Y = ∫ w(x) g(x) dx` is square integrable, `E Y = ∫ w(x) E g(x) dx`,
`E Y² = ∫∫ w(x) w(y) E[g(x) g(y)] dx dy` and `Var Y = ∫∫ w(x) w(y) Cov(g(x), g(y)) dx dy`. -/

section Kernel

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {g : ℝ → Ω → ℝ} {w : ℝ → ℝ} {M : ℝ}

omit [IsProbabilityMeasure μ] in
/-- `E|ab| ≤ (E a² + E b²) / 2`. -/
theorem integral_abs_mul_le_half {a b : Ω → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    ∫ ω, |a ω * b ω| ∂μ ≤ (∫ ω, a ω ^ 2 ∂μ + ∫ ω, b ω ^ 2 ∂μ) / 2 := by
  have hai := ha.integrable_sq
  have hbi := hb.integrable_sq
  rw [← integral_add hai hbi, ← integral_div]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    ((hai.add hbi).div_const 2) (Eventually.of_forall fun ω => ?_)
  have h1 := two_mul_le_add_sq |a ω| |b ω|
  rw [sq_abs, sq_abs] at h1
  show |a ω * b ω| ≤ (a ω ^ 2 + b ω ^ 2) / 2
  rw [abs_mul]
  linarith

/-- `E|a| ≤ (1 + E a²) / 2`. -/
theorem integral_abs_le_half {a : Ω → ℝ} (ha : MemLp a 2 μ) :
    ∫ ω, |a ω| ∂μ ≤ (1 + ∫ ω, a ω ^ 2 ∂μ) / 2 := by
  have hai := ha.integrable_sq
  have : ∫ ω, (1 + a ω ^ 2) / 2 ∂μ = (1 + ∫ ω, a ω ^ 2 ∂μ) / 2 := by
    rw [integral_div, integral_add (integrable_const (1 : ℝ)) hai]; simp
  rw [← this]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    (((integrable_const 1).add hai).div_const 2) (Eventually.of_forall fun ω => ?_)
  have h1 := two_mul_le_add_sq |a ω| 1
  rw [sq_abs] at h1
  simp only
  nlinarith

omit [IsProbabilityMeasure μ] in
theorem integrable_mul_of_memLp_two {a b : Ω → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    Integrable (fun ω => a ω * b ω) μ := by
  refine Integrable.mono' (((ha.integrable_sq).add hb.integrable_sq).div_const 2)
    (ha.aestronglyMeasurable.mul hb.aestronglyMeasurable) (Eventually.of_forall fun ω => ?_)
  have h1 := two_mul_le_add_sq |a ω| |b ω|
  rw [sq_abs, sq_abs] at h1
  show ‖a ω * b ω‖ ≤ (a ω ^ 2 + b ω ^ 2) / 2
  rw [Real.norm_eq_abs, abs_mul]
  linarith

omit [IsProbabilityMeasure μ] in
theorem aestronglyMeasurable_wint (hg : Measurable (Function.uncurry g))
    (hwm : Measurable w) : AEStronglyMeasurable (fun ω => ∫ x, w x * g x ω) μ :=
  (((hwm.comp measurable_fst).mul hg).stronglyMeasurable.integral_prod_left'
    (μ := volume)).aestronglyMeasurable

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
/-- `(∫ w g)² = ∫∫ w(x) g(x) w(y) g(y)`, pointwise. -/
theorem wint_sq (ω : Ω) :
    (∫ x, w x * g x ω) ^ 2 =
      ∫ z, w z.1 * g z.1 ω * (w z.2 * g z.2 ω) ∂(volume.prod volume) := by
  rw [sq, integral_prod_mul (fun x => w x * g x ω) (fun x => w x * g x ω)]

variable (hg : Measurable (Function.uncurry g)) (hg2 : ∀ x, MemLp (g x) 2 μ)
  (hgM : ∀ x, ∫ ω, g x ω ^ 2 ∂μ ≤ M) (hwm : Measurable w) (hw : Integrable w)
include hg hg2 hgM hwm hw

theorem integrable_wfield :
    Integrable (fun p : ℝ × Ω => w p.1 * g p.1 p.2) (volume.prod μ) := by
  have hm : Measurable (fun p : ℝ × Ω => w p.1 * g p.1 p.2) :=
    (hwm.comp measurable_fst).mul hg
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun x => ((hg2 x).integrable one_le_two).const_mul (w x), ?_⟩
  refine Integrable.mono' (hw.norm.mul_const ((1 + M) / 2))
    (hm.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have he : ∫ ω, ‖w x * g x ω‖ ∂μ = |w x| * ∫ ω, |g x ω| ∂μ := by
    simp_rw [norm_mul, Real.norm_eq_abs]; exact integral_const_mul _ _
  show ‖∫ ω, ‖w x * g x ω‖ ∂μ‖ ≤ ‖w x‖ * ((1 + M) / 2)
  rw [he, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _))]
  exact mul_le_mul_of_nonneg_left (by linarith [integral_abs_le_half (hg2 x), hgM x])
    (abs_nonneg _)

theorem integrable_wfield2 :
    Integrable (fun p : (ℝ × ℝ) × Ω => w p.1.1 * g p.1.1 p.2 * (w p.1.2 * g p.1.2 p.2))
      ((volume.prod volume).prod μ) := by
  have h1 : Measurable (fun p : (ℝ × ℝ) × Ω => g p.1.1 p.2) :=
    hg.comp (measurable_fst.fst.prodMk measurable_snd)
  have h2 : Measurable (fun p : (ℝ × ℝ) × Ω => g p.1.2 p.2) :=
    hg.comp (measurable_fst.snd.prodMk measurable_snd)
  have hm : Measurable
      (fun p : (ℝ × ℝ) × Ω => w p.1.1 * g p.1.1 p.2 * (w p.1.2 * g p.1.2 p.2)) :=
    ((hwm.comp measurable_fst.fst).mul h1).mul ((hwm.comp measurable_fst.snd).mul h2)
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun z => ?_, ?_⟩
  · have := (integrable_mul_of_memLp_two (hg2 z.1) (hg2 z.2)).const_mul (w z.1 * w z.2)
    refine this.congr (Eventually.of_forall fun ω => ?_)
    beta_reduce; ring
  refine Integrable.mono' ((hw.norm.mul_prod hw.norm).mul_const M)
    (hm.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  have he : ∫ ω, ‖w z.1 * g z.1 ω * (w z.2 * g z.2 ω)‖ ∂μ =
      (|w z.1| * |w z.2|) * ∫ ω, |g z.1 ω * g z.2 ω| ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    beta_reduce
    simp only [Real.norm_eq_abs, abs_mul]; ring
  show ‖∫ ω, ‖w z.1 * g z.1 ω * (w z.2 * g z.2 ω)‖ ∂μ‖ ≤ ‖w z.1‖ * ‖w z.2‖ * M
  rw [he, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ => abs_nonneg _))]
  exact mul_le_mul_of_nonneg_left
    (by linarith [integral_abs_mul_le_half (hg2 z.1) (hg2 z.2), hgM z.1, hgM z.2])
    (by positivity)

theorem memLp_wint : MemLp (fun ω => ∫ x, w x * g x ω) 2 μ := by
  rw [memLp_two_iff_integrable_sq (aestronglyMeasurable_wint hg hwm)]
  simp_rw [wint_sq]
  exact (integrable_wfield2 hg hg2 hgM hwm hw).integral_prod_right

/-- `E ∫ w g = ∫ w E g`. -/
theorem integral_wint :
    ∫ ω, (∫ x, w x * g x ω) ∂μ = ∫ x, w x * ∫ ω, g x ω ∂μ := by
  rw [← integral_integral_swap (integrable_wfield hg hg2 hgM hwm hw)]
  simp_rw [integral_const_mul]

/-- `E (∫ w g)² = ∫∫ w(x) w(y) E[g(x) g(y)]`. -/
theorem integral_wint_sq :
    ∫ ω, (∫ x, w x * g x ω) ^ 2 ∂μ =
      ∫ z, w z.1 * w z.2 * ∫ ω, g z.1 ω * g z.2 ω ∂μ ∂(volume.prod volume) := by
  simp_rw [wint_sq]
  rw [← integral_integral_swap (integrable_wfield2 hg hg2 hgM hwm hw)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  beta_reduce; ring

/-- **Variance of a weighted integral of a random field**:
`Var(∫ w g) = ∫∫ w(x) w(y) Cov(g(x), g(y)) dx dy`. -/
theorem variance_wint :
    Var[fun ω => ∫ x, w x * g x ω; μ] =
      ∫ z, w z.1 * w z.2 * cov[g z.1, g z.2; μ] ∂(volume.prod volume) := by
  have hY := memLp_wint hg hg2 hgM hwm hw
  rw [variance_eq_sub hY]
  simp only [Pi.pow_apply]
  have hE : Measurable (fun x => ∫ ω, g x ω ∂μ) :=
    (hg.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hEb : ∀ x, |∫ ω, g x ω ∂μ| ≤ (1 + M) / 2 := fun x =>
    (abs_integral_le_integral_abs).trans (by linarith [integral_abs_le_half (hg2 x), hgM x])
  have hwE : Integrable (fun x => w x * ∫ ω, g x ω ∂μ) := by
    refine Integrable.mono' (hw.norm.mul_const ((1 + M) / 2))
      (hwm.mul hE).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hEb x) (abs_nonneg _)
  have hcov : ∀ z : ℝ × ℝ, w z.1 * w z.2 * cov[g z.1, g z.2; μ] =
      w z.1 * w z.2 * ∫ ω, g z.1 ω * g z.2 ω ∂μ -
        (w z.1 * ∫ ω, g z.1 ω ∂μ) * (w z.2 * ∫ ω, g z.2 ω ∂μ) := by
    intro z
    rw [covariance_eq_sub (hg2 z.1) (hg2 z.2)]
    simp only [Pi.mul_apply]; ring
  simp_rw [hcov]
  have hI2 : Integrable (fun z : ℝ × ℝ => w z.1 * w z.2 * ∫ ω, g z.1 ω * g z.2 ω ∂μ)
      (volume.prod volume) := by
    have := (integrable_wfield2 hg hg2 hgM hwm hw).integral_prod_left
    refine this.congr (Eventually.of_forall fun z => ?_)
    simp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    beta_reduce; ring
  rw [integral_sub hI2 (hwE.mul_prod hwE),
    integral_prod_mul (fun x => w x * ∫ ω, g x ω ∂μ) (fun x => w x * ∫ ω, g x ω ∂μ),
    ← integral_wint_sq hg hg2 hgM hwm hw, ← integral_wint hg hg2 hgM hwm hw]
  ring

end Kernel

/-- The grid point `i / (n + 1)`, read in `[0, 1]`. -/
noncomputable def bridgeGrid (n i : ℕ) : unitInterval :=
  projIcc 0 1 zero_le_one ((i : ℝ) / ((n : ℝ) + 1))

/-- The index `⌈(n + 1) t⌉` of the grid point just above `t`. -/
noncomputable def bridgeGridIdx (n : ℕ) (t : unitInterval) : ℕ := ⌈((n : ℝ) + 1) * t⌉₊

theorem bridgeGridIdx_le (n : ℕ) (t : unitInterval) : bridgeGridIdx n t ≤ n + 1 := by
  unfold bridgeGridIdx
  rw [Nat.ceil_le]
  push_cast
  nlinarith [t.2.2, (n.cast_nonneg : (0 : ℝ) ≤ n)]

theorem measurable_bridgeGridIdx (n : ℕ) : Measurable (bridgeGridIdx n) :=
  Measurable.nat_ceil (f := fun t : unitInterval => ((n : ℝ) + 1) * t) (by fun_prop)

theorem tendsto_bridgeGrid (t : unitInterval) :
    Tendsto (fun n => bridgeGrid n (bridgeGridIdx n t)) atTop (𝓝 t) := by
  rw [tendsto_subtype_rng]
  have hn : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have hlo : ∀ n : ℕ, (t : ℝ) ≤ ((bridgeGridIdx n t : ℕ) : ℝ) / ((n : ℝ) + 1) := fun n => by
    rw [le_div_iff₀ (hn n), mul_comm]; exact Nat.le_ceil _
  have hhi : ∀ n : ℕ, ((bridgeGridIdx n t : ℕ) : ℝ) / ((n : ℝ) + 1) ≤ t + 1 / ((n : ℝ) + 1) := by
    intro n
    rw [div_le_iff₀ (hn n), add_mul, one_div_mul_cancel (hn n).ne', mul_comm]
    exact (Nat.ceil_lt_add_one (mul_nonneg (hn n).le t.2.1)).le
  have hup : Tendsto (fun n : ℕ => (t : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (t : ℝ)) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (t : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun n => ?_)
    (fun n => ?_)
  · simp only [bridgeGrid, coe_projIcc]
    exact (le_min t.2.2 (hlo n)).trans (le_max_right _ _)
  · simp only [bridgeGrid, coe_projIcc]
    have h0 : (0 : ℝ) ≤ ((bridgeGridIdx n t : ℕ) : ℝ) / ((n : ℝ) + 1) := (t.2.1).trans (hlo n)
    exact (max_le h0 ((min_le_right _ _).trans le_rfl)).trans (hhi n) |>.trans' le_rfl

/-- A standard Brownian bridge on `[0, 1]` with almost surely continuous paths: a centred Gaussian
process indexed by `[0, 1]` with covariance `s ∧ t - st` whose paths are continuous almost surely.
The tie-down `B(0) = B(1) = 0` holds almost surely (both have variance `0`) but is not required
pathwise. This is weaker than `QuantileL1.IsBrownianBridge` (indexed by `ℝ`, continuous paths on
`[0, 1]` and the tie-down for every outcome), which converts to it by
`QuantileL1.IsBrownianBridge.isBrownianBridgeAE`. -/
structure IsBrownianBridgeAE {Ω' : Type} [MeasurableSpace Ω'] (B : unitInterval → Ω' → ℝ)
    (P' : Measure Ω') : Prop where
  prob : IsProbabilityMeasure P'
  meas : ∀ t, Measurable (B t)
  gauss : IsGaussianProcess B P'
  mean : ∀ t, ∫ ω, B t ω ∂P' = 0
  cov : ∀ s t, cov[B s, B t; P'] = min (s : ℝ) t - s * t
  cont : ∀ᵐ ω ∂P', Continuous fun t => B t ω

/-- A Brownian bridge with continuous paths on `[0, 1]`, restricted to `[0, 1]`, is a Brownian
bridge with almost surely continuous paths. -/
theorem _root_.QuantileProcess.QuantileL1.IsBrownianBridge.isBrownianBridgeAE {Ω' : Type}
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {B : ℝ → Ω' → ℝ}
    (hB : QuantileL1.IsBrownianBridge B P') :
    IsBrownianBridgeAE (fun t : unitInterval => B t) P' where
  prob := inferInstance
  meas t := hB.measurable t
  gauss := hB.gaussian
  mean t := hB.integral_eq_zero t t.2
  cov s t := by
    rw [covariance_eq_sub (hB.memLp_two s.2) (hB.memLp_two t.2)]
    simp only [Pi.mul_apply]
    rw [hB.integral_mul s s.2 t t.2, hB.integral_eq_zero s s.2]
    ring
  cont := ae_of_all _ fun ω => (hB.continuousOn ω).domRestrict

/-- A Brownian bridge exists. -/
theorem exists_isBrownianBridgeAE :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (B : unitInterval → Ω' → ℝ),
      IsBrownianBridgeAE B P' := by
  obtain ⟨Ω, mΩ, P, hP, B, hB⟩ := QuantileL1.exists_isBrownianBridge
  exact ⟨Ω, mΩ, P, _, hB.isBrownianBridgeAE⟩

/-- `𝔹(F(x))`, with `F(x)` read in `[0, 1]`. -/
noncomputable def bridgeF {Ω' : Type} (B : unitInterval → Ω' → ℝ) (F : ℝ → ℝ) (x : ℝ)
    (ω : Ω') : ℝ :=
  B (projIcc 0 1 zero_le_one (F x)) ω

/-! ### Weighted integrals of a Brownian bridge are Gaussian -/

section BridgeGauss

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} {B : unitInterval → Ω' → ℝ}

theorem IsBrownianBridgeAE.memLp_two (hB : IsBrownianBridgeAE B P') (t : unitInterval) : MemLp (B t) 2 P' :=
  (hB.gauss.hasGaussianLaw_eval t).memLp_two

theorem IsBrownianBridgeAE.integral_sq_le (hB : IsBrownianBridgeAE B P') (t : unitInterval) :
    ∫ ω, B t ω ^ 2 ∂P' ≤ 1 := by
  have := hB.prob
  have h := variance_eq_sub (IsBrownianBridgeAE.memLp_two hB t)
  rw [← covariance_self (IsBrownianBridgeAE.memLp_two hB t).aemeasurable, hB.cov, hB.mean] at h
  simp only [Pi.pow_apply] at h
  have := t.2.1; have := t.2.2
  nlinarith [min_self (t : ℝ)]

/-- For a weight `ψ` and a time change `a` with `(x, ω) ↦ 𝔹(a(x))` jointly measurable, the
integral `∫ ψ(x) 𝔹(a(x)) dx` has mean `0` and variance `∫∫ ψ(x) ψ(y) K(a(x), a(y))`. -/
theorem IsBrownianBridgeAE.wint_moments (hB : IsBrownianBridgeAE B P') {ψ : ℝ → ℝ} (hψm : Measurable ψ)
    (hψ : Integrable ψ) {a : ℝ → unitInterval}
    (hm : Measurable (Function.uncurry fun x ω => B (a x) ω)) :
    ∫ ω, (∫ x, ψ x * B (a x) ω) ∂P' = 0 ∧
      Var[fun ω => ∫ x, ψ x * B (a x) ω; P'] =
        ∫ z, ψ z.1 * ψ z.2 * covKernel (a z.1) (a z.2) ∂(volume.prod volume) := by
  have := hB.prob
  have h2 : ∀ x, MemLp ((fun x ω => B (a x) ω) x) 2 P' := fun x => IsBrownianBridgeAE.memLp_two hB (a x)
  have hM : ∀ x, ∫ ω, (fun x ω => B (a x) ω) x ω ^ 2 ∂P' ≤ 1 := fun x => IsBrownianBridgeAE.integral_sq_le hB _
  refine ⟨?_, ?_⟩
  · rw [integral_wint hm h2 hM hψm hψ]
    simp [hB.mean]
  · rw [variance_wint hm h2 hM hψm hψ]
    simp_rw [hB.cov]
    rfl

theorem IsBrownianBridgeAE.measurable_grid (hB : IsBrownianBridgeAE B P') {a : ℝ → unitInterval}
    (ha : Measurable a) (n : ℕ) :
    Measurable (Function.uncurry fun x ω => B (bridgeGrid n (bridgeGridIdx n (a x))) ω) := by
  have h1 : Measurable (fun q : ℕ × Ω' => B (bridgeGrid n q.1) q.2) := by
    refine measurable_from_prod_countable_right (fun i => ?_)
    simp only
    exact hB.meas (bridgeGrid n i)
  have h2 : Measurable (fun p : ℝ × Ω' => (bridgeGridIdx n (a p.1), p.2)) := by
    refine Measurable.prodMk ?_ measurable_snd
    exact (measurable_bridgeGridIdx n).comp (ha.comp measurable_fst)
  have h3 := h1.comp h2
  simp only [Function.comp_def] at h3
  exact h3

omit [MeasurableSpace Ω'] in
/-- The discretized integral is a finite linear combination of values of `𝔹`. -/
theorem bridge_grid_sum {ψ : ℝ → ℝ} (hψ : Integrable ψ) {a : ℝ → unitInterval}
    (ha : Measurable a) (n : ℕ) (ω : Ω') :
    ∫ x, ψ x * B (bridgeGrid n (bridgeGridIdx n (a x))) ω =
      ∑ i ∈ Finset.range (n + 2),
        (∫ x, ψ x * (if bridgeGridIdx n (a x) = i then 1 else 0)) * B (bridgeGrid n i) ω := by
  have hpt : ∀ x, ψ x * B (bridgeGrid n (bridgeGridIdx n (a x))) ω =
      ∑ i ∈ Finset.range (n + 2),
        ψ x * (if bridgeGridIdx n (a x) = i then 1 else 0) * B (bridgeGrid n i) ω := by
    intro x
    have hmem : bridgeGridIdx n (a x) ∈ Finset.range (n + 2) :=
      Finset.mem_range.2 (Nat.lt_succ_of_le (bridgeGridIdx_le n (a x)))
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq (Finset.range (n + 2)) (bridgeGridIdx n (a x)),
      ite_eq_left_iff.2 (fun h => absurd hmem h)]
  have hint : ∀ i, Integrable (fun x => ψ x * (if bridgeGridIdx n (a x) = i then 1 else 0)) := by
    intro i
    refine Integrable.mono' hψ.norm ?_ (Eventually.of_forall fun x => ?_)
    · refine hψ.aestronglyMeasurable.mul (Measurable.aestronglyMeasurable ?_)
      exact Measurable.ite ((measurableSet_singleton i).preimage
        ((measurable_bridgeGridIdx n).comp ha)) measurable_const measurable_const
    · split_ifs <;> simp
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ => (hint i).mul_const _]
  simp_rw [integral_mul_const]

theorem IsBrownianBridgeAE.hasGaussianLaw_grid (hB : IsBrownianBridgeAE B P') {ψ : ℝ → ℝ}
    (hψ : Integrable ψ) {a : ℝ → unitInterval} (ha : Measurable a) (n : ℕ) :
    HasGaussianLaw (fun ω => ∫ x, ψ x * B (bridgeGrid n (bridgeGridIdx n (a x))) ω) P' := by
  simp_rw [bridge_grid_sum hψ ha n]
  have := ((hB.gauss.comp_right (bridgeGrid n)).smul
    (fun i => ∫ x, ψ x * (if bridgeGridIdx n (a x) = i then 1 else 0))).hasGaussianLaw_fun_sum
    (I := Finset.range (n + 2))
  simpa only [Function.comp_apply, smul_eq_mul] using this

/-- **Weighted integrals of a Brownian bridge are Gaussian**: for an integrable weight `ψ` and a
measurable time change `a : ℝ → [0, 1]`, `∫ ψ(x) 𝔹(a(x)) dx` is a.e. measurable and
`N(0, ∫∫ ψ(x) ψ(y) K(a(x), a(y)) dx dy)`, `K(s, t) = s ∧ t - st`. -/
theorem IsBrownianBridgeAE.map_wint (hB : IsBrownianBridgeAE B P') {ψ : ℝ → ℝ} (hψm : Measurable ψ)
    (hψ : Integrable ψ) {a : ℝ → unitInterval} (ha : Measurable a) :
    AEMeasurable (fun ω => ∫ x, ψ x * B (a x) ω) P' ∧
      P'.map (fun ω => ∫ x, ψ x * B (a x) ω) =
        gaussianReal 0
          (∫ z, ψ z.1 * ψ z.2 * covKernel (a z.1) (a z.2) ∂(volume.prod volume)).toNNReal := by
  have := hB.prob
  set Y : Ω' → ℝ := fun ω => ∫ x, ψ x * B (a x) ω
  set Yn : ℕ → Ω' → ℝ := fun n ω => ∫ x, ψ x * B (bridgeGrid n (bridgeGridIdx n (a x))) ω
  set an : ℕ → ℝ → unitInterval := fun n x => bridgeGrid n (bridgeGridIdx n (a x))
  have han : ∀ n, Measurable (an n) := fun n =>
    (measurable_from_nat (f := bridgeGrid n)).comp ((measurable_bridgeGridIdx n).comp ha)
  -- pathwise convergence
  have hlim : ∀ᵐ ω ∂P', Tendsto (fun n => Yn n ω) atTop (𝓝 (Y ω)) := by
    filter_upwards [hB.cont] with ω hc
    obtain ⟨C, hC⟩ := (isCompact_univ (X := unitInterval)).exists_bound_of_continuousOn
      hc.continuousOn
    refine tendsto_integral_of_dominated_convergence (fun x => ‖ψ x‖ * C) (fun n => ?_)
      (hψ.norm.mul_const C) (fun n => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · exact hψ.aestronglyMeasurable.mul
        ((hc.measurable.comp (han n)).aestronglyMeasurable)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC _ (mem_univ _)) (norm_nonneg _)
    · exact (((hc.tendsto (a x)).comp (tendsto_bridgeGrid (a x))).const_mul (ψ x))
  have hYn_meas : ∀ n, AEMeasurable (Yn n) P' := fun n =>
    (aestronglyMeasurable_wint (IsBrownianBridgeAE.measurable_grid hB ha n) hψm).aemeasurable
  have hY : AEMeasurable Y P' := aemeasurable_of_tendsto_metrizable_ae' hYn_meas hlim
  refine ⟨hY, ?_⟩
  -- variances
  set v : ℕ → ℝ := fun n =>
    ∫ z, ψ z.1 * ψ z.2 * covKernel (an n z.1) (an n z.2) ∂(volume.prod volume)
  set v0 : ℝ := ∫ z, ψ z.1 * ψ z.2 * covKernel (a z.1) (a z.2) ∂(volume.prod volume)
  have hv : Tendsto v atTop (𝓝 v0) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖ψ z.1 * ψ z.2‖) (fun n => ?_)
      (hψ.mul_prod hψ).norm (fun n => Eventually.of_forall fun z => ?_)
      (Eventually.of_forall fun z => ?_)
    · refine Measurable.aestronglyMeasurable ?_
      exact ((hψm.comp measurable_fst).mul (hψm.comp measurable_snd)).mul
        (continuous_covKernel.measurable.comp
          ((measurable_subtype_coe.comp ((han n).comp measurable_fst)).prodMk
            (measurable_subtype_coe.comp ((han n).comp measurable_snd))))
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (by
        rw [Real.norm_eq_abs]; exact abs_covKernel_le _ _)).trans le_rfl
    · refine Tendsto.const_mul _ ?_
      have h1 := (continuous_subtype_val.tendsto _).comp (tendsto_bridgeGrid (a z.1))
      have h2 := (continuous_subtype_val.tendsto _).comp (tendsto_bridgeGrid (a z.2))
      exact (continuous_covKernel.tendsto _).comp (h1.prodMk_nhds h2)
  -- laws of the discretizations
  have hlaw : ∀ n, P'.map (Yn n) = gaussianReal 0 (v n).toNNReal := by
    intro n
    have hmom := IsBrownianBridgeAE.wint_moments hB hψm hψ (IsBrownianBridgeAE.measurable_grid hB ha n)
    rw [(IsBrownianBridgeAE.hasGaussianLaw_grid hB hψ ha n).map_eq_gaussianReal, hmom.1, hmom.2]
  -- characteristic functions
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have hcf : Tendsto (fun n => charFun (P'.map (Yn n)) t) atTop
      (𝓝 (charFun (P'.map Y) t)) := by
    simp_rw [charFun_apply_real]
    rw [integral_map hY (by fun_prop)]
    simp_rw [fun n => integral_map (hYn_meas n)
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ => Complex.exp (t * x * Complex.I))
        (P'.map (Yn n)))]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_)
      (integrable_const 1) (fun n => Eventually.of_forall fun ω => ?_) ?_
    · exact (by fun_prop : Continuous fun x : ℝ => Complex.exp (t * x * Complex.I))
        |>.comp_aestronglyMeasurable (hYn_meas n).aestronglyMeasurable
    · rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [hlim] with ω hω
      exact ((by fun_prop : Continuous fun x : ℝ => Complex.exp (t * x * Complex.I)).tendsto
        _).comp hω
  have hcf2 : Tendsto (fun n => charFun (P'.map (Yn n)) t) atTop
      (𝓝 (charFun (gaussianReal 0 v0.toNNReal) t)) := by
    simp_rw [hlaw, charFun_gaussianReal]
    have hc : Continuous fun r : ℝ =>
        Complex.exp (t * ((0 : ℝ) : ℂ) * Complex.I - ((r.toNNReal : ℝ) : ℂ) * t ^ 2 / 2) := by
      fun_prop
    exact (hc.tendsto v0).comp hv
  exact tendsto_nhds_unique hcf hcf2

end BridgeGauss

end QuantileProcess.IntegratedQuantile
