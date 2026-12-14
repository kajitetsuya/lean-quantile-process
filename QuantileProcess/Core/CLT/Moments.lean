/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Moments under convergence in distribution, and Gaussian moments

General tools for moment bounds and limits.

* Convergence of moments: `le_liminf_lintegral_of_tendstoInDistribution` (lower
  semicontinuity of `E f(Yₙ)` under convergence in distribution), `tendsto_of_add_le_of_le_liminf`
  and `tendsto_lintegral_of_tendstoInDistribution_of_add_le` (van der Vaart and Wellner (2023),
  Theorem 1.11.3 (ii), p. 68, in the form used here).
* `lintegral_le_add_mul_measure_lt`: `E Z ≤ a + (E Z²)^{1/2} P(Z > a)^{1/2}` (a Paley–Zygmund-type
  bound).
* Gaussian moments: `lintegral_ofReal_abs_gaussianReal` and its `ne_zero`/`ne_top` companions,
  `lintegral_ofReal_sq_gaussianReal`, `lintegral_ofReal_sq_eval_multivariateGaussian`.
* `lintegral_ofReal_sq_normSum_le`: `E (n^{-1/2} (∑_{k < n} ξ_k − n E ξ))² ≤ Var ξ`.
-/

namespace QuantileProcess.Core

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Convergence of moments under convergence in distribution -/

section MomentConvergence

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [HasOuterApproxClosed E] {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {Y : ℕ → Ω → E} {Y' : Ω' → E}

/-- **Lower semicontinuity of moments under convergence in distribution**: if `Yₙ ⇝ Y'` and
`f ≥ 0` is continuous, then `E f(Y') ≤ liminf_n E f(Yₙ)` (in `[0, ∞]`). This is the
truncation step in the proof of Theorem 1.11.3 of van der Vaart and Wellner (2023), p. 68,
obtained here from the portmanteau theorem. -/
theorem le_liminf_lintegral_of_tendstoInDistribution
    (h : TendstoInDistribution Y atTop Y' (fun _ => P) P') {f : E → ℝ} (hf : Continuous f)
    (hf0 : 0 ≤ f) :
    ∫⁻ ω, ENNReal.ofReal (f (Y' ω)) ∂P' ≤
      liminf (fun n => ∫⁻ ω, ENNReal.ofReal (f (Y n ω)) ∂P) atTop := by
  have hm : Measurable fun x => ENNReal.ofReal (f x) := hf.measurable.ennreal_ofReal
  have key := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ := P'.map Y') (μs := fun n => P.map (Y n)) hf hf0 fun G hG =>
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto hG
  rw [lintegral_map' hm.aemeasurable h.aemeasurable_limit] at key
  simpa only [lintegral_map' hm.aemeasurable (h.forall_aemeasurable _)] using key

/-- A sequence `aₙ` in `[0, ∞]` converges to `A` when `aₙ + bₙ ≤ A + B` with `B < ∞`,
`A ≤ liminf aₙ` and `B ≤ liminf bₙ`. -/
theorem tendsto_of_add_le_of_le_liminf {a b : ℕ → ℝ≥0∞} {A B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hab : ∀ n, a n + b n ≤ A + B) (ha : A ≤ liminf a atTop) (hb : B ≤ liminf b atTop) :
    Tendsto a atTop (𝓝 A) := by
  refine tendsto_of_le_liminf_of_limsup_le ha ?_
  rcases eq_or_ne A ⊤ with hA | hA
  · rw [hA]
    exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  refine limsup_le_of_le (by isBoundedDefault) ?_
  have hev : ∀ᶠ n in atTop, B ≤ b n + ε := by
    rcases eq_or_ne B 0 with h0 | h0
    · exact Eventually.of_forall fun n => by rw [h0]; exact zero_le
    · filter_upwards [eventually_lt_of_lt_liminf ((ENNReal.sub_lt_self hB h0
        (ENNReal.coe_pos.2 hε).ne').trans_le hb)] with n hn
      exact tsub_le_iff_right.1 hn.le
  filter_upwards [hev] with n hn
  have hbn : b n ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hA, hB⟩) (le_add_self.trans (hab n))
  refine ENNReal.le_of_add_le_add_right hbn ?_
  calc a n + b n ≤ A + B := hab n
    _ ≤ A + (b n + ε) := add_le_add le_rfl hn
    _ = A + ε + b n := by ring

/-- **Convergence of moments** (van der Vaart and Wellner (2023), Theorem 1.11.3 (ii), p. 68, in
the form used here): if `Yₙ ⇝ Y'`, `f, g ≥ 0` are continuous, `E g(Y') < ∞` and
`E f(Yₙ) + E g(Yₙ) ≤ E f(Y') + E g(Y')` for every `n`, then `E f(Yₙ) → E f(Y')`. Both
`liminf` bounds come from `le_liminf_lintegral_of_tendstoInDistribution`. -/
theorem tendsto_lintegral_of_tendstoInDistribution_of_add_le
    (h : TendstoInDistribution Y atTop Y' (fun _ => P) P') {f g : E → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hf0 : 0 ≤ f) (hg0 : 0 ≤ g)
    (hfin : ∫⁻ ω, ENNReal.ofReal (g (Y' ω)) ∂P' ≠ ⊤)
    (hle : ∀ n, ∫⁻ ω, ENNReal.ofReal (f (Y n ω)) ∂P + ∫⁻ ω, ENNReal.ofReal (g (Y n ω)) ∂P ≤
      ∫⁻ ω, ENNReal.ofReal (f (Y' ω)) ∂P' + ∫⁻ ω, ENNReal.ofReal (g (Y' ω)) ∂P') :
    Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (f (Y n ω)) ∂P) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (f (Y' ω)) ∂P')) :=
  tendsto_of_add_le_of_le_liminf hfin hle (le_liminf_lintegral_of_tendstoInDistribution h hf hf0)
    (le_liminf_lintegral_of_tendstoInDistribution h hg hg0)

end MomentConvergence

/-! ### A Paley–Zygmund-type bound -/

section PaleyZygmund

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **A Paley–Zygmund-type bound**: for `Z ≥ 0` and `a ∈ [0, ∞]`,
`E Z ≤ a + (E Z²)^{1/2} P(Z > a)^{1/2}` (split at `a` and apply Cauchy–Schwarz). -/
theorem lintegral_le_add_mul_measure_lt {Z : Ω → ℝ≥0∞} (hZ : Measurable Z) (a : ℝ≥0∞) :
    ∫⁻ ω, Z ω ∂P ≤
      a + (∫⁻ ω, Z ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) * P {ω | a < Z ω} ^ (1 / 2 : ℝ) := by
  set S := {ω | a < Z ω}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hZ
  have hpt : ∀ ω, Z ω ≤ a + (Z * S.indicator (1 : Ω → ℝ≥0∞)) ω := fun ω => by
    by_cases h : a < Z ω
    · simp [S, h]
    · simpa [Set.indicator_of_notMem (show ω ∉ S from h)] using h
  have hI : ∫⁻ ω, (S.indicator (1 : Ω → ℝ≥0∞) ω) ^ (2 : ℝ) ∂P = P S := by
    rw [← lintegral_indicator_one hS]
    refine lintegral_congr fun ω => ?_
    by_cases h : ω ∈ S
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  calc ∫⁻ ω, Z ω ∂P ≤ ∫⁻ ω, (a + (Z * S.indicator (1 : Ω → ℝ≥0∞)) ω) ∂P := lintegral_mono hpt
    _ = a + ∫⁻ ω, (Z * S.indicator (1 : Ω → ℝ≥0∞)) ω ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ a + (∫⁻ ω, Z ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) *
          (∫⁻ ω, (S.indicator (1 : Ω → ℝ≥0∞) ω) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) :=
        add_le_add le_rfl (ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two
          hZ.aemeasurable (aemeasurable_one.indicator hS))
    _ = _ := by rw [hI]

end PaleyZygmund

/-! ### Moments of Gaussian laws -/

section Gaussian

/-- `E|N(0, 1)| > 0`. -/
theorem lintegral_ofReal_abs_gaussianReal_ne_zero :
    ∫⁻ x, ENNReal.ofReal |x| ∂(gaussianReal 0 1) ≠ 0 := by
  intro h
  rw [lintegral_eq_zero_iff (show Measurable fun x : ℝ => ENNReal.ofReal |x| from
    continuous_abs.measurable.ennreal_ofReal)] at h
  have h1 : gaussianReal 0 1 {x : ℝ | x ≠ 0} = 0 := by
    rw [← ae_iff]
    filter_upwards [h] with x hx
    simpa using hx
  have h2 : gaussianReal 0 1 ({0} : Set ℝ) = 0 :=
    gaussianReal_absolutelyContinuous 0 one_ne_zero Real.volume_singleton
  have h3 : gaussianReal 0 1 (univ : Set ℝ) ≤
      gaussianReal 0 1 ({0} : Set ℝ) + gaussianReal 0 1 {x : ℝ | x ≠ 0} := by
    refine (measure_mono fun x _ => ?_).trans (measure_union_le _ _)
    by_cases hx : x = 0
    · exact Or.inl hx
    · exact Or.inr hx
  rw [h1, h2, measure_univ, add_zero] at h3
  exact absurd h3 (by simp)

/-- `E|N(0, 1)| < ∞`. -/
theorem lintegral_ofReal_abs_gaussianReal_ne_top :
    ∫⁻ x, ENNReal.ofReal |x| ∂(gaussianReal 0 1) ≠ ⊤ :=
  ((memLp_id_gaussianReal' 1 ENNReal.one_ne_top).integrable le_rfl).abs.lintegral_lt_top.ne

/-- `E|N(0, v)| = √v E|N(0, 1)|`. -/
theorem lintegral_ofReal_abs_gaussianReal (v : ℝ≥0) :
    ∫⁻ x, ENNReal.ofReal |x| ∂(gaussianReal 0 v) =
      ENNReal.ofReal √(v : ℝ) * ∫⁻ x, ENNReal.ofReal |x| ∂(gaussianReal 0 1) := by
  have hmap := gaussianReal_map_const_mul (μ := 0) (v := 1) √(v : ℝ)
  have hv : gaussianReal 0 v = (gaussianReal 0 1).map (fun x => √(v : ℝ) * x) := by
    rw [hmap]
    congr 1
    · simp
    · ext
      simp
  have hm : Measurable fun x : ℝ => ENNReal.ofReal |x| :=
    continuous_abs.measurable.ennreal_ofReal
  rw [hv, lintegral_map hm (measurable_const_mul _), ← lintegral_const_mul _ hm]
  refine lintegral_congr fun x => ?_
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ENNReal.ofReal_mul (Real.sqrt_nonneg _)]

/-- `E N(0, v)² = v`. -/
theorem lintegral_ofReal_sq_gaussianReal (v : ℝ≥0) :
    ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(gaussianReal 0 v) = ENNReal.ofReal v := by
  have hm : MemLp id 2 (gaussianReal 0 v) := memLp_id_gaussianReal 2
  have hi : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) := hm.integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => sq_nonneg x)]
  have h := variance_eq_sub hm
  rw [variance_id_gaussianReal] at h
  have h0 : (gaussianReal 0 v)[id] = 0 := integral_id_gaussianReal
  rw [h0] at h
  congr 1
  simp only [Pi.pow_apply, id] at h
  linarith

/-- The second moment of a coordinate of a centred multivariate Gaussian law:
`E_{N(0, S)} v_j² = S_{jj}`. -/
theorem lintegral_ofReal_sq_eval_multivariateGaussian {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.PosSemidef) (j : Fin k) :
    ∫⁻ v, ENNReal.ofReal (v j ^ 2) ∂(multivariateGaussian 0 S) = ENNReal.ofReal (S j j) := by
  have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := j)
  have hg : Measurable fun x : ℝ => ENNReal.ofReal (x ^ 2) :=
    (measurable_id.pow_const 2).ennreal_ofReal
  rw [hmp.lintegral_comp hg]
  simp only [PiLp.zero_apply]
  rw [lintegral_ofReal_sq_gaussianReal, Real.coe_toNNReal _ (hS.diag_nonneg)]

end Gaussian

/-! ### The second moment of a normalized sum -/

section NormalizedSum

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The second moment of a normalized sum**: for i.i.d. real `ξ₀, ξ₁, …` with `E ξ² < ∞`,
`E (n^{-1/2} (∑_{k < n} ξ_k − n E ξ))² ≤ Var ξ` (with equality for `n ≥ 1`). -/
theorem lintegral_ofReal_sq_normSum_le {ξ : ℕ → Ω → ℝ} (hξ : ∀ k, Measurable (ξ k))
    (h2 : MemLp (ξ 0) 2 P) (hind : iIndepFun ξ P) (hid : ∀ k, IdentDistrib (ξ k) (ξ 0) P P)
    (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (((√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, ξ k ω - n * P[ξ 0])) ^ 2) ∂P ≤
      ENNReal.ofReal Var[ξ 0; P] := by
  set m := P[ξ 0]
  set Y : ℕ → Ω → ℝ := fun k ω => ξ k ω - m
  have hY2 : ∀ k, MemLp (Y k) 2 P := fun k => ((hid k).memLp_iff.2 h2).sub (memLp_const m)
  have hYint : ∀ k, P[Y k] = 0 := fun k => by
    simp only [Y]
    rw [integral_sub (((hid k).memLp_iff.2 h2).integrable one_le_two) (integrable_const m),
      (hid k).integral_eq]
    simp [m]
  set W : Ω → ℝ := fun ω => (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, Y k) ω
  have hW : ∀ ω, (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, ξ k ω - n * m) = W ω := fun ω => by
    simp only [W, Y, Finset.sum_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  simp_rw [hW]
  have hS2 : MemLp (∑ k ∈ Finset.range n, Y k) 2 P := memLp_finsetSum' _ fun k _ => hY2 k
  have hW2 : MemLp W 2 P := hS2.const_mul _
  have hWint : P[W] = 0 := by
    simp only [W]
    rw [integral_const_mul, Finset.sum_fn,
      integral_finsetSum _ fun k _ => (hY2 k).integrable one_le_two]
    simp [hYint]
  rw [← ofReal_integral_eq_lintegral_ofReal hW2.integrable_sq (ae_of_all _ fun ω => sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hvar := variance_eq_sub hW2
  rw [hWint] at hvar
  have hpair : Set.Pairwise ↑(Finset.range n) fun i j => Y i ⟂ᵢ[P] Y j := by
    intro i _ j _ hij
    exact (hind.indepFun hij).comp (measurable_id.sub_const m) (measurable_id.sub_const m)
  have hVW : Var[W; P] = (√(n : ℝ))⁻¹ ^ 2 * (n * Var[ξ 0; P]) := by
    simp only [W]
    rw [variance_const_mul, IndepFun.variance_sum (fun k _ => hY2 k) hpair]
    have hv : ∀ k, Var[Y k; P] = Var[ξ 0; P] := fun k => by
      simp only [Y]
      rw [variance_sub_const (hξ k).aestronglyMeasurable, (hid k).variance_eq]
    simp [hv]
  have hle : (√(n : ℝ))⁻¹ ^ 2 * (n * Var[ξ 0; P]) ≤ Var[ξ 0; P] := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [variance_nonneg]
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), ← mul_assoc,
      inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_mul]
  have : ∫ ω, W ω ^ 2 ∂P = Var[W; P] := by
    rw [hvar]
    simp
  rw [this, hVW]
  exact hle

end NormalizedSum

end QuantileProcess.Core
