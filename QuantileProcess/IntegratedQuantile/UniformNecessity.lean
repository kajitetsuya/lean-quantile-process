/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.IntegratedQuantileProcess
import QuantileProcess.Core.CLT.SecondMoment
import QuantileProcess.Core.Empirical.Sample
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import QuantileProcess.Core.Weak.TightSequence

/-!
# Necessity in the primitive-uniform norm

If `X₀, X₁, …` are i.i.d. with law `μ`, `E|X₀| < ∞`, and the laws of the integrated quantile
process `W_n = √n (GL_n - GL)` form a tight family in `C([0, 1])`, then the quantile `Q` of `μ` is
continuous on `(0, 1)` and `E X₀² < ∞` (`quantile_necessity`).

* `exists_isCompact_of_isTightMeasureSet`: tightness of the laws of measurable random elements
  gives, for each `ε > 0`, one compact set that each random element leaves with probability at
  most `ε`.
* `equicontinuous_of_isCompact`: a compact subset of `C([0, 1])` is uniformly equicontinuous.
* `IsCDF.continuousOn_quantileFn_of_not_flat`: `Q` is continuous on `(0, 1)` unless `F` is flat,
  `F = u₀` on some `[a, b)` with `a < b`, at a level `u₀ ∈ (0, 1)`.
* `intQuantileFn_sub_le_of_flat`: if `F = u₀` on `[a, b)` and `U = F_n(a) ≥ u₀`, then
  `GL_n - GL` drops by at least `(b - a)(U - u₀)` over `[u₀, U]`.
* `iqProcC_one`: `W_n(1) = n^{-1/2} ∑_{i<n} (x_i - ∫ y dμ)`.
* `quantile_necessity`: the theorem. A flat piece of `F` is excluded by the central limit
  theorem for `√n (F_n(a) - u₀)` together with the portmanteau lower bound for the open set
  `(1/2, 1)`; the second moment comes from the tightness of the normalized sums `W_n(1)`.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal NNReal

/-! ### Continuity of the quantile -/

/-- The left quantile of a cdf is continuous on `(0, 1)` unless the cdf is flat at some level
`u₀ ∈ (0, 1)`, that is, `F = u₀` on some `[a, b)` with `a < b`. -/
theorem _root_.QuantileProcess.Core.IsCDF.continuousOn_quantileFn_of_not_flat {F : ℝ → ℝ}
    (hF : IsCDF F)
    (hflat : ∀ u₀ ∈ Ioo (0 : ℝ) 1, ∀ a b : ℝ, a < b → ¬ ∀ x ∈ Ico a b, F x = u₀) :
    ContinuousOn (quantileFn F) (Ioo 0 1) := by
  intro u₀ hu₀
  refine (Metric.continuousAt_iff.mpr fun ε hε => ?_).continuousWithinAt
  set a := quantileFn F u₀
  have h1 : u₀ < F (a + ε / 2) := by
    refine lt_of_le_of_ne ((hF.le_apply_quantile hu₀).trans (hF.mono (by linarith))) fun h => ?_
    refine hflat u₀ hu₀ a (a + ε / 2) (by linarith) fun x hx => le_antisymm ?_ ?_
    · exact h ▸ hF.mono hx.2.le
    · exact (hF.le_apply_quantile hu₀).trans (hF.mono hx.1)
  have h2 : F (a - ε / 2) < u₀ := hF.apply_lt_of_lt_quantile hu₀ (by linarith)
  set δ := min (min (F (a + ε / 2) - u₀) (u₀ - F (a - ε / 2))) (min u₀ (1 - u₀))
  have hδ1 : δ ≤ F (a + ε / 2) - u₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ u₀ - F (a - ε / 2) := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ u₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ4 : δ ≤ 1 - u₀ := (min_le_right _ _).trans (min_le_right _ _)
  have hδ : 0 < δ := lt_min (lt_min (by linarith) (by linarith))
    (lt_min hu₀.1 (by linarith [hu₀.2]))
  refine ⟨δ, hδ, fun {u} hu => ?_⟩
  rw [Real.dist_eq] at hu ⊢
  obtain ⟨hu1, hu2⟩ := abs_lt.mp hu
  have hu01 : u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hup : quantileFn F u ≤ a + ε / 2 := (hF.quantile_le_iff hu01).mpr (by linarith)
  have hlo : a - ε / 2 < quantileFn F u := by
    by_contra h
    have := (hF.quantile_le_iff hu01).mp (not_lt.mp h)
    linarith
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-! ### The oscillation bound -/

/-- If `F = u₀` on `[a, b)` and `U = F_n(a) ≥ u₀`, then on `(u₀, U)` we have `Q_n ≤ a` and
`Q ≥ b`, so `GL_n - GL` drops by at least `(b - a)(U - u₀)` from `u₀` to `U`. -/
theorem intQuantileFn_sub_le_of_flat {F : ℝ → ℝ} (hF : IsIntegrableCDF F) {u₀ a b : ℝ}
    (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1) (hab : a < b) (hflat : ∀ x ∈ Ico a b, F x = u₀)
    {x : ℕ → ℝ} {n : ℕ} (hn : 0 < n) (hU : u₀ ≤ empCdf x n a) :
    (intQuantileFn (empCdf x n) (empCdf x n a) - intQuantileFn F (empCdf x n a)) -
      (intQuantileFn (empCdf x n) u₀ - intQuantileFn F u₀) ≤
        (a - b) * (empCdf x n a - u₀) := by
  set U := empCdf x n a
  have hU1 : U ≤ 1 := (isCDF_empCdf x hn).le_one a
  have hU0 : 0 ≤ U := hu₀.1.le.trans hU
  have hQ : ∀ u, 0 ≤ u → u ≤ 1 → IntervalIntegrable (quantileFn F) volume 0 u := fun u h0 h1 =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h0).mpr <|
      ((integrableOn_Icc_iff_integrableOn_Ioo).mpr hF.2).mono_set
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right h1))
  have hQn : ∀ u, 0 ≤ u → u ≤ 1 → IntervalIntegrable (quantileFn (empCdf x n)) volume 0 u :=
    fun u h0 h1 => intervalIntegrable_quantile_empCdf h0 h1
  have e1 : intQuantileFn (empCdf x n) U - intQuantileFn (empCdf x n) u₀ =
      ∫ v in u₀..U, quantileFn (empCdf x n) v :=
    intervalIntegral.integral_interval_sub_left (hQn U hU0 hU1) (hQn u₀ hu₀.1.le hu₀.2.le)
  have e2 : intQuantileFn F U - intQuantileFn F u₀ = ∫ v in u₀..U, quantileFn F v :=
    intervalIntegral.integral_interval_sub_left (hQ U hU0 hU1) (hQ u₀ hu₀.1.le hu₀.2.le)
  have hi1 : IntervalIntegrable (quantileFn (empCdf x n)) volume u₀ U :=
    (hQn u₀ hu₀.1.le hu₀.2.le).symm.trans (hQn U hU0 hU1)
  have hi2 : IntervalIntegrable (quantileFn F) volume u₀ U :=
    (hQ u₀ hu₀.1.le hu₀.2.le).symm.trans (hQ U hU0 hU1)
  have key : ∫ v in u₀..U, (quantileFn (empCdf x n) v - quantileFn F v) ≤
      ∫ _ in u₀..U, (a - b) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hU (hi1.sub hi2) intervalIntegrable_const
      fun v hv => ?_
    have hv0 : 0 < v := hu₀.1.trans hv.1
    have hv1 : v < 1 := hv.2.trans_le hU1
    have hn' : quantileFn (empCdf x n) v ≤ a :=
      (quantile_empCdf_le_iff hn ⟨hv0, hv1.le⟩).mpr hv.2.le
    have hb : b ≤ quantileFn F v := by
      by_contra hlt
      have hmem : max (quantileFn F v) a ∈ Ico a b :=
        ⟨le_max_right _ _, max_lt (not_le.mp hlt) hab⟩
      have := (hF.1.quantile_le_iff ⟨hv0, hv1⟩).mp (le_max_left (quantileFn F v) a)
      rw [hflat _ hmem] at this
      linarith [hv.1]
    linarith
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const, smul_eq_mul] at key
  linarith

/-! ### The endpoint value -/

/-- `W_n(1) = n^{-1/2} ∑_{i<n} (x_i - ∫ y dμ)`, including `n = 0` where both vanish. -/
theorem iqProcC_one {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable id μ)
    (x : ℕ → ℝ) (n : ℕ) :
    iqProcC μ x n 1 = (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (x i - ∫ y, y ∂μ) := by
  rw [iqProcC_apply hμ, Set.Icc.coe_one, iqProc, genLorenz_one hμ]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [empIntQuantile, intQuantileFn_empCdf_one hn, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  have hs : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hsq : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set S := ∑ i ∈ Finset.range n, x i
  rw [show S - n * ∫ y, y ∂μ = (√(n : ℝ) * √(n : ℝ)) * ((n : ℝ)⁻¹ * S - ∫ y, y ∂μ) by
    rw [hsq, mul_sub, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]]
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} {X : ℕ → Ω → ℝ}

/-- For an i.i.d. sample, `W_n(1)` is the normalized centered sum of the observations. -/
theorem iqProcC_one_eq_normSum (hX : IIDSample μ P X) (hX₀ : Integrable (X 0) P) (n : ℕ)
    (ω : Ω) : iqProcC μ (fun i => X i ω) n 1 = normSum X (∫ ω, X 0 ω ∂P) n ω := by
  have hmap := hX.map_eq
  subst hmap
  have hμ : Integrable id (P.map (X 0)) :=
    (integrable_map_measure aestronglyMeasurable_id (hX.measurable 0).aemeasurable).mpr hX₀
  rw [iqProcC_one hμ, normSum, show ∫ y, y ∂(P.map (X 0)) = ∫ ω, X 0 ω ∂P from
    integral_map (f := fun y : ℝ => y) (hX.measurable 0).aemeasurable aestronglyMeasurable_id]

/-- Tightness of the laws of `W_n` makes the laws of the normalized sums `W_n(1)` tight. -/
theorem isTightMeasureSet_normSum (hX : IIDSample μ P X) (hX₀ : Integrable (X 0) P)
    (htight : IsTightMeasureSet
      (range fun n => P.map (fun ω => iqProcC μ (fun i => X i ω) n))) :
    IsTightMeasureSet (range fun n => P.map (normSum X (∫ ω, X 0 ω ∂P) n)) := by
  refine (htight.map (continuous_eval_const (1 : unitInterval))).subset ?_
  rintro _ ⟨n, rfl⟩
  refine ⟨_, ⟨n, rfl⟩, ?_⟩
  rw [Measure.map_map (continuous_eval_const _).measurable
    (measurable_iqProcC hX.measurable μ n)]
  congr 1
  funext ω
  exact iqProcC_one_eq_normSum hX hX₀ n ω

/-! ### No flat piece of the cdf -/

/-- If the laws of `W_n` are tight, the cdf has no flat piece `F = u₀` on `[a, b)`, `a < b`, at a
level `u₀ ∈ (0, 1)`. -/
theorem not_flat_of_tight (hX : IIDSample μ P X) (hX₀ : Integrable (X 0) P)
    (htight : IsTightMeasureSet
      (range fun n => P.map (fun ω => iqProcC μ (fun i => X i ω) n))) {u₀ a b : ℝ}
    (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1) (hab : a < b) (hflat : ∀ x ∈ Ico a b, cdf μ x = u₀) :
    False := by
  have hmap := hX.map_eq
  subst hmap
  have hμ : Integrable id (P.map (X 0)) :=
    (integrable_map_measure aestronglyMeasurable_id (hX.measurable 0).aemeasurable).mpr hX₀
  have hD := isIntegrableCDF_cdf hμ
  have htight' := exists_isCompact_of_isTightMeasureSet
    (fun n => measurable_iqProcC hX.measurable (P.map (X 0)) n) htight
  -- The indicators `1{X_k ≤ a}` and their normalized centered sums.
  set ind : ℝ → ℝ := fun x => if x ≤ a then 1 else 0
  have hind_meas : Measurable ind := Measurable.ite measurableSet_Iic measurable_const
    measurable_const
  set Y : ℕ → Ω → ℝ := fun k ω => ind (X k ω)
  have hYm : ∀ k, Measurable (Y k) := fun k => hind_meas.comp (hX.measurable k)
  have hYind : iIndepFun Y P := hX.indep.comp (fun _ => ind) fun _ => hind_meas
  have hYid : ∀ k, IdentDistrib (Y k) (Y 0) P P := fun k => (hX.identDistrib k).comp hind_meas
  have hY0 : Y 0 = (X 0 ⁻¹' Iic a).indicator 1 := by
    ext ω
    by_cases h : X 0 ω ≤ a <;> simp [Y, ind, h]
  have hmean : ∫ ω, Y 0 ω ∂P = u₀ := by
    rw [hY0, integral_indicator_one ((hX.measurable 0) measurableSet_Iic)]
    have := hflat a ⟨le_rfl, hab⟩
    rw [cdf_eq_real, map_measureReal_apply (hX.measurable 0) measurableSet_Iic] at this
    exact this
  have hY2 : MemLp (Y 0) 2 P := MemLp.of_bound (hYm 0).aestronglyMeasurable 1
    (ae_of_all _ fun ω => by simp only [Y, ind]; split_ifs <;> norm_num)
  have hvar : Var[Y 0; P] = u₀ * (1 - u₀) := by
    rw [variance_eq_sub hY2]
    have : (Y 0) ^ 2 = Y 0 := by
      ext ω
      simp only [Pi.pow_apply, Y, ind]
      split_ifs <;> norm_num
    rw [this, hmean]
    ring
  have hv : Var[Y 0; P].toNNReal ≠ 0 := by
    rw [hvar]
    intro h
    rw [Real.toNNReal_eq_zero] at h
    nlinarith [hu₀.1, hu₀.2]
  set γ := gaussianReal 0 Var[Y 0; P].toNNReal
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub (P' := γ) (Y := id) HasLaw.id hY2
    hYind hYid
  set W : ℕ → Ω → ℝ := fun n ω =>
    (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, Y k ω - n * ∫ ω, Y 0 ω ∂P)
  have hWm : ∀ n, Measurable (W n) := fun n =>
    measurable_const.mul ((Finset.measurable_sum _ fun k _ => hYm k).sub measurable_const)
  -- The Gaussian limit charges `(1/2, 1)`, so `P(W_n ∈ (1/2, 1))` is eventually large.
  set G : Set ℝ := Ioo (1 / 2) 1
  have hγG : 0 < γ G := by
    have : volume G ≠ 0 := by
      simp only [G, Real.volume_Ioo]
      norm_num
    exact pos_iff_ne_zero.mpr fun h => this (gaussianReal_absolutelyContinuous' 0 hv h)
  have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hclt.tendsto
    (isOpen_Ioo (a := (1 / 2 : ℝ)) (b := 1))
  have hev1 : ∀ᶠ n in atTop, γ G / 2 < P (W n ⁻¹' G) := by
    have hlt : γ G / 2 < γ G := ENNReal.half_lt_self hγG.ne' (measure_ne_top _ _)
    have hlim' : γ G ≤ liminf (fun i => (P.map (W i)) G) atTop := by simpa [G] using hlim
    have h := eventually_lt_of_lt_liminf (lt_of_lt_of_le hlt hlim')
    filter_upwards [h] with n hn
    rwa [Measure.map_apply (hWm n) measurableSet_Ioo] at hn
  -- Tightness and equicontinuity at level `η = (b - a)/2`.
  have hγne : γ G / 2 ≠ ∞ := ENNReal.div_ne_top (measure_ne_top _ _) (by norm_num)
  set ε := (γ G / 2).toReal
  have hε : 0 < ε := ENNReal.toReal_pos (ENNReal.half_pos hγG.ne').ne' hγne
  obtain ⟨K, hK, hKP⟩ := htight' ε hε
  obtain ⟨δ, hδ, hKδ⟩ := equicontinuous_of_isCompact hK (show 0 < (b - a) / 2 by linarith)
  have hev2 : ∀ᶠ n : ℕ in atTop, (√(n : ℝ))⁻¹ < δ :=
    (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).eventually (gt_mem_nhds hδ)
  obtain ⟨n, ⟨hn1, hn2⟩, hn3⟩ := ((hev1.and hev2).and (eventually_ge_atTop 1)).exists
  have hn : 0 < n := hn3
  -- On `{W_n ∈ (1/2, 1)}`, the process oscillates by more than `η` over a window of width `< δ`.
  have hsub : W n ⁻¹' G ⊆ {ω | iqProcC (P.map (X 0)) (fun i => X i ω) n ∉ K} := by
    intro ω hω hmem
    set x : ℕ → ℝ := fun i => X i ω
    set U := empCdf x n a
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hs : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    have hsq : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
    have hsum : ∑ k ∈ Finset.range n, Y k ω = n * U := by
      have : U = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, Y k ω := rfl
      rw [this, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
    have hW : W n ω = √(n : ℝ) * (U - u₀) := by
      calc W n ω = (√(n : ℝ))⁻¹ * (n * U - n * u₀) := by simp only [W, hsum, hmean]
        _ = (√(n : ℝ))⁻¹ * ((√(n : ℝ) * √(n : ℝ)) * (U - u₀)) := by rw [hsq]; ring
        _ = √(n : ℝ) * (U - u₀) := by
          rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
    have hω' : 1 / 2 < √(n : ℝ) * (U - u₀) ∧ √(n : ℝ) * (U - u₀) < 1 := by
      rw [← hW]
      exact hω
    have hUu : 0 < U - u₀ := pos_of_mul_pos_right (by linarith [hω'.1]) hs.le
    have hUδ : U - u₀ < δ := by
      have : U - u₀ < 1 / √(n : ℝ) := (lt_div_iff₀ hs).mpr (by rw [mul_comm]; exact hω'.2)
      rw [one_div] at this
      exact this.trans hn2
    have hU1 : U ≤ 1 := (isCDF_empCdf x hn).le_one a
    set s₁ : unitInterval := ⟨U, by linarith [hu₀.1], hU1⟩
    set s₀ : unitInterval := ⟨u₀, hu₀.1.le, hu₀.2.le⟩
    have hd : dist s₁ s₀ < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos hUu]
      exact hUδ
    have h1 : |√(n : ℝ) * (intQuantileFn (empCdf x n) U - intQuantileFn (cdf (P.map (X 0))) U) -
        √(n : ℝ) * (intQuantileFn (empCdf x n) u₀ - intQuantileFn (cdf (P.map (X 0))) u₀)| <
        (b - a) / 2 := by
      have := hKδ _ hmem s₁ s₀ hd
      rwa [Real.dist_eq, iqProcC_apply hμ, iqProcC_apply hμ] at this
    have hosc := intQuantileFn_sub_le_of_flat hD hu₀ hab hflat (x := x) hn (by linarith)
    have h2 := mul_le_mul_of_nonneg_left hosc hs.le
    have h3 : 0 < (b - a) * (√(n : ℝ) * (U - u₀) - 1 / 2) := mul_pos (by linarith) (by linarith)
    have h4 := (abs_lt.mp h1).1
    nlinarith
  have h1 : P {ω | iqProcC (P.map (X 0)) (fun i => X i ω) n ∉ K} ≤ γ G / 2 := by
    have := hKP n
    rw [measureReal_def] at this
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) hγne).mp this
  exact absurd (hn1.trans_le ((measure_mono hsub).trans h1)) (lt_irrefl _)

/-! ### The theorem -/

/-- **Necessity in the primitive-uniform norm**: if `E|X₀| < ∞` and the laws of the integrated
quantile process `W_n` form a tight family in `C([0, 1])`, then the quantile of `μ` is continuous on
`(0, 1)` and `E X₀² < ∞`. -/
theorem quantile_necessity (hX : IIDSample μ P X) (hX₀ : Integrable (X 0) P)
    (htight : IsTightMeasureSet
      (range fun n => P.map (fun ω => iqProcC μ (fun i => X i ω) n))) :
    ContinuousOn (quantileFn (cdf μ)) (Ioo 0 1) ∧ MemLp (X 0) 2 P := by
  have := hX.isProbabilityMeasure
  exact ⟨(isCDF_cdf μ).continuousOn_quantileFn_of_not_flat fun _ hu₀ _ _ hab hflat =>
      not_flat_of_tight hX hX₀ htight hu₀ hab hflat,
    memLp_two_of_isTightMeasureSet hX.indep hX.identDistrib hX.measurable
      (isTightMeasureSet_normSum hX hX₀ htight)⟩

end QuantileProcess.IntegratedQuantile
