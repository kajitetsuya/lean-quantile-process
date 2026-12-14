/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.Core.Weak.TightSequence
import QuantileProcess.IntegratedQuantile.TailsSignSums
import QuantileProcess.IntegratedQuantile.TailsAlexLinear
import QuantileProcess.Core.Weak.Tight
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Summability of Gaussian increments along a monotone sequence of points

`summable_of_isTightMeasureSet`: let `Y_n` be random elements of `L¹(0, 1)` whose laws form a
tight set and whose primitives `U_n = primL1 Y_n` converge in distribution in `C([0, 1])` to `ν`.
Let `b_0 ≤ b_1 ≤ ⋯` be points of `[0, 1]` such that under `ν` each increment
`G_k = g(b_{k+1}) - g(b_k)` has law `N(0, s_k²)`, `s_k ≥ 0`. Then `∑_k s_k < ∞`.

Proof. Put `S_N = ∑_{k<N} |G_k|`. Then `E S_N = c₀ ∑_{k<N} s_k` with
`c₀ = E|N(0, 1)| > 0`, and `E S_N² ≤ (∑_{k<N} s_k)² E N(0,1)²` by Minkowski's inequality, so
the Paley–Zygmund inequality bounds `ν(S_N > E S_N / 2)` from below by a positive constant. On
the other side, `‖Y_n‖_{L¹} ≥ ∑_{k<N} |U_n(b_{k+1}) - U_n(b_k)|` (`sum_abs_primL1_sub_le`),
whose law converges to that of `S_N`, so by the portmanteau theorem
`ν(S_N > r) ≤ sup_n P(‖Y_n‖_{L¹} > r)`, which is small for large `r` by tightness. If
`∑ s_k = ∞`, choosing `N` with `E S_N > 2r` gives a contradiction.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core

/-- The second moment as the square of the `L²` seminorm. -/
theorem integral_sq_eq_toReal_eLpNorm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) : ∫ x, f x ^ 2 ∂μ = (eLpNorm f 2 μ).toReal ^ 2 := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  have h0 : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [ENNReal.toReal_ofReal (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

/-- The absolute increments of a primitive over consecutive intervals sum to at most `‖f‖`. -/
theorem sum_abs_primL1_sub_le (f : Lp ℝ 1 unifP) {b : ℕ → unitInterval} (hb : Monotone b)
    (N : ℕ) : ∑ k ∈ Finset.range N, |primL1 f (b (k + 1)) - primL1 f (b k)| ≤ ‖f‖ := by
  have hf : IntegrableOn f (Ioo 0 1) := L1.integrable_coeFn f
  have h01 : IntervalIntegrable f volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hf
  have hmem : ∀ u : unitInterval, (u : ℝ) ∈ uIcc (0 : ℝ) 1 := fun u => by
    rw [uIcc_of_le zero_le_one]; exact u.2
  have hII : ∀ u v : unitInterval, IntervalIntegrable f volume u v := fun u v =>
    h01.mono_set (uIcc_subset_uIcc (hmem u) (hmem v))
  have hII0 : ∀ v : unitInterval, IntervalIntegrable f volume 0 v := fun v =>
    h01.mono_set (uIcc_subset_uIcc left_mem_uIcc (hmem v))
  have hP : ∀ u : unitInterval, primL1 f u = ∫ v in (0 : ℝ)..u, f v := fun u => by
    rw [primL1_apply, intervalIntegral.integral_of_le u.2.1, integral_Ioc_eq_integral_Ioo]
  have hstep : ∀ k, |primL1 f (b (k + 1)) - primL1 f (b k)| ≤
      ∫ v in (b k : ℝ)..(b (k + 1)), |f v| := fun k => by
    rw [hP, hP, intervalIntegral.integral_interval_sub_left (hII0 _) (hII0 _)]
    exact intervalIntegral.abs_integral_le_integral_abs (hb (Nat.le_succ k))
  calc ∑ k ∈ Finset.range N, |primL1 f (b (k + 1)) - primL1 f (b k)|
      ≤ ∑ k ∈ Finset.range N, ∫ v in (b k : ℝ)..(b (k + 1)), |f v| :=
        Finset.sum_le_sum fun k _ => hstep k
    _ = ∫ v in (b 0 : ℝ)..(b N), |f v| :=
        intervalIntegral.sum_integral_adjacent_intervals fun k _ => (hII _ _).abs
    _ ≤ ∫ v in (0 : ℝ)..1, |f v| :=
        intervalIntegral.integral_mono_interval (b 0).2.1 (hb (Nat.zero_le N)) (b N).2.2
          (ae_of_all _ fun _ => abs_nonneg _) h01.abs
    _ = ‖f‖ := by
        rw [L1.norm_eq_integral_norm, intervalIntegral.integral_of_le zero_le_one,
          integral_Ioc_eq_integral_Ioo]
        simp only [Real.norm_eq_abs]

/-- **Summability of Gaussian increments.** If the laws of the random elements `Y n` of `L¹(0, 1)`
are tight, their primitives converge in distribution to `ν`, and under `ν` the increments of
`g` over consecutive points `b k ≤ b (k + 1)` are centred Gaussian with standard deviations
`s k ≥ 0`, then `∑ s k < ∞`. -/
theorem summable_of_isTightMeasureSet {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → Lp ℝ 1 unifP} (hY : ∀ n, Measurable (Y n))
    (htight : IsTightMeasureSet (range fun n => P.map (Y n)))
    {ν : Measure C(unitInterval, ℝ)} [IsProbabilityMeasure ν]
    (hU : TendstoInDistribution (fun n ω => primL1 (Y n ω)) atTop id (fun _ => P) ν)
    {b : ℕ → unitInterval} (hb : Monotone b) {s : ℕ → ℝ} (hs : ∀ k, 0 ≤ s k)
    (hlaw : ∀ k, ν.map (fun g => g (b (k + 1)) - g (b k)) =
      gaussianReal 0 (s k ^ 2).toNNReal) :
    Summable s := by
  by_contra hns
  set γ := gaussianReal 0 1
  set D : ℕ → C(unitInterval, ℝ) → ℝ := fun k g => g (b (k + 1)) - g (b k) with hD
  have hDc : ∀ k, Continuous (D k) := fun k =>
    (continuous_eval_const _).sub (continuous_eval_const _)
  have hDm : ∀ k, Measurable (D k) := fun k => (hDc k).measurable
  have hlaw' : ∀ k, ν.map (D k) = γ.map (fun x => s k * x) := fun k => by
    rw [hlaw k, gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp [sq_nonneg]
  -- First and second moments of the absolute increments.
  set c₀ := ∫ x, |x| ∂γ
  have hγi : Integrable (fun x : ℝ => |x|) γ :=
    ((memLp_id_gaussianReal' 1 ENNReal.one_ne_top).integrable le_rfl).abs
  have hc₀ : 0 < c₀ := by
    refine (integral_pos_iff_support_of_nonneg (fun x => abs_nonneg x) hγi).mpr ?_
    have hvol : volume (Ioi (0 : ℝ)) ≠ 0 := by simp
    refine (pos_iff_ne_zero.mpr fun h => hvol
      (gaussianReal_absolutelyContinuous' 0 one_ne_zero h)).trans_le (measure_mono ?_)
    intro x hx
    simpa [Function.mem_support] using (ne_of_gt (mem_Ioi.mp hx))
  set C₂ := eLpNorm (id : ℝ → ℝ) 2 γ
  have hC₂ : C₂ ≠ ⊤ := (memLp_id_gaussianReal' 2 (by simp)).eLpNorm_ne_top
  have hE : ∀ k, ∫ g, |D k g| ∂ν = s k * c₀ := fun k => by
    calc ∫ g, |D k g| ∂ν = ∫ x, |x| ∂(ν.map (D k)) :=
          (integral_map (hDm k).aemeasurable continuous_abs.aestronglyMeasurable).symm
      _ = ∫ x, |x| ∂(γ.map (fun x => s k * x)) := by rw [hlaw' k]
      _ = ∫ x, |s k * x| ∂γ :=
          integral_map (by fun_prop : Measurable fun x : ℝ => s k * x).aemeasurable
            continuous_abs.aestronglyMeasurable
      _ = s k * c₀ := by
          simp_rw [abs_mul, abs_of_nonneg (hs k)]
          exact integral_const_mul _ _
  have hL : ∀ k, eLpNorm (fun g => |D k g|) 2 ν = ENNReal.ofReal (s k) * C₂ := fun k => by
    calc eLpNorm (fun g => |D k g|) 2 ν = eLpNorm (D k) 2 ν := by
          simp_rw [← Real.norm_eq_abs]; exact eLpNorm_norm _ (hDc k).aestronglyMeasurable
      _ = eLpNorm id 2 (ν.map (D k)) := by
          rw [eLpNorm_map_measure aestronglyMeasurable_id (hDm k).aemeasurable]; rfl
      _ = eLpNorm id 2 (γ.map (fun x => s k * x)) := by rw [hlaw' k]
      _ = eLpNorm (fun x => s k * x) 2 γ := by
          rw [eLpNorm_map_measure aestronglyMeasurable_id
            (by fun_prop : Measurable fun x : ℝ => s k * x).aemeasurable]; rfl
      _ = ENNReal.ofReal (s k) * C₂ := by
          rw [show (fun x : ℝ => s k * x) = s k • (id : ℝ → ℝ) by ext; simp,
            eLpNorm_const_smul, Real.enorm_eq_ofReal (hs k)]
  have hM : ∀ k, MemLp (fun g => |D k g|) 2 ν := fun k =>
    memLp_iff.mpr (by rw [hL k]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC₂.lt_top)
  set Z : ℕ → C(unitInterval, ℝ) → ℝ := fun N g => ∑ k ∈ Finset.range N, |D k g| with hZ
  have hZc : ∀ N, Continuous (Z N) := fun N =>
    continuous_finsetSum _ fun k _ => (hDc k).abs
  have hZM : ∀ N, MemLp (Z N) 2 ν := fun N => memLp_finsetSum _ fun k _ => hM k
  have hZE : ∀ N, ∫ g, Z N g ∂ν = c₀ * ∑ k ∈ Finset.range N, s k := fun N => by
    rw [integral_finsetSum _ fun k _ => (hM k).integrable one_le_two, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hE k, mul_comm]
  have hZ2 : ∀ N, ∫ g, Z N g ^ 2 ∂ν ≤ ((∑ k ∈ Finset.range N, s k) * C₂.toReal) ^ 2 := by
    intro N
    have hsum : Z N = ∑ k ∈ Finset.range N, fun g => |D k g| := by
      ext g; simp [Z, Finset.sum_apply]
    have h1 : eLpNorm (Z N) 2 ν ≤ ENNReal.ofReal (∑ k ∈ Finset.range N, s k) * C₂ := by
      rw [hsum]
      refine (eLpNorm_sum_le one_le_two).trans_eq ?_
      simp_rw [hL]
      rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun k _ => hs k]
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC₂) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ => hs k)] at h2
    rw [integral_sq_eq_toReal_eLpNorm_sq (hZM N)]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg h2 2
  -- Portmanteau bound.
  have hport : ∀ N (r ε : ℝ), (∀ n, P.real {ω | r < ‖Y n ω‖} ≤ ε) →
      ν.real {g | r < Z N g} ≤ ε := by
    intro N r ε hr
    have hε0 : 0 ≤ ε := measureReal_nonneg.trans (hr 0)
    set O := {g : C(unitInterval, ℝ) | r < Z N g}
    have hO : IsOpen O := isOpen_lt continuous_const (hZc N)
    have hUm : ∀ n, Measurable (fun ω => primL1 (Y n ω)) := fun n =>
      primL1.continuous.measurable.comp (hY n)
    have hbd : ∀ n, (P.map (fun ω => primL1 (Y n ω))) O ≤ ENNReal.ofReal ε := by
      intro n
      rw [Measure.map_apply (hUm n) hO.measurableSet]
      calc P ((fun ω => primL1 (Y n ω)) ⁻¹' O) ≤ P {ω | r < ‖Y n ω‖} :=
            measure_mono fun ω hω => lt_of_lt_of_le hω (sum_abs_primL1_sub_le _ hb N)
        _ = ENNReal.ofReal (P.real {ω | r < ‖Y n ω‖}) := (ofReal_measureReal).symm
        _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (hr n)
    have hlim := (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hU.tendsto hO).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall hbd))
    have hνO : ν O ≤ ENNReal.ofReal ε := by simpa using hlim
    exact ENNReal.toReal_le_of_le_ofReal hε0 hνO
  -- Tightness and the choice of `N`.
  set C := C₂.toReal
  set ε := c₀ ^ 2 / (8 * (C ^ 2 + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨R, hR⟩ := exists_norm_le_of_isTightMeasureSet hY htight hε
  have htend := (not_summable_iff_tendsto_nat_atTop_of_nonneg hs).mp hns
  obtain ⟨N, hN⟩ := (htend.eventually_ge_atTop (2 * |R| / c₀ + 1)).exists
  set T := ∑ k ∈ Finset.range N, s k
  have hT : 0 < T := lt_of_lt_of_le (by positivity) hN
  have hRT : R < 1 / 2 * ∫ g, Z N g ∂ν := by
    rw [hZE]
    have h1 : 2 * |R| / c₀ * c₀ = 2 * |R| := div_mul_cancel₀ _ hc₀.ne'
    have h2 : (2 * |R| / c₀ + 1) * c₀ ≤ T * c₀ := mul_le_mul_of_nonneg_right hN hc₀.le
    nlinarith [le_abs_self R]
  have hPZ := paley_zygmund (hZM N)
    (ae_of_all _ fun g => Finset.sum_nonneg fun k _ => abs_nonneg _)
    (θ := 1 / 2) (by norm_num) (by norm_num)
  have hA : ν.real {g | 1 / 2 * ∫ g, Z N g ∂ν < Z N g} ≤ ε :=
    (measureReal_mono fun g hg => lt_trans hRT hg).trans (hport N R ε hR)
  rw [hZE] at hPZ hA
  have h2 : ν.real {g | 1 / 2 * (c₀ * T) < Z N g} * ∫ g, Z N g ^ 2 ∂ν ≤ ε * (T * C) ^ 2 :=
    mul_le_mul hA (hZ2 N) (integral_nonneg fun _ => sq_nonneg _) hε.le
  have h3 : ε * C ^ 2 < c₀ ^ 2 / 4 := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg (sq_nonneg c₀) (sq_nonneg C), pow_pos hc₀ 2]
  have h4 : ε * (T * C) ^ 2 < (1 - 1 / 2) ^ 2 * (c₀ * T) ^ 2 := by
    calc ε * (T * C) ^ 2 = ε * C ^ 2 * T ^ 2 := by ring
      _ < c₀ ^ 2 / 4 * T ^ 2 := mul_lt_mul_of_pos_right h3 (by positivity)
      _ = (1 - 1 / 2) ^ 2 * (c₀ * T) ^ 2 := by ring
  linarith

end QuantileProcess.IntegratedQuantile
