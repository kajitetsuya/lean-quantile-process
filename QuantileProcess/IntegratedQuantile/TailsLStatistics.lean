/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.TailsRemarks
import QuantileProcess.IntegratedQuantile.UniformNecessity
import QuantileProcess.IntegratedQuantile.NoTwoThirdsMoment
import QuantileProcess.IntegratedQuantile.OneSidedEndpoint
import Mathlib.Probability.StrongLaw

/-!
# The integrated quantile process as an L-statistic, and the endpoint value

Identities for the integrated quantile process `W_n = √n (GL_n - GL)` of a law `μ` and of a data
sequence `x`, its endpoint value `U_n(1)`, and two consequences for examples.

* The remainder in the Vervaat form (`remainderProc_eq_vervaat`): for `E[X₋] < ∞`, `n ≥ 1` and
  `u ∈ (0, 1)`, `R_n(u) = √n (∫_0^u (Q_n - Q) + ∫_{-∞}^{Q(u)} (F_n - F))`, from the exact
  decomposition and `{F < u} = (-∞, Q(u))`.
* The endpoint value as a weighted L-statistic:
  - `primL1_iqProcL1_one_eq_weighted`: under (W), `U_n(1) = √n ∫_0^1 (1 - u) (Q_n - Q)`;
  - `orderStat x n k` is the order statistic `X_{k+1:n}` (via `Tuple.sort`);
    `quantileFn_empCdf_eq_orderStat`: `Q_n = X_{k+1:n}` on `(k/n, (k+1)/n]`;
  - `integral_one_sub_mul_quantileFn_empCdf`: `∫_0^1 (1 - u) Q_n = ∑_i w_i X_{i:n}` with
    `w_i = ∫_{(i-1)/n}^{i/n} (1 - u) du` (`msWeight`, `msWeight_eq`);
  - `kMS_eq`: the Mason–Shorack key function `K_MS(t) = ∫_c^t (1 - s) dQ(s)`, taken in its
    integrated-by-parts form `(1 - t) Q(t) - (1 - c) Q(c) + ∫_c^t Q` (`kMS`), equals
    `K(Q(t)) - K(Q(c))` for `c, t ∈ (0, 1)`; `map_kMS_add_eq`: so `K_MS(U)` has the law of
    `K(X₁) - K(Q(c))`. The Lebesgue–Stieltjes form of `K_MS` is not formalized.
* The Li–Rao–Tomkins statistic `lrtStat` for `J(t) = 1 - t`, `H(x) = x`:
  - `endpoint_sub_lrtStat`: `U_n(1) - LRT_n = (2√n)⁻¹ n⁻¹ ∑_{i<n} x_i` exactly, hence
    `abs_lrtStat_sub_endpoint_le`: `|LRT_n - U_n(1)| ≤ (2√n)⁻¹ n⁻¹ ∑_{i<n} |x_i|`;
  - `tendsto_lrtStat_sub_endpoint`: under `E|X| < ∞`, `LRT_n - U_n(1) → 0` a.s. (strong law);
  - `integrableOn_sq_one_sub_mul_quantileFn_iff`: under `E|X| < ∞`,
    `∫_0^1 (1 - u)² Q(u)² du < ∞` iff `E[X₋²] < ∞`.
* The endpoint forces a finite variance: under a finite mean, tightness of `W_n(1)`
  (`memLp_two_of_isTightMeasureSet_iqProc_one`), or tightness of `W_n` in `C([0, 1])`
  (`memLp_two_of_isTightMeasureSet_iqProcC`), forces `E X² < ∞`.
* `not_memLp_two_lawQ`: the law `lawQ q` of `no_two_thirds` has `E X² = ∞`.
* `not_isTightMeasureSet_endpoint_sub`: for the law `lawX` of `one_sided_endpoint`,
  `U_n(1) - c_n` is not tight for any deterministic `c_n`.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-! ### The remainder in the Vervaat form -/

/-- `W_n(u) = √n ∫_0^u (Q_n - Q)` as a genuine integral, for `u ∈ (0, 1)` and `E[X₋] < ∞`. -/
theorem iqProc_eq_integral (hneg : Integrable (fun y => max (-y) 0) μ) (x : ℕ → ℝ) (n : ℕ)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    iqProc μ x n u = √(n : ℝ) * ∫ v in Ioo 0 u,
      (quantileFn (empCdf x n) v - quantileFn (cdf μ) v) := by
  have hI1 : IntegrableOn (quantileFn (empCdf x n)) (Ioc 0 u) :=
    (integrableOn_quantile_empCdf x n).mono_set (Ioc_subset_Ioc_right hu.2.le)
  have hI2 := integrableOn_quantile_cdf hneg hu.2
  rw [iqProc, empIntQuantile, genLorenz, intQuantileFn, intQuantileFn,
    intervalIntegral.integral_of_le hu.1.le, intervalIntegral.integral_of_le hu.1.le,
    ← integral_sub hI1 hI2, integral_Ioc_eq_integral_Ioo]

/-- **The remainder in the Vervaat form**: for `E[X₋] < ∞`, `n ≥ 1` and `u ∈ (0, 1)`,
`R_n(u) = √n (∫_0^u (Q_n - Q) + ∫_{-∞}^{Q(u)} (F_n - F))`, both integrals genuine. -/
theorem remainderProc_eq_vervaat (hneg : Integrable (fun y => max (-y) 0) μ) (x : ℕ → ℝ)
    {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun t => empCdf x n t - cdf μ t) (Iio (quantileFn (cdf μ) u)) ∧
      remainderProc μ x n u = √(n : ℝ) *
        ((∫ v in Ioo 0 u, (quantileFn (empCdf x n) v - quantileFn (cdf μ) v)) +
          ∫ t in Iio (quantileFn (cdf μ) u), (empCdf x n t - cdf μ t)) := by
  have hG := isCDF_cdf μ
  set q := quantileFn (cdf μ) u with hq
  obtain ⟨h1, h2, -, heq⟩ := iqProc_decomposition hneg x hn hu.1.le hu.2
  have hD : IntegrableOn (fun t => empCdf x n t - cdf μ t) (Iio q) :=
    ((integrableOn_empCdf_Iic x n q).sub (integrableOn_cdf_Iic hneg q)).mono_set
      Iio_subset_Iic_self
  refine ⟨hD, ?_⟩
  have hgeq : (fun t => empProc μ x n t * (if cdf μ t < u then 1 else 0)) =
      (Iio q).indicator (fun t => √(n : ℝ) * (empCdf x n t - cdf μ t)) := by
    funext t
    have hiff : cdf μ t < u ↔ t < q := by
      rw [← not_le, ← not_le, hq, hG.quantile_le_iff hu]
    by_cases ht : t < q
    · rw [indicator_of_mem (show t ∈ Iio q from ht), empProc]
      simp [hiff.mpr ht]
    · rw [indicator_of_notMem (show t ∉ Iio q from ht)]
      simp [mt hiff.mp ht]
  have hsum := intervalIntegral.integral_Iic_add_Ioi (b := 0) h1 h2
  have htot : ∫ t, empProc μ x n t * (if cdf μ t < u then 1 else 0) =
      √(n : ℝ) * ∫ t in Iio q, (empCdf x n t - cdf μ t) := by
    rw [hgeq, integral_indicator measurableSet_Iio, integral_const_mul]
  rw [iqProc_eq_integral hneg x n hu] at heq
  linear_combination -heq + hsum + htot

/-! ### The endpoint value as a weighted integral -/

/-- Under (W), `U_n(1) = ∫_0^1 W_n = √n ∫_0^1 (1 - u) (Q_n - Q)`. -/
theorem primL1_iqProcL1_one_eq_weighted (hW : CondW μ) (x : ℕ → ℝ) (n : ℕ) :
    primL1 (iqProcL1 μ x n) 1 = √(n : ℝ) * ∫ v in Ioo 0 1, (1 - v) *
      (quantileFn (empCdf x n) v - quantileFn (cdf μ) v) := by
  rw [primL1_iqProcL1_apply hW x n, Set.Icc.coe_one]
  have h := integral_mul_iqProc_eq hW x n (φ := fun _ => 1) measurable_const (C := 1)
    (fun _ => by norm_num)
  simp only [one_mul] at h
  rw [h]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
  rw [setIntegral_const, Real.volume_real_Ioo_of_le hv.2.le, smul_eq_mul, mul_one]

/-! ### The Mason–Shorack weights -/

/-- The weights `w_{k+1} = ∫_{k/n}^{(k+1)/n} (1 - u) du` (indexed from `0`). -/
noncomputable def msWeight (n k : ℕ) : ℝ := ∫ u in ((k : ℝ) / n)..(((k : ℝ) + 1) / n), (1 - u)

theorem msWeight_eq {n : ℕ} (hn : 0 < n) (k : ℕ) :
    msWeight n k = (n : ℝ)⁻¹ * (1 - ((k : ℝ) + 1) / n) + (2 * (n : ℝ) ^ 2)⁻¹ := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [msWeight, intervalIntegral.integral_sub (f := fun _ => (1 : ℝ)) (g := fun u => u)
    intervalIntegrable_const
    intervalIntegral.intervalIntegrable_id, intervalIntegral.integral_const, integral_id,
    smul_eq_mul]
  field_simp
  ring

/-- **`∫_0^1 (1 - u) Q_n(u) du = ∑_i w_i X_{i:n}`.** -/
theorem integral_one_sub_mul_quantileFn_empCdf (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    ∫ u in Ioo 0 1, (1 - u) * quantileFn (empCdf x n) u =
      ∑ k ∈ Finset.range n, msWeight n k * orderStat x n k := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hQ := integrableOn_quantile_empCdf x n
  have hI : IntegrableOn (fun u => (1 - u) * quantileFn (empCdf x n) u) (Ioc 0 1) := by
    refine hQ.norm.mono' ((continuous_const.sub continuous_id).aestronglyMeasurable.mul
      hQ.aestronglyMeasurable) (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hu.2])]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hu.1])
  set a : ℕ → ℝ := fun k => (k : ℝ) / n with ha
  have hle : ∀ k, a k ≤ a (k + 1) := fun k => by
    simp only [ha]
    push_cast
    gcongr
    linarith
  have hint : ∀ k < n, IntervalIntegrable (fun u => (1 - u) * quantileFn (empCdf x n) u) volume
      (a k) (a (k + 1)) := by
    intro k hk
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (hle k)).mpr
      (hI.mono_set (Ioc_subset_Ioc (by simp only [ha]; positivity) ?_))
    simp only [ha]
    rw [div_le_one hn']
    exact_mod_cast hk
  have hpiece : ∀ k ∈ Finset.range n,
      ∫ u in a k..a (k + 1), (1 - u) * quantileFn (empCdf x n) u =
        msWeight n k * orderStat x n k := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [msWeight, ← intervalIntegral.integral_mul_const (orderStat x n k) (fun u : ℝ => 1 - u)]
    have hle' : (k : ℝ) / n ≤ ((k : ℝ) + 1) / n := by gcongr; linarith
    rw [show a (k + 1) = ((k : ℝ) + 1) / n by simp only [ha]; push_cast; ring,
      show a k = (k : ℝ) / n from rfl]
    refine intervalIntegral.integral_congr_ae ?_
    refine ae_of_all _ fun u hu => ?_
    rw [uIoc_of_le hle'] at hu
    rw [quantileFn_empCdf_eq_orderStat hk' hu]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [Finset.sum_congr rfl hpiece] at hsum
  simp only [ha, Nat.cast_zero, zero_div, div_self hn'.ne'] at hsum
  rw [hsum, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-! ### The Li–Rao–Tomkins statistic -/

/-- The Li–Rao–Tomkins statistic with weight `J(t) = 1 - t` and `H(x) = x`:
`n^{-1/2} (∑_{i ≤ n} (1 - i/n) X_{i:n} - n ∫_0^1 (1 - t) Q(t) dt)`. Order statistics are
indexed from `0`, so `X_{i:n} = orderStat _ n (i - 1)`. -/
noncomputable def lrtStat (μ : Measure ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n,
      (1 - ((k : ℝ) + 1) / n) * orderStat x n k -
    n * ∫ t in Ioo 0 1, (1 - t) * quantileFn (cdf μ) t)

/-- **The Li–Rao–Tomkins statistic and the endpoint value**: under (W) and for `n ≥ 1`, `U_n(1)`
exceeds the Li–Rao–Tomkins statistic by exactly `(2√n)⁻¹ n⁻¹ ∑_{i<n} x_i`. -/
theorem endpoint_sub_lrtStat (hW : CondW μ) (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    primL1 (iqProcL1 μ x n) 1 - lrtStat μ x n =
      (2 * √(n : ℝ))⁻¹ * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, x i) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hQn := integrableOn_quantile_empCdf x n
  have hI : IntegrableOn (fun u => (1 - u) * quantileFn (empCdf x n) u) (Ioo 0 1) := by
    refine (hQn.mono_set Ioo_subset_Ioc_self).norm.mono'
      ((continuous_const.sub continuous_id).aestronglyMeasurable.mul
        (hQn.mono_set Ioo_subset_Ioc_self).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hu.2])]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hu.1])
  have hQ := integrableOn_one_sub_mul_quantileFn hW
  have e1 : ∫ v in Ioo 0 1, (1 - v) *
      (quantileFn (empCdf x n) v - quantileFn (cdf μ) v) =
      (∫ v in Ioo 0 1, (1 - v) * quantileFn (empCdf x n) v) -
        ∫ v in Ioo 0 1, (1 - v) * quantileFn (cdf μ) v := by
    rw [← integral_sub hI hQ]
    congr 1
    funext v
    ring
  have hsumX := sum_orderStat x n
  rw [primL1_iqProcL1_one_eq_weighted hW, lrtStat, e1,
    integral_one_sub_mul_quantileFn_empCdf _ hn, ← hsumX]
  set y := orderStat x n
  set A := ∫ v in Ioo 0 1, (1 - v) * quantileFn (cdf μ) v
  have e2 : ∑ k ∈ Finset.range n, msWeight n k * y k =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (1 - ((k : ℝ) + 1) / n) * y k +
        (2 * (n : ℝ) ^ 2)⁻¹ * ∑ k ∈ Finset.range n, y k := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [msWeight_eq hn]
    ring
  rw [e2]
  set B := ∑ k ∈ Finset.range n, (1 - ((k : ℝ) + 1) / n) * y k
  set S := ∑ k ∈ Finset.range n, y k
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn'
  have hsq : (n : ℝ) = √(n : ℝ) * √(n : ℝ) := (Real.mul_self_sqrt hn'.le).symm
  set s := √(n : ℝ)
  rw [hsq]
  field_simp
  ring

/-- `|LRT_n - U_n(1)| ≤ (2√n)⁻¹ n⁻¹ ∑_{i<n} |x_i|`. -/
theorem abs_lrtStat_sub_endpoint_le (hW : CondW μ) (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    |lrtStat μ x n - primL1 (iqProcL1 μ x n) 1| ≤
      (2 * √(n : ℝ))⁻¹ * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |x i|) := by
  rw [abs_sub_comm, endpoint_sub_lrtStat hW x hn, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * √(n : ℝ))⁻¹),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
  gcongr
  exact Finset.abs_sum_le_sum_abs _ _

/-- **The Li–Rao–Tomkins statistic is asymptotically the endpoint value**: under `E|X| < ∞`,
`LRT_n - U_n(1) → 0` almost surely (strong law for `|X_i|`). -/
theorem tendsto_lrtStat_sub_endpoint {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : IIDSample μ P X) (hμ : Integrable id μ) :
    ∀ᵐ ω ∂P, Tendsto (fun n => lrtStat μ (fun i => X i ω) n -
      primL1 (iqProcL1 μ (fun i => X i ω) n) 1) atTop (𝓝 0) := by
  have hW : CondW μ := condW_of_integrable hμ
  have hX₀ : Integrable (X 0) P := by
    have h : Integrable id (P.map (X 0)) := by rw [hX.map_eq]; exact hμ
    exact (integrable_map_measure aestronglyMeasurable_id (hX.measurable 0).aemeasurable).mp h
  have hslln := strong_law_ae (μ := P) (fun i ω => |X i ω|) hX₀.abs
    (fun i j hij => (hX.indep.indepFun hij).comp continuous_abs.measurable
      continuous_abs.measurable)
    (fun i => (hX.identDistrib i).comp continuous_abs.measurable)
  filter_upwards [hslln] with ω hω
  have hω' : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |X i ω|) atTop
      (𝓝 (∫ ω', |X 0 ω'| ∂P)) := by
    simpa only [smul_eq_mul] using hω
  have h0 : Tendsto (fun n : ℕ => (2 * √(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((Real.tendsto_sqrt_atTop.comp
      tendsto_natCast_atTop_atTop).const_mul_atTop two_pos)
  have hb := h0.mul hω'
  rw [zero_mul] at hb
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_eq_abs]
  exact abs_lrtStat_sub_endpoint_le hW _ hn

/-! ### The second moment of the weighted quantile -/

/-- Under Lebesgue measure on `(0, 1)`, `Q` has the law `μ`. -/
theorem lintegral_comp_quantileFn {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ v in Ioo 0 1, g (quantileFn (cdf μ) v) = ∫⁻ y, g y ∂μ := by
  have hG := isCDF_cdf μ
  calc ∫⁻ v in Ioo 0 1, g (quantileFn (cdf μ) v)
      = ∫⁻ v, g (quantileMk (cdf μ) v) ∂unifP :=
        lintegral_congr_ae (hG.quantileFn_ae_eq_quantileMk.mono fun v hv => by simp only [hv])
    _ = ∫⁻ y, g y ∂(unifP.map (quantileMk (cdf μ))) :=
        (lintegral_map hg (measurable_quantileMk _)).symm
    _ = ∫⁻ y, g y ∂μ := by rw [map_quantileMk_cdf]

theorem integrableOn_sq_comp_quantileFn_iff {φ : ℝ → ℝ} (hφ : Measurable φ) :
    IntegrableOn (fun v => φ (quantileFn (cdf μ) v) ^ 2) (Ioo 0 1) ↔ MemLp φ 2 μ := by
  have hG := isCDF_cdf μ
  rw [memLp_two_iff_integrable_sq hφ.aestronglyMeasurable]
  have hgm : Measurable fun y => ENNReal.ofReal (φ y ^ 2) :=
    ENNReal.measurable_ofReal.comp (hφ.pow_const 2)
  have h := lintegral_comp_quantileFn (μ := μ) hgm
  constructor
  · intro hI
    refine ⟨(hφ.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => sq_nonneg _)).mpr ?_⟩
    rw [← h]
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun v => sq_nonneg _)).mp hI.2
  · intro hI
    refine ⟨((hφ.comp_aemeasurable hG.aemeasurable_quantileFn).pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun v => sq_nonneg _)).mpr ?_⟩
    rw [h]
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => sq_nonneg _)).mp hI.2

/-- `(1 - u) Q(u)₊ ≤ ∫_0^1 Q₊ = E[X₊]` for `u ∈ (0, 1)`, under a finite mean. -/
theorem one_sub_mul_quantileFn_pos_le (hμ : Integrable id μ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun v => max (quantileFn (cdf μ) v) 0) (Ioo 0 1) ∧
      (1 - u) * max (quantileFn (cdf μ) u) 0 ≤
        ∫ v in Ioo 0 1, max (quantileFn (cdf μ) v) 0 := by
  have hG := isCDF_cdf μ
  have hpos : IntegrableOn (fun v => max (quantileFn (cdf μ) v) 0) (Ioo 0 1) := by
    have hlt : ∫⁻ v in Ioo 0 1, ENNReal.ofReal (max (quantileFn (cdf μ) v) 0) < ∞ := by
      rw [lintegral_comp_quantileFn (μ := μ) (g := fun y => ENNReal.ofReal (max y 0))
        (ENNReal.measurable_ofReal.comp (measurable_id.max measurable_const))]
      exact hμ.pos_part.lintegral_lt_top
    exact ⟨(hG.aemeasurable_quantileFn.max aemeasurable_const).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun v => le_max_right _ _)).mpr hlt⟩
  refine ⟨hpos, ?_⟩
  calc (1 - u) * max (quantileFn (cdf μ) u) 0
      = ∫ v in Ioo u 1, max (quantileFn (cdf μ) u) 0 := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le hu.2.le, smul_eq_mul]
    _ ≤ ∫ v in Ioo u 1, max (quantileFn (cdf μ) v) 0 := by
        refine setIntegral_mono_on (integrableOn_const measure_Ioo_lt_top.ne) (hpos.mono_set
          (Ioo_subset_Ioo_left hu.1.le)) measurableSet_Ioo fun v hv => ?_
        exact max_le_max (hG.monotoneOn_quantile hu ⟨hu.1.trans hv.1, hv.2⟩ hv.1.le) le_rfl
    _ ≤ ∫ v in Ioo 0 1, max (quantileFn (cdf μ) v) 0 :=
        setIntegral_mono_set hpos (ae_of_all _ fun v => le_max_right _ _)
          (Ioo_subset_Ioo_left hu.1.le).eventuallyLE

/-- **The second moment of the weighted quantile**: under a finite mean,
`E[(1 - U)² Q(U)²] < ∞` for `U` uniform on `(0, 1)`, that is `∫_0^1 (1 - u)² Q(u)² du < ∞`, if
and only if `E[X₋²] < ∞`. -/
theorem integrableOn_sq_one_sub_mul_quantileFn_iff (hμ : Integrable id μ) :
    IntegrableOn (fun u => ((1 - u) * quantileFn (cdf μ) u) ^ 2) (Ioo 0 1) ↔
      LeftSecondMoment μ := by
  have hG := isCDF_cdf μ
  set Q := quantileFn (cdf μ) with hQ
  unfold LeftSecondMoment
  rw [← integrableOn_sq_comp_quantileFn_iff (μ := μ) (φ := fun y => max (-y) 0)
    (measurable_neg.max measurable_const)]
  set C := ∫ v in Ioo 0 1, max (Q v) 0
  have hmeas : AEStronglyMeasurable (fun u => ((1 - u) * Q u) ^ 2) (volume.restrict (Ioo 0 1)) :=
    (((aemeasurable_const.sub aemeasurable_id).mul hG.aemeasurable_quantileFn).pow_const
      2).aestronglyMeasurable
  have hmeas' : AEStronglyMeasurable (fun u => max (-Q u) 0 ^ 2) (volume.restrict (Ioo 0 1)) :=
    ((hG.aemeasurable_quantileFn.neg.max aemeasurable_const).pow_const 2).aestronglyMeasurable
  constructor
  · intro hI
    refine ((hI.const_mul 4).add (integrableOn_const (C := max (-Q (1 / 2)) 0 ^ 2)
      measure_Ioo_lt_top.ne)).mono'
      hmeas' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply, ← hQ]
    have hA : 0 ≤ max (-Q (1 / 2)) 0 ^ 2 := sq_nonneg _
    have hB : 0 ≤ 4 * ((1 - u) * Q u) ^ 2 := by positivity
    rcases le_total u (1 / 2) with h | h
    · have h1 : max (-Q u) 0 ^ 2 ≤ Q u ^ 2 := by
        rcases le_total (Q u) 0 with h' | h'
        · rw [max_eq_left (by linarith)]
          nlinarith
        · rw [max_eq_right (by linarith)]
          nlinarith [sq_nonneg (Q u)]
      have h2 : Q u ^ 2 ≤ 4 * ((1 - u) * Q u) ^ 2 := by
        have h4 : 1 / 4 ≤ (1 - u) ^ 2 := by nlinarith
        rw [mul_pow]
        nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg (Q u))]
      linarith
    · have hq : Q (1 / 2) ≤ Q u :=
        hG.monotoneOn_quantile ⟨by norm_num, by norm_num⟩ hu h
      have h1 : max (-Q u) 0 ≤ max (-Q (1 / 2)) 0 := max_le_max (by linarith) le_rfl
      have h2 := pow_le_pow_left₀ (le_max_right _ _) h1 2
      linarith
  · intro hI
    refine (hI.add (integrableOn_const (C := C ^ 2) measure_Ioo_lt_top.ne)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply, ← hQ]
    obtain ⟨-, hC⟩ := one_sub_mul_quantileFn_pos_le hμ hu
    have hsplit : ((1 - u) * Q u) ^ 2 =
        ((1 - u) * max (Q u) 0) ^ 2 + (1 - u) ^ 2 * max (-Q u) 0 ^ 2 := by
      rcases le_total (Q u) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]
        ring
      · rw [max_eq_left h, max_eq_right (by linarith)]
        ring
    have h0 : 0 ≤ (1 - u) * max (Q u) 0 :=
      mul_nonneg (by linarith [hu.2]) (le_max_right _ _)
    have h1 : ((1 - u) * max (Q u) 0) ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ h0 hC 2
    have h2 : (1 - u) ^ 2 * max (-Q u) 0 ^ 2 ≤ max (-Q u) 0 ^ 2 := by
      refine mul_le_of_le_one_left (sq_nonneg _) ?_
      nlinarith [hu.1, hu.2]
    rw [hsplit]
    linarith

/-! ### The Mason–Shorack key function -/

section KeyFunction

variable {G : ℝ → ℝ}

/-- Mason–Shorack's key function for the weight `J(s) = 1 - s` and `g = Q`, anchored at `c`,
`K_MS(t) = ∫_c^t (1 - s) dQ(s)`, written after integration by parts as
`(1 - t) Q(t) - (1 - c) Q(c) + ∫_c^t Q`. -/
noncomputable def kMS (G : ℝ → ℝ) (c t : ℝ) : ℝ :=
  (1 - t) * quantileFn G t - (1 - c) * quantileFn G c + ∫ s in c..t, quantileFn G s

/-- Layer-cake on a rectangle: `∫_c^t (Q - Q(c)) = ∫_{Q(c)}^{Q(t)} (t - G)` for
`0 < c ≤ t < 1`. -/
theorem integral_quantileFn_sub (hG : IsCDF G) {c t : ℝ} (hc : 0 < c) (hct : c ≤ t)
    (ht : t < 1) :
    ∫ s in Ioo c t, (quantileFn G s - quantileFn G c) =
      ∫ x in Ioo (quantileFn G c) (quantileFn G t), (t - G x) := by
  set a := quantileFn G c with ha
  set b := quantileFn G t with hb
  have hQ : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ x, G x < s ↔ x < quantileFn G s := fun s hs x => by
    rw [← not_le, ← not_le, hG.quantile_le_iff hs]
  have hcm : c ∈ Ioo (0 : ℝ) 1 := ⟨hc, hct.trans_lt ht⟩
  have htm : t ∈ Ioo (0 : ℝ) 1 := ⟨hc.trans_le hct, ht⟩
  set f : ℝ → ℝ → ℝ := fun s x => if G x < s then 1 else 0 with hf
  have hfm : Measurable (Function.uncurry f) :=
    Measurable.ite (measurableSet_lt (hG.mono.measurable.comp measurable_snd) measurable_fst)
      measurable_const measurable_const
  have hfi : Integrable (Function.uncurry f)
      ((volume.restrict (Ioo c t)).prod (volume.restrict (Ioo a b))) :=
    (integrable_const (1 : ℝ)).mono' hfm.aestronglyMeasurable (ae_of_all _ fun p => by
      simp only [Function.uncurry, hf]
      split_ifs <;> norm_num)
  have hin1 : ∀ s ∈ Ioo c t, ∫ x in Ioo a b, f s x = quantileFn G s - a := by
    intro s hs
    have hsm : s ∈ Ioo (0 : ℝ) 1 := ⟨hc.trans hs.1, hs.2.trans ht⟩
    have has : a ≤ quantileFn G s := hG.monotoneOn_quantile hcm hsm hs.1.le
    have hsb : quantileFn G s ≤ b := hG.monotoneOn_quantile hsm htm hs.2.le
    have e : (fun x => f s x) = (Iio (quantileFn G s)).indicator (fun _ => (1 : ℝ)) := by
      funext x
      by_cases hx : x < quantileFn G s
      · rw [indicator_of_mem (show x ∈ Iio (quantileFn G s) from hx)]
        simp [hf, (hQ s hsm x).mpr hx]
      · rw [indicator_of_notMem (show x ∉ Iio (quantileFn G s) from hx)]
        simp [hf, mt (hQ s hsm x).mp hx]
    rw [e, setIntegral_indicator measurableSet_Iio, Ioo_inter_Iio, min_eq_right hsb,
      setIntegral_const, Real.volume_real_Ioo_of_le has, smul_eq_mul, mul_one]
  have hin2 : ∀ x ∈ Ioo a b, ∫ s in Ioo c t, f s x = t - G x := by
    intro x hx
    have hcx : c ≤ G x := (hG.quantile_le_iff hcm).mp hx.1.le
    have hxt : G x < t := hG.apply_lt_of_lt_quantile htm hx.2
    have e : (fun s => f s x) = (Ioi (G x)).indicator (fun _ => (1 : ℝ)) := by
      funext s
      by_cases hs : G x < s
      · rw [indicator_of_mem (show s ∈ Ioi (G x) from hs)]
        simp [hf, hs]
      · rw [indicator_of_notMem (show s ∉ Ioi (G x) from hs)]
        simp [hf, hs]
    have hset : Ioo c t ∩ Ioi (G x) = Ioo (G x) t := by
      ext s
      simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
      constructor
      · rintro ⟨⟨-, h2⟩, h3⟩
        exact ⟨h3, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨hcx.trans_lt h1, h2⟩, h1⟩
    rw [e, setIntegral_indicator measurableSet_Ioi, hset, setIntegral_const,
      Real.volume_real_Ioo_of_le hxt.le, smul_eq_mul, mul_one]
  calc ∫ s in Ioo c t, (quantileFn G s - a)
      = ∫ s in Ioo c t, ∫ x in Ioo a b, f s x :=
        (setIntegral_congr_fun measurableSet_Ioo hin1).symm
    _ = ∫ x in Ioo a b, ∫ s in Ioo c t, f s x := integral_integral_swap hfi
    _ = ∫ x in Ioo a b, (t - G x) := setIntegral_congr_fun measurableSet_Ioo hin2

/-- For `c ≤ t` in `(0, 1)`:
`∫_c^t Q = K(Q(t)) - K(Q(c)) - (1 - t) Q(t) + (1 - c) Q(c)`. -/
theorem integral_quantileFn_eq (hG : IsCDF G) {c t : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hct : c ≤ t) :
    ∫ s in c..t, quantileFn G s = intSurvivalFn G (quantileFn G t) -
      intSurvivalFn G (quantileFn G c) - (1 - t) * quantileFn G t + (1 - c) * quantileFn G c := by
  have h := integral_quantileFn_sub hG hc.1 hct ht.2
  have hab : quantileFn G c ≤ quantileFn G t := hG.monotoneOn_quantile hc ht hct
  have hQi : IntervalIntegrable (quantileFn G) volume c t :=
    MonotoneOn.intervalIntegrable (hG.monotoneOn_quantile.mono (by
      rw [uIcc_of_le hct]
      exact Icc_subset_Ioo hc.1 ht.2))
  have hGi : IntervalIntegrable G volume (quantileFn G c) (quantileFn G t) :=
    hG.mono.intervalIntegrable
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hct,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_sub hQi intervalIntegrable_const,
    intervalIntegral.integral_sub intervalIntegrable_const hGi,
    intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul,
    smul_eq_mul] at h
  have hK := hG.intSurvivalFn_eq_add (quantileFn G c) (quantileFn G t)
  rw [intervalIntegral.integral_sub intervalIntegrable_const hGi, intervalIntegral.integral_const,
    smul_eq_mul] at hK
  linear_combination h - hK

/-- **The Mason–Shorack key function**: `K_MS(t) = K(Q(t)) - K(Q(c))` for `c, t ∈ (0, 1)`. -/
theorem kMS_eq (hG : IsCDF G) {c t : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    kMS G c t = intSurvivalFn G (quantileFn G t) - intSurvivalFn G (quantileFn G c) := by
  rcases le_total c t with hct | htc
  · rw [kMS, integral_quantileFn_eq hG hc ht hct]
    ring
  · rw [kMS, intervalIntegral.integral_symm, integral_quantileFn_eq hG ht hc htc]
    ring

end KeyFunction

/-- **The law of the key variable**: for `U` uniform on `(0, 1)`, `K_MS(U) + K(Q(c))` has the law
of `K(X₁)`; so the key variable has the law of `K(X₁)` up to an additive constant. -/
theorem map_kMS_add_eq {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    unifP.map (fun u => kMS (cdf μ) c u + intSurvivalFn (cdf μ) (quantileFn (cdf μ) c)) =
      μ.map (intSurvivalFn (cdf μ)) := by
  have hG := isCDF_cdf μ
  have hK : Measurable (intSurvivalFn (cdf μ)) := (continuous_intSurvivalFn_cdf μ).measurable
  have hae : (fun u => kMS (cdf μ) c u + intSurvivalFn (cdf μ) (quantileFn (cdf μ) c))
      =ᵐ[unifP] intSurvivalFn (cdf μ) ∘ quantileMk (cdf μ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hG.quantileFn_ae_eq_quantileMk]
      with u hu hq
    rw [kMS_eq hG hc hu, Function.comp_apply, ← hq]
    ring
  rw [Measure.map_congr hae, ← Measure.map_map hK (measurable_quantileMk _), map_quantileMk_cdf]

/-! ### The endpoint forces a finite variance -/

section Endpoint

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ}

/-- Under a finite mean, `W_n(1)` is the normalized centered sum, for every `n`. -/
theorem iqProc_one_eq_normSum (hX : IIDSample μ P X) (hμ : Integrable id μ) :
    (fun n ω => iqProc μ (fun i => X i ω) n 1) = normSum X (∫ ω, X 0 ω ∂P) := by
  have hm : ∫ ω, X 0 ω ∂P = ∫ y, y ∂μ := by
    have h := integral_map (μ := P) (hX.measurable 0).aemeasurable (f := fun y : ℝ => y)
      aestronglyMeasurable_id
    rw [← hX.map_eq, h]
  funext n ω
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [iqProc, normSum]
  · rw [iqProc_one_eq hμ _ hn, normSum, hm]

/-- **The endpoint value forces a finite variance**: under a finite mean, tightness of the
endpoint values `W_n(1)` forces `E X² < ∞`. -/
theorem memLp_two_of_isTightMeasureSet_iqProc_one (hX : IIDSample μ P X)
    (hμ : Integrable id μ)
    (ht : IsTightMeasureSet (range fun n => P.map (fun ω => iqProc μ (fun i => X i ω) n 1))) :
    MemLp id 2 μ := by
  have e := iqProc_one_eq_normSum hX hμ
  have ht' : IsTightMeasureSet
      (range fun n => P.map (normSum X (∫ ω, X 0 ω ∂P) n)) := by
    have h : (fun n => P.map (normSum X (∫ ω, X 0 ω ∂P) n)) =
        fun n => P.map (fun ω => iqProc μ (fun i => X i ω) n 1) :=
      funext fun n => congrArg (fun f => Measure.map f P) (congrFun e n).symm
    rw [h]
    exact ht
  have h2 := memLp_two_of_isTightMeasureSet hX.indep hX.identDistrib hX.measurable ht'
  rw [← hX.map_eq]
  exact (memLp_map_measure_iff aestronglyMeasurable_id (hX.measurable 0).aemeasurable).mpr h2

/-- **The endpoint value forces a finite variance, in the primitive-uniform norm**: under a
finite mean, tightness of `W_n` in `C([0, 1])` forces `E X² < ∞`, through the continuous linear
observable `f ↦ f(1)`. -/
theorem memLp_two_of_isTightMeasureSet_iqProcC (hX : IIDSample μ P X) (hμ : Integrable id μ)
    (ht : IsTightMeasureSet (range fun n => P.map (fun ω => iqProcC μ (fun i => X i ω) n))) :
    MemLp id 2 μ := by
  have h := IsTightMeasureSet.range_map_comp (f := fun g : C(unitInterval, ℝ) => g 1)
    (fun n => measurable_iqProcC hX.measurable μ n) ht
    (continuous_eval_const (1 : unitInterval))
  have e : ∀ n ω, iqProcC μ (fun i => X i ω) n 1 = iqProc μ (fun i => X i ω) n 1 := fun n ω => by
    rw [iqProcC_apply hμ, Set.Icc.coe_one]
  simp only [e] at h
  exact memLp_two_of_isTightMeasureSet_iqProc_one hX hμ h

end Endpoint

/-! ### Consequences for two examples -/

/-- **Infinite variance in the `2/3`-moment example**: for the law `lawQ q`, `E X² = ∞` (the mean
is already infinite). -/
theorem not_memLp_two_lawQ (q : ℝ) : ¬ MemLp id 2 (NoTwoThirds.lawQ q) := fun h =>
  NoTwoThirds.not_integrable_lawQ q (h.integrable one_le_two)

/-- **No deterministic recentering makes the endpoint tight** in the one-sided example: for an
i.i.d. sample from `lawX`, `U_n(1) - c_n` is not tight, for every deterministic sequence `c_n`. -/
theorem not_isTightMeasureSet_endpoint_sub {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : IIDSample OneSided.lawX P X) (c : ℕ → ℝ) :
    ¬ IsTightMeasureSet (range fun n =>
      P.map (fun ω => primL1 (iqProcL1 OneSided.lawX (fun i => X i ω) n) 1 - c n)) := by
  intro ht
  obtain ⟨-, -, -, -, -, -, hc⟩ := OneSided.one_sided_endpoint hX
  have hm : ∀ n, Measurable fun ω => primL1 (iqProcL1 OneSided.lawX (fun i => X i ω) n) 1 - c n :=
    fun n => ((continuous_eval_const (1 : unitInterval)).measurable.comp
      (measurable_primL1_iqProcL1 _ hX.measurable n)).sub_const _
  obtain ⟨M, hM⟩ := exists_bound_of_isTightMeasureSet hm ht (1 / 48) (by norm_num)
  obtain ⟨n, hn⟩ := (hc c (max M 1) (by positivity) (1 / 48) (by norm_num)).exists
  have hle : P.real {ω | max M 1 <
      |primL1 (iqProcL1 OneSided.lawX (fun i => X i ω) n) 1 - c n|} ≤ 1 / 48 :=
    (measureReal_mono fun ω hω => lt_of_le_of_lt (le_max_left M 1) hω).trans (hM n)
  linarith

end QuantileProcess.IntegratedQuantile
