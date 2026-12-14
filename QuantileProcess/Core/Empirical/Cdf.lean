/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.Core.Cdf.Quantile
import QuantileProcess.Core.Empirical.Defs
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UnitInterval
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The empirical cdf and its quantile

For data `x : ℕ → ℝ` and a sample size `n`:

* `isCDF_empCdf`, `isIntegrableCDF_empCdf`: for `n ≥ 1`, `F_n` is an integrable cdf.
* `inf'_le_quantile_empCdf`, `quantile_empCdf_le_sup'`: on `(0, 1]` the empirical quantile lies
  between the smallest and the largest data point.
* `abs_quantile_empCdf_sub_le`: the empirical quantile is `1`-Lipschitz in the data, uniformly
  in `u ∈ (0, 1]`.
* `empIntQuantileC x n ∈ C([0, 1], ℝ)`, the bundled `GL_n`, and `continuous_empIntQuantileC`:
  it depends continuously on `x` in the product topology.
* `intQuantileFn_empCdf_one`: `∫_0^1 Q_n = n⁻¹ ∑_{i<n} x i`.
-/

namespace QuantileProcess.Core

open Set Filter Topology MeasureTheory
open scoped ENNReal

variable {x y : ℕ → ℝ} {n : ℕ} {a b t u ε : ℝ}

/-! ### The empirical cdf -/

@[simp] theorem empCdf_zero (x : ℕ → ℝ) (t : ℝ) : empCdf x 0 t = 0 := by simp [empCdf]

theorem empCdf_eq_zero_of_lt (h : ∀ i < n, t < x i) : empCdf x n t = 0 := by
  rw [empCdf, Finset.sum_eq_zero fun i hi => by simp [not_le.mpr (h i (Finset.mem_range.mp hi))],
    mul_zero]

theorem empCdf_eq_one_of_le (hn : 0 < n) (h : ∀ i < n, x i ≤ t) : empCdf x n t = 1 := by
  rw [empCdf, Finset.sum_congr rfl fun i hi =>
    (show (if x i ≤ t then (1 : ℝ) else 0) = 1 by simp [h i (Finset.mem_range.mp hi)])]
  simp [hn.ne']

/-- Shifting the data by at most `ε` to the left shifts the empirical cdf by at most `ε`. -/
theorem empCdf_le_empCdf_add (h : ∀ i < n, x i ≤ y i + ε) (t : ℝ) :
    empCdf y n t ≤ empCdf x n (t + ε) := by
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (by positivity)
  have := h i (Finset.mem_range.mp hi)
  split_ifs with h1 h2 <;> first | exact (h2 (by linarith)).elim | norm_num

theorem monotone_empCdf (x : ℕ → ℝ) (n : ℕ) : Monotone (empCdf x n) := fun s t hst => by
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  split_ifs with h1 h2 <;> first | exact (h2 (h1.trans hst)).elim | norm_num

theorem continuousWithinAt_indicator_Ici (c t : ℝ) :
    ContinuousWithinAt (fun s : ℝ => if c ≤ s then (1 : ℝ) else 0) (Ici t) t := by
  by_cases h : c ≤ t
  · exact (continuousWithinAt_const (b := (1 : ℝ))).congr (fun s hs => by simp [h.trans hs])
      (by simp [h])
  · refine ((continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) t).congr ?_)
      |>.continuousWithinAt
    filter_upwards [Iio_mem_nhds (not_le.mp h)] with s hs
    simp [not_le.mpr (show s < c from hs)]

/-- For `n ≥ 1`, the empirical cdf is a cdf. -/
theorem isCDF_empCdf (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) : IsCDF (empCdf x n) where
  mono := monotone_empCdf x n
  rightCts t := tendsto_const_nhds.mul
    (tendsto_finsetSum _ fun i _ => continuousWithinAt_indicator_Ici (x i) t)
  tendsto_atBot := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(Filter.eventually_all_finset (Finset.range n)).2
      fun i _ => eventually_lt_atBot (x i)] with t ht
    exact (empCdf_eq_zero_of_lt fun i hi => ht i (Finset.mem_range.mpr hi)).symm
  tendsto_atTop := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(Filter.eventually_all_finset (Finset.range n)).2
      fun i _ => eventually_ge_atTop (x i)] with t ht
    exact (empCdf_eq_one_of_le hn fun i hi => ht i (Finset.mem_range.mpr hi)).symm

/-! ### The empirical quantile -/

/-- For `n = 0`, `empCdf x 0 = 0` and its left quantile vanishes identically. -/
@[simp] theorem quantile_empCdf_zero (x : ℕ → ℝ) (u : ℝ) : quantileFn (empCdf x 0) u = 0 := by
  simp only [quantileFn, empCdf_zero]
  by_cases hu : u ≤ 0
  · simp [hu]
  · simp [hu, Real.sInf_empty]

/-- The Galois connection for the empirical cdf, on `(0, 1]`. -/
theorem quantile_empCdf_le_iff (hn : 0 < n) (hu : u ∈ Ioc 0 1) :
    quantileFn (empCdf x n) u ≤ t ↔ u ≤ empCdf x n t := by
  have hG := isCDF_empCdf x hn
  have hne : {s | u ≤ empCdf x n s}.Nonempty :=
    ⟨(Finset.range n).sup' (Finset.nonempty_range_iff.mpr hn.ne') x, by
      rw [mem_ofPred_eq, empCdf_eq_one_of_le hn fun i hi => Finset.le_sup' x
        (Finset.mem_range.mpr hi)]
      exact hu.2⟩
  constructor
  · intro ht
    refine le_trans ?_ (hG.mono ht)
    have hc : ContinuousWithinAt (empCdf x n) (Ioi (quantileFn (empCdf x n) u))
        (quantileFn (empCdf x n) u) := (hG.rightCts _).mono Ioi_subset_Ici_self
    refine ge_of_tendsto hc (eventually_nhdsWithin_of_forall fun s hs => ?_)
    obtain ⟨r, hr, hrs⟩ := exists_lt_of_csInf_lt hne hs
    exact hr.trans (hG.mono hrs.le)
  · exact fun ht => csInf_le (hG.bddBelow hu.1) ht

theorem quantile_empCdf_le_sup' (hn : 0 < n) (hu : u ∈ Ioc 0 1) :
    quantileFn (empCdf x n) u ≤ (Finset.range n).sup' (Finset.nonempty_range_iff.mpr hn.ne') x :=
  (quantile_empCdf_le_iff hn hu).mpr <| by
    rw [empCdf_eq_one_of_le hn fun i hi => Finset.le_sup' x (Finset.mem_range.mpr hi)]
    exact hu.2

theorem inf'_le_quantile_empCdf (hn : 0 < n) (hu : u ∈ Ioc 0 1) :
    (Finset.range n).inf' (Finset.nonempty_range_iff.mpr hn.ne') x ≤ quantileFn (empCdf x n) u := by
  by_contra h
  have h1 := (quantile_empCdf_le_iff (x := x) hn hu).mp le_rfl
  rw [empCdf_eq_zero_of_lt fun i hi =>
    (not_le.mp h).trans_le (Finset.inf'_le x (Finset.mem_range.mpr hi))] at h1
  exact absurd hu.1 (not_lt.mpr h1)

theorem abs_quantile_empCdf_le (hn : 0 < n) (hu : u ∈ Ioc 0 1) :
    |quantileFn (empCdf x n) u| ≤ ∑ i ∈ Finset.range n, |x i| := by
  have hle : ∀ i ∈ Finset.range n, |x i| ≤ ∑ j ∈ Finset.range n, |x j| :=
    fun i hi => Finset.single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg _) hi
  refine abs_le.mpr ⟨?_, ?_⟩
  · refine le_trans ?_ (inf'_le_quantile_empCdf hn hu)
    exact Finset.le_inf' _ _ fun i hi => by linarith [hle i hi, neg_abs_le (x i)]
  · refine (quantile_empCdf_le_sup' hn hu).trans ?_
    exact Finset.sup'_le _ _ fun i hi => (le_abs_self _).trans (hle i hi)

theorem monotoneOn_quantile_empCdf (hn : 0 < n) : MonotoneOn (quantileFn (empCdf x n)) (Ioc 0 1) :=
  fun _ hu _ hv huv =>
    (quantile_empCdf_le_iff hn hu).mpr
      (huv.trans ((quantile_empCdf_le_iff (x := x) hn hv).mp le_rfl))

/-- **Lipschitz dependence on the data**: if `|x i - y i| ≤ ε` for `i < n`, the empirical
quantiles differ by at most `ε` on `(0, 1]`. -/
theorem abs_quantile_empCdf_sub_le (hn : 0 < n) (hu : u ∈ Ioc 0 1)
    (h : ∀ i < n, |x i - y i| ≤ ε) :
    |quantileFn (empCdf x n) u - quantileFn (empCdf y n) u| ≤ ε := by
  have key : ∀ x y : ℕ → ℝ, (∀ i < n, |x i - y i| ≤ ε) →
      quantileFn (empCdf x n) u ≤ quantileFn (empCdf y n) u + ε := fun x y h =>
    (quantile_empCdf_le_iff hn hu).mpr <| ((quantile_empCdf_le_iff (x := y) hn hu).mp le_rfl).trans <|
      empCdf_le_empCdf_add (fun i hi => by linarith [(abs_le.mp (h i hi)).2]) _
  have h1 := key x y h
  have h2 := key y x fun i hi => abs_sub_comm (x i) (y i) ▸ h i hi
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-! ### Integrability -/

theorem integrableOn_quantile_empCdf (x : ℕ → ℝ) (n : ℕ) :
    IntegrableOn (quantileFn (empCdf x n)) (Ioc 0 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : quantileFn (empCdf x 0) = fun _ => 0 := funext (quantile_empCdf_zero x)
    rw [h0]
    exact integrableOn_zero
  · exact Integrable.of_bound
      (aemeasurable_restrict_of_monotoneOn measurableSet_Ioc
        (monotoneOn_quantile_empCdf hn)).aestronglyMeasurable
      (∑ i ∈ Finset.range n, |x i|)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ hu => abs_quantile_empCdf_le hn hu)

/-- For `n ≥ 1`, the empirical cdf lies in `𝔻¹`. -/
theorem isIntegrableCDF_empCdf (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) : IsIntegrableCDF (empCdf x n) :=
  ⟨isCDF_empCdf x hn, (integrableOn_quantile_empCdf x n).mono_set Ioo_subset_Ioc_self⟩

theorem intervalIntegrable_quantile_empCdf (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    IntervalIntegrable (quantileFn (empCdf x n)) volume 0 u :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hu0).mpr
    ((integrableOn_quantile_empCdf x n).mono_set (Ioc_subset_Ioc_right hu1))

/-! ### The integrated empirical quantile -/

/-- If `|x i - y i| ≤ ε` for `i < n`, the integrated empirical quantiles differ by at most `ε`
on `[0, 1]`. -/
theorem abs_intQuantileFn_empCdf_sub_le (hn : 0 < n) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (h : ∀ i < n, |x i - y i| ≤ ε) :
    |intQuantileFn (empCdf x n) u - intQuantileFn (empCdf y n) u| ≤ ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h 0 hn)
  rw [intQuantileFn, intQuantileFn, ← intervalIntegral.integral_sub
    (intervalIntegrable_quantile_empCdf hu0 hu1) (intervalIntegrable_quantile_empCdf hu0 hu1)]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := u) (C := ε)
    (f := fun v => quantileFn (empCdf x n) v - quantileFn (empCdf y n) v) fun v hv => by
      rw [uIoc_of_le hu0] at hv
      rw [Real.norm_eq_abs]
      exact abs_quantile_empCdf_sub_le hn ⟨hv.1, hv.2.trans hu1⟩ h
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hu0] at hb
  exact hb.trans (mul_le_of_le_one_right hε hu1)

/-- The integrated empirical quantile `u ↦ ∫_0^u (empCdf x n)⁻¹` as an element of
`C([0, 1], ℝ)`. -/
noncomputable def empIntQuantileC (x : ℕ → ℝ) (n : ℕ) : C(unitInterval, ℝ) where
  toFun u := intQuantileFn (empCdf x n) u
  continuous_toFun := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := 1)
      (f := quantileFn (empCdf x n)) (by
        rw [uIcc_of_le zero_le_one]
        exact (integrableOn_Icc_iff_integrableOn_Ioc).mpr (integrableOn_quantile_empCdf x n))
    rw [uIcc_of_le zero_le_one] at h
    exact h.comp_continuous continuous_subtype_val fun u => u.2

@[simp] theorem empIntQuantileC_apply (x : ℕ → ℝ) (n : ℕ) (u : unitInterval) :
    empIntQuantileC x n u = intQuantileFn (empCdf x n) u := rfl

/-- The integrated empirical quantile depends continuously on the data, with the product
topology on `ℕ → ℝ` and the uniform norm on `C([0, 1], ℝ)`. -/
theorem continuous_empIntQuantileC (n : ℕ) : Continuous (fun x => empIntQuantileC x n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : (fun x => empIntQuantileC x 0) = fun _ => 0 := funext fun x => by
      ext u
      simp [empIntQuantileC_apply, intQuantileFn]
    rw [h0]
    exact continuous_const
  refine continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hev : ∀ᶠ y in 𝓝 x, ∀ i ∈ Finset.range n, |y i - x i| ≤ ε / 2 := by
    refine (Filter.eventually_all_finset _).2 fun i _ => ?_
    refine ((continuous_apply i).continuousAt.eventually_mem
      (Metric.closedBall_mem_nhds (x i) (half_pos hε))).mono fun y hy => ?_
    simpa [Metric.mem_closedBall, Real.dist_eq] using hy
  filter_upwards [hev] with y hy
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  refine (ContinuousMap.norm_le _ (half_pos hε).le).mpr fun u => ?_
  rw [ContinuousMap.sub_apply, empIntQuantileC_apply, empIntQuantileC_apply, Real.norm_eq_abs]
  exact abs_intQuantileFn_empCdf_sub_le hn u.2.1 u.2.2 fun i hi => hy i (Finset.mem_range.mpr hi)

/-! ### The mean identity -/

/-- **The mean identity**: `∫_0^1 (empCdf x n)⁻¹ = n⁻¹ ∑_{i<n} x i`. The image of Lebesgue
measure on `(0, 1]` under the empirical quantile has cdf `empCdf x n`, so it is the empirical
measure `n⁻¹ ∑_{i<n} δ_{x i}`. -/
theorem intQuantileFn_empCdf_one (hn : 0 < n) :
    intQuantileFn (empCdf x n) 1 = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, x i := by
  set Q := quantileFn (empCdf x n)
  set μ : Measure ℝ := volume.restrict (Ioc 0 1)
  have hQ : AEMeasurable Q μ :=
    aemeasurable_restrict_of_monotoneOn measurableSet_Ioc (monotoneOn_quantile_empCdf hn)
  set E : Measure ℝ := (n : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, Measure.dirac (x i)
  have hmap : μ.map Q = E := by
    refine Measure.ext_of_Iic _ _ fun t => ?_
    rw [Measure.map_apply_of_aemeasurable hQ measurableSet_Iic,
      Measure.restrict_apply' measurableSet_Ioc]
    have hset : Q ⁻¹' Iic t ∩ Ioc 0 1 = Ioc 0 (empCdf x n t) := by
      ext v
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h2, (quantile_empCdf_le_iff hn ⟨h2, h3⟩).mp h1⟩
      · rintro ⟨h2, h1⟩
        have h3 : v ≤ 1 := h1.trans ((isCDF_empCdf x hn).le_one t)
        exact ⟨(quantile_empCdf_le_iff hn ⟨h2, h3⟩).mpr h1, h2, h3⟩
    rw [hset, Real.volume_Ioc, sub_zero]
    simp only [E, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
      Measure.dirac_apply' _ measurableSet_Iic, smul_eq_mul]
    rw [empCdf, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos (by exact_mod_cast hn), ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg fun i _ => by split_ifs <;> norm_num]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : x i ≤ t <;> simp [h]
  have h1 : ∫ v, Q v ∂μ = ∫ y, y ∂E := by
    rw [← hmap]
    exact (integral_map (f := id) hQ aestronglyMeasurable_id).symm
  rw [intQuantileFn, intervalIntegral.integral_of_le zero_le_one]
  change ∫ v, Q v ∂μ = _
  rw [h1, integral_smul_measure, integral_finsetSum_measure fun i _ => integrable_dirac (by simp)]
  simp [integral_dirac, ENNReal.toReal_inv]

theorem empCdf_nonneg (x : ℕ → ℝ) (n : ℕ) (t : ℝ) : 0 ≤ empCdf x n t :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num)

theorem empCdf_le_one (x : ℕ → ℝ) (n : ℕ) (t : ℝ) : empCdf x n t ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [empCdf]
  · exact (isCDF_empCdf x hn).le_one t

/-- The empirical cdf is jointly measurable in the sample and the argument. -/
theorem measurable_empCdf_uncurry {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (n : ℕ) :
    Measurable fun p : Ω × ℝ => empCdf (fun i => X i p.1) n p.2 := by
  unfold empCdf
  exact (Finset.measurable_sum _ fun i _ => Measurable.ite
    (measurableSet_le ((hX i).comp measurable_fst) measurable_snd) measurable_const
    measurable_const).const_mul _

theorem empCdf_congr {a b : ℕ → ℝ} {n : ℕ} (h : ∀ i < n, a i = b i) :
    empCdf a n = empCdf b n := by
  funext t
  unfold empCdf
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

/-! ### Order statistics and the empirical quantile -/

/-- The order statistics of `x 0, …, x (n - 1)`, indexed from `0`: `orderStat x n k = X_{k+1:n}`
for `k < n` (and `0` for `k ≥ n`). -/
noncomputable def orderStat (x : ℕ → ℝ) (n k : ℕ) : ℝ :=
  if h : k < n then x (Tuple.sort (fun i : Fin n => x i) ⟨k, h⟩) else 0

theorem monotone_sorted (x : ℕ → ℝ) (n : ℕ) :
    Monotone fun k : Fin n => x (Tuple.sort (fun i : Fin n => x i) k) :=
  Tuple.monotone_sort (fun i : Fin n => x i)

theorem empCdf_eq_sorted (x : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    empCdf x n t = (n : ℝ)⁻¹ * ∑ k : Fin n,
      if x (Tuple.sort (fun i : Fin n => x i) k) ≤ t then 1 else 0 := by
  rw [empCdf, ← Fin.sum_univ_eq_sum_range (fun i => if x i ≤ t then (1 : ℝ) else 0) n]
  congr 1
  exact (Equiv.sum_comp (Tuple.sort (fun i : Fin n => x i))
    (fun i : Fin n => if x i ≤ t then (1 : ℝ) else 0)).symm

/-- `∑_{k<n} X_{k+1:n} = ∑_{i<n} X_i`. -/
theorem sum_orderStat (x : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, orderStat x n k = ∑ i ∈ Finset.range n, x i := by
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  simp only [orderStat, Fin.is_lt, ↓reduceDIte, Fin.eta]
  exact Equiv.sum_comp (Tuple.sort (fun i : Fin n => x i)) (fun i : Fin n => x i)

/-- The empirical quantile is the order statistic `X_{k+1:n}` on `(k/n, (k+1)/n]`. -/
theorem quantileFn_empCdf_eq_orderStat {x : ℕ → ℝ} {n k : ℕ} (hk : k < n) {u : ℝ}
    (hu : u ∈ Ioc ((k : ℝ) / n) (((k : ℝ) + 1) / n)) :
    quantileFn (empCdf x n) u = orderStat x n k := by
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hu0 : 0 < u := lt_of_le_of_lt (by positivity) hu.1
  have hu1 : u ≤ 1 := hu.2.trans (by
    rw [div_le_one hn']
    exact_mod_cast hk)
  have hmono := monotone_sorted x n
  simp only [orderStat, hk, ↓reduceDIte]
  set σ := Tuple.sort (fun i : Fin n => x i)
  set kk : Fin n := ⟨k, hk⟩
  apply le_antisymm
  · rw [quantile_empCdf_le_iff hn ⟨hu0, hu1⟩, empCdf_eq_sorted]
    refine hu.2.trans ?_
    rw [div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.sum_boole]
    have hsub : Finset.Iic kk ⊆ Finset.univ.filter (fun j => x (σ j) ≤ x (σ kk)) :=
      fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hmono (Finset.mem_Iic.mp hj)
    have hc := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hc
    exact_mod_cast hc
  · by_contra hlt0
    have hlt := not_le.mp hlt0
    have h1 := (quantile_empCdf_le_iff (x := x) hn ⟨hu0, hu1⟩).mp le_rfl
    rw [empCdf_eq_sorted] at h1
    have hS : ∑ j : Fin n, (if x (σ j) ≤ quantileFn (empCdf x n) u then (1 : ℝ) else 0) ≤ k := by
      rw [Finset.sum_boole]
      have hsub : Finset.univ.filter (fun j => x (σ j) ≤ quantileFn (empCdf x n) u) ⊆
          Finset.Iio kk := fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [Finset.mem_Iio]
        by_contra hjk0
        have hjk := not_lt.mp hjk0
        exact lt_irrefl _ ((hmono hjk).trans_lt (hj.trans_lt hlt))
      have hc := Finset.card_le_card hsub
      rw [Fin.card_Iio] at hc
      exact_mod_cast hc
    have h2 := mul_le_mul_of_nonneg_left hS (inv_nonneg.mpr hn'.le)
    have h3 : (n : ℝ)⁻¹ * k = k / n := by ring
    linarith [hu.1]

end QuantileProcess.Core
