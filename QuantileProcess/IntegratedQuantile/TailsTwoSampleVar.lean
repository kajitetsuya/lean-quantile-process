/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.TailsTwoSampleDet
import QuantileProcess.IntegratedQuantile.TailsRemainder
import QuantileProcess.IntegratedQuantile.TailsKMoment
import QuantileProcess.Core.Empirical.Sample
import Mathlib.Probability.Moments.Variance

/-!
# Two samples: the conditional variance diverges

For an i.i.d. sequence `X` with law `μ`, cdf `F` and `K = intSurvivalFn F`, with
`E[K(X_1)²] = ∞` (that is, `K ∉ L²(μ)`), the conditional variance
`V_n = condVar n (X_·) = n⁻¹ ∑_{i<n} Δ_i²` of the two-sample comparison tends to infinity in
probability: `P(V_n ≤ L) → 0` for every `L`.

Proof (using `|K(x)| ≤ |x|`). Fix `M`. With `E_i = {|X_i| ≤ M, |X_{n+i}| ≤ M}` and
`δ_n = ∫_{-M}^M |H_n - F|`, `|Δ_i - (K(X_i) - K(X_{n+i}))| ≤ 2δ_n` and
`|K(X_i) - K(X_{n+i})| ≤ 2M` on `E_i`, so
`V_n ≥ n⁻¹ ∑_{i<n} (K(X_i) - K(X_{n+i}))² 1_{E_i} - 8 M δ_n`.
* The average is of `n` independent bounded variables with mean
  `v_M = E[(K(X_1) - K(X_2))² 1{|X_1| ≤ M, |X_2| ≤ M}]`, so it is close to `v_M` with
  probability tending to one (Chebyshev).
* `E δ_n → 0`, since `E (F_n(t) - F(t))² = F(t)(1 - F(t))/n` for both samples.
* `v_M ↑ ∞` as `M → ∞` by monotone convergence, since `E[(K(X_1) - K(X_2))²] = ∞` when
  `E[K(X_1)²] = ∞`.

Main steps:
* `truncSqDiff_sub_le_pairDiff_sq`, `condVar_ge`: the deterministic lower bound for `V_n`.
* `measure_abs_avg_truncSqDiff_sub_ge_le`: Chebyshev for the truncated average.
* `measure_integral_abs_poolCdf_sub_ge_le`: `P(δ_n ≥ s) ≤ 2M/(s√n)`.
* `tendsto_ofReal_truncMean`: `v_M → ∞`.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

/-! ### The truncated squared difference -/

/-- `(K a - K b)² 1{|a| ≤ M, |b| ≤ M}`. -/
noncomputable def truncSqDiff (K : ℝ → ℝ) (M : ℝ) (p : ℝ × ℝ) : ℝ :=
  if |p.1| ≤ M ∧ |p.2| ≤ M then (K p.1 - K p.2) ^ 2 else 0

theorem truncSqDiff_nonneg (K : ℝ → ℝ) (M : ℝ) (p : ℝ × ℝ) : 0 ≤ truncSqDiff K M p := by
  unfold truncSqDiff
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

theorem truncSqDiff_le {F : ℝ → ℝ} (hF : IsCDF F) {M : ℝ} (p : ℝ × ℝ) :
    truncSqDiff (intSurvivalFn F) M p ≤ 4 * M ^ 2 := by
  unfold truncSqDiff
  split_ifs with h
  · have h1 := (hF.abs_intSurvivalFn_le_abs p.1).trans h.1
    have h2 := (hF.abs_intSurvivalFn_le_abs p.2).trans h.2
    have hd : |intSurvivalFn F p.1 - intSurvivalFn F p.2| ≤ 2 * M :=
      (abs_sub _ _).trans (by linarith)
    have := abs_le.mp hd
    nlinarith
  · positivity

theorem measurable_truncSqDiff {K : ℝ → ℝ} (hK : Measurable K) (M : ℝ) :
    Measurable (truncSqDiff K M) := by
  unfold truncSqDiff
  refine Measurable.ite ?_ (((hK.comp measurable_fst).sub (hK.comp measurable_snd)).pow_const 2)
    measurable_const
  exact (measurableSet_le (continuous_abs.measurable.comp measurable_fst) measurable_const).inter
    (measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const)

/-! ### The deterministic lower bound -/

private theorem sq_sub_le_sq_sub {a b c d δ M : ℝ} (h1 : |a - c| ≤ δ) (h2 : |b - d| ≤ δ)
    (hc : |c| ≤ M) (hd : |d| ≤ M) :
    (c - d) ^ 2 - 8 * M * δ ≤ (a - b) ^ 2 := by
  have hcd : |c - d| ≤ 2 * M := (abs_sub _ _).trans (by linarith)
  have huw : |(a - c) - (b - d)| ≤ 2 * δ := (abs_sub _ _).trans (by linarith)
  have hp : |(c - d) * ((a - c) - (b - d))| ≤ 2 * M * (2 * δ) := by
    rw [abs_mul]
    exact mul_le_mul hcd huw (abs_nonneg _) ((abs_nonneg _).trans hcd)
  have hq := neg_abs_le ((c - d) * ((a - c) - (b - d)))
  nlinarith [sq_nonneg ((a - c) - (b - d))]

/-- `Δ_i² ≥ (K(x_i) - K(x'_i))² 1_{E_i} - 8 M δ`. -/
theorem truncSqDiff_sub_le_pairDiff_sq {F : ℝ → ℝ} (hF : IsCDF F) {M : ℝ} (hM : 0 ≤ M)
    (x x' : ℕ → ℝ) (n i : ℕ) :
    truncSqDiff (intSurvivalFn F) M (x i, x' i) - 8 * M * ∫ t in -M..M, |poolCdf x x' n t - F t| ≤
      pairDiff x x' n i ^ 2 := by
  have hδ0 : 0 ≤ ∫ t in -M..M, |poolCdf x x' n t - F t| :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ => abs_nonneg _
  unfold truncSqDiff
  split_ifs with h
  · obtain ⟨ha, hb⟩ := h
    exact sq_sub_le_sq_sub (abs_intSurvivalFn_poolCdf_sub_le hF x x' n ha)
      (abs_intSurvivalFn_poolCdf_sub_le hF x x' n hb) ((hF.abs_intSurvivalFn_le_abs _).trans ha)
      ((hF.abs_intSurvivalFn_le_abs _).trans hb)
  · nlinarith [sq_nonneg (pairDiff x x' n i), mul_nonneg hM hδ0]

/-- `V_n ≥ n⁻¹ ∑_{i<n} (K(z_i) - K(z_{n+i}))² 1_{E_i} - 8 M δ_n`. -/
theorem condVar_ge {F : ℝ → ℝ} (hF : IsCDF F) {M : ℝ} (hM : 0 ≤ M) {n : ℕ} (hn : 0 < n)
    (z : ℕ → ℝ) :
    (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, truncSqDiff (intSurvivalFn F) M (z i, z (n + i)) -
        8 * M * ∫ t in -M..M, |poolCdf z (fun j => z (n + j)) n t - F t| ≤ condVar n z := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.range n) =>
    truncSqDiff_sub_le_pairDiff_sq hF hM z (fun j => z (n + j)) n i
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  have := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hnR.le)
  rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hnR.ne', one_mul] at this
  exact this

/-! ### `δ_n → 0` in probability -/

section Prob

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} {X : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- `ω ↦ F_n(t)` is measurable for a measurable sample. -/
theorem measurable_empCdf_apply (hX : ∀ i, Measurable (X i)) (n : ℕ) (t : ℝ) :
    Measurable fun ω => empCdf (fun i => X i ω) n t := by
  unfold empCdf
  exact measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    Measurable.ite (measurableSet_le (hX i) measurable_const) measurable_const measurable_const)

omit [IsProbabilityMeasure P] in
/-- The second sample `X_n, X_{n+1}, …` is again an i.i.d. sample with law `μ`. -/
theorem _root_.QuantileProcess.Core.IIDSample.shift (hX : IIDSample μ P X) (n : ℕ) :
    IIDSample μ P (fun i => X (n + i)) where
  measurable i := hX.measurable (n + i)
  indep := hX.indep.precomp (add_right_injective n)
  identDistrib i := (hX.identDistrib (n + i)).trans (hX.identDistrib (n + 0)).symm
  map_eq := hX.map_eq_of n

/-- `E[n (F_n(t) - F(t))²] ≤ 1` for an i.i.d. sample `Y` with law `μ`. -/
theorem lintegral_ofReal_mul_sq_empCdf_sub_le {Y : ℕ → Ω → ℝ} (hY : IIDSample μ P Y) {n : ℕ}
    (hn : 0 < n) (t : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (n * (empCdf (fun i => Y i ω) n t - cdf μ t) ^ 2) ∂P ≤ 1 := by
  have := hY.isProbabilityMeasure
  have hb := isCDF_cdf μ
  have h := lintegral_empProc_sq hY hn t
  have he : ∀ ω, empProc μ (fun i => Y i ω) n t ^ 2 =
      n * (empCdf (fun i => Y i ω) n t - cdf μ t) ^ 2 := by
    intro ω
    rw [empProc, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp_rw [he] at h
  rw [h]
  exact ENNReal.ofReal_le_one.mpr (by nlinarith [hb.nonneg t, hb.le_one t])

private theorem abs_avg_le {e1 e2 : ℝ} {n : ℕ} (hn : 0 < n) :
    |(e1 + e2) / 2| ≤ (√(n : ℝ))⁻¹ / 4 * (n * e1 ^ 2 + n * e2 ^ 2 + 2) := by
  have hr : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hr2 : (n : ℝ) = √(n : ℝ) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
  obtain ⟨r, hrdef⟩ : ∃ r, r = √(n : ℝ) := ⟨_, rfl⟩
  rw [← hrdef] at hr hr2 ⊢
  rw [hr2]
  have h1 : |(e1 + e2) / 2| ≤ (|e1| + |e2|) / 2 := by
    rw [abs_div, abs_two]
    gcongr
    exact abs_add_le _ _
  have k1 : (r * |e1|) ^ 2 = r ^ 2 * e1 ^ 2 := by rw [mul_pow, sq_abs]
  have k2 : (r * |e2|) ^ 2 = r ^ 2 * e2 ^ 2 := by rw [mul_pow, sq_abs]
  have key : |(e1 + e2) / 2| * (4 * r) ≤ r ^ 2 * e1 ^ 2 + r ^ 2 * e2 ^ 2 + 2 := by
    have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 4 * r)
    nlinarith [sq_nonneg (r * |e1| - 1), sq_nonneg (r * |e2| - 1)]
  rw [show r⁻¹ / 4 * (r ^ 2 * e1 ^ 2 + r ^ 2 * e2 ^ 2 + 2) =
      (r ^ 2 * e1 ^ 2 + r ^ 2 * e2 ^ 2 + 2) / (4 * r) by field_simp]
  rw [le_div_iff₀ (by positivity)]
  exact key

/-- `P(δ_n ≥ s) ≤ 2M / (s √n)`. -/
theorem measure_integral_abs_poolCdf_sub_ge_le (hX : IIDSample μ P X) {n : ℕ} (hn : 0 < n)
    {M : ℝ} (hM : 0 ≤ M) {s : ℝ} (hs : 0 < s) :
    P {ω | s ≤ ∫ t in -M..M,
        |poolCdf (fun j => X j ω) (fun j => X (n + j) ω) n t - cdf μ t|} ≤
      ENNReal.ofReal (2 * M / s * (√(n : ℝ))⁻¹) := by
  have := hX.isProbabilityMeasure
  have hF := isCDF_cdf μ
  have hX' : ∀ i, Measurable (X (n + i)) := fun i => hX.measurable _
  have hpool : ∀ ω t, poolCdf (fun j => X j ω) (fun j => X (n + j) ω) n t - cdf μ t =
      ((empCdf (fun j => X j ω) n t - cdf μ t) +
        (empCdf (fun j => X (n + j) ω) n t - cdf μ t)) / 2 := by
    intro ω t
    unfold poolCdf
    ring
  have hhm : Measurable fun p : Ω × ℝ => ENNReal.ofReal
      |poolCdf (fun j => X j p.1) (fun j => X (n + j) p.1) n p.2 - cdf μ p.2| := by
    have h1 := Core.measurable_empCdf_uncurry hX.measurable n
    have h2 := Core.measurable_empCdf_uncurry (X := fun i => X (n + i)) hX' n
    unfold poolCdf
    exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      (((h1.add h2).div_const 2).sub (hF.mono.measurable.comp measurable_snd)))
  -- the expectation of `|H_n(t) - F(t)|`
  have hpt : ∀ t, ∫⁻ ω, ENNReal.ofReal
      |poolCdf (fun j => X j ω) (fun j => X (n + j) ω) n t - cdf μ t| ∂P ≤
      ENNReal.ofReal (√(n : ℝ))⁻¹ := by
    intro t
    have hA : Measurable fun ω => ENNReal.ofReal
        (n * (empCdf (fun i => X i ω) n t - cdf μ t) ^ 2) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul
        (((measurable_empCdf_apply hX.measurable n t).sub measurable_const).pow_const 2))
    have hB : Measurable fun ω => ENNReal.ofReal
        (n * (empCdf (fun i => X (n + i) ω) n t - cdf μ t) ^ 2) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul
        (((measurable_empCdf_apply (X := fun i => X (n + i)) hX' n t).sub
          measurable_const).pow_const 2))
    have hle : ∀ ω, ENNReal.ofReal
        |poolCdf (fun j => X j ω) (fun j => X (n + j) ω) n t - cdf μ t| ≤
        ENNReal.ofReal ((√(n : ℝ))⁻¹ / 4) *
          (ENNReal.ofReal (n * (empCdf (fun i => X i ω) n t - cdf μ t) ^ 2) +
            ENNReal.ofReal (n * (empCdf (fun i => X (n + i) ω) n t - cdf μ t) ^ 2) +
            ENNReal.ofReal 2) := by
      intro ω
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hpool]
      exact abs_avg_le hn
    calc _ ≤ ∫⁻ ω, ENNReal.ofReal ((√(n : ℝ))⁻¹ / 4) *
          (ENNReal.ofReal (n * (empCdf (fun i => X i ω) n t - cdf μ t) ^ 2) +
            ENNReal.ofReal (n * (empCdf (fun i => X (n + i) ω) n t - cdf μ t) ^ 2) +
            ENNReal.ofReal 2) ∂P := lintegral_mono hle
      _ = ENNReal.ofReal ((√(n : ℝ))⁻¹ / 4) *
          (∫⁻ ω, ENNReal.ofReal (n * (empCdf (fun i => X i ω) n t - cdf μ t) ^ 2) ∂P +
            ∫⁻ ω, ENNReal.ofReal
              (n * (empCdf (fun i => X (n + i) ω) n t - cdf μ t) ^ 2) ∂P +
            ENNReal.ofReal 2) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_right _ measurable_const, lintegral_add_left hA, lintegral_const,
          measure_univ, mul_one]
      _ ≤ ENNReal.ofReal ((√(n : ℝ))⁻¹ / 4) * (1 + 1 + ENNReal.ofReal 2) := by
        gcongr
        · exact lintegral_ofReal_mul_sq_empCdf_sub_le hX hn t
        · exact lintegral_ofReal_mul_sq_empCdf_sub_le (hX.shift n) hn t
      _ = ENNReal.ofReal (√(n : ℝ))⁻¹ := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one zero_le_one,
          ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
  -- Tonelli
  have hE : ∫⁻ ω, (∫⁻ t in Ioc (-M) M, ENNReal.ofReal
      |poolCdf (fun j => X j ω) (fun j => X (n + j) ω) n t - cdf μ t|) ∂P ≤
      ENNReal.ofReal (√(n : ℝ))⁻¹ * ENNReal.ofReal (2 * M) := by
    rw [lintegral_lintegral_swap hhm.aemeasurable]
    calc _ ≤ ∫⁻ t in Ioc (-M) M, ENNReal.ofReal (√(n : ℝ))⁻¹ := lintegral_mono hpt
      _ = _ := by
        rw [setLIntegral_const, Real.volume_Ioc]
        congr 2
        ring
  have hfm : Measurable fun ω => ∫⁻ t in Ioc (-M) M, ENNReal.ofReal
      |poolCdf (fun j => X j ω) (fun j => X (n + j) ω) n t - cdf μ t| :=
    hhm.lintegral_prod_right'
  -- the event
  have hsub : {ω | s ≤ ∫ t in -M..M,
        |poolCdf (fun j => X j ω) (fun j => X (n + j) ω) n t - cdf μ t|} ⊆
      {ω | ENNReal.ofReal s ≤ ∫⁻ t in Ioc (-M) M, ENNReal.ofReal
        |poolCdf (fun j => X j ω) (fun j => X (n + j) ω) n t - cdf μ t|} := by
    intro ω hω
    rw [mem_ofPred_eq] at hω ⊢
    have ha := isCDF_empCdf (fun j => X j ω) hn
    have hb := isCDF_empCdf (fun j => X (n + j) ω) hn
    have hint : IntegrableOn (fun t =>
        |poolCdf (fun j => X j ω) (fun j => X (n + j) ω) n t - cdf μ t|)
        (Ioc (-M) M) := by
      refine Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne ?_
        (ae_of_all _ fun t => ?_)
      · unfold poolCdf
        exact (continuous_abs.measurable.comp ((((monotone_empCdf _ n).measurable.add
          (monotone_empCdf _ n).measurable).div_const 2).sub
            hF.mono.measurable)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_abs, abs_le]
        unfold poolCdf
        have := ha.nonneg t
        have := ha.le_one t
        have := hb.nonneg t
        have := hb.le_one t
        have := hF.nonneg t
        have := hF.le_one t
        constructor <;> linarith
    rw [intervalIntegral.integral_of_le (by linarith)] at hω
    calc ENNReal.ofReal s ≤ ENNReal.ofReal (∫ t in Ioc (-M) M,
          |poolCdf (fun j => X j ω) (fun j => X (n + j) ω) n t - cdf μ t|) :=
          ENNReal.ofReal_le_ofReal hω
      _ = _ := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun t => abs_nonneg _)
  calc _ ≤ _ := measure_mono hsub
    _ ≤ (∫⁻ ω, (∫⁻ t in Ioc (-M) M, ENNReal.ofReal
          |poolCdf (fun j => X j ω) (fun j => X (n + j) ω) n t - cdf μ t|) ∂P) /
          ENNReal.ofReal s :=
        meas_ge_le_lintegral_div hfm.aemeasurable (ENNReal.ofReal_pos.mpr hs).ne'
          ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (√(n : ℝ))⁻¹ * ENNReal.ofReal (2 * M) / ENNReal.ofReal s := by gcongr
    _ = ENNReal.ofReal (2 * M / s * (√(n : ℝ))⁻¹) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos hs]
        congr 1
        ring

/-! ### Chebyshev for the truncated average -/

/-- `v_M = E[(K(X_1) - K(X_2))² 1{|X_1| ≤ M, |X_2| ≤ M}]` for independent `X_1, X_2 ∼ μ`. -/
noncomputable def truncMean (μ : Measure ℝ) (M : ℝ) : ℝ :=
  ∫ p, truncSqDiff (intSurvivalFn (cdf μ)) M p ∂(μ.prod μ)

/-- Chebyshev's inequality for the average of the truncated squared differences. -/
theorem measure_abs_avg_truncSqDiff_sub_ge_le (hX : IIDSample μ P X) (M : ℝ)
    {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) :
    P {ω | c ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        truncSqDiff (intSurvivalFn (cdf μ)) M (X i ω, X (n + i) ω) - truncMean μ M|} ≤
      ENNReal.ofReal (4 * M ^ 4 / c ^ 2 * (n : ℝ)⁻¹) := by
  have := hX.isProbabilityMeasure
  have hF := isCDF_cdf μ
  have hgm : Measurable (truncSqDiff (intSurvivalFn (cdf μ)) M) :=
    measurable_truncSqDiff (continuous_intSurvivalFn_cdf μ).measurable M
  have hg0 := truncSqDiff_nonneg (intSurvivalFn (cdf μ)) M
  have hg1 : ∀ p, truncSqDiff (intSurvivalFn (cdf μ)) M p ≤ 4 * M ^ 2 := truncSqDiff_le hF
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → Ω → ℝ,
      Y = fun i ω => truncSqDiff (intSurvivalFn (cdf μ)) M (X i ω, X (n + i) ω) := ⟨_, rfl⟩
  have hYm : ∀ i, Measurable (Y i) := fun i => by
    rw [hY]
    exact hgm.comp ((hX.measurable i).prodMk (hX.measurable (n + i)))
  have hYb : ∀ i ω, Y i ω ∈ Icc 0 (4 * M ^ 2) := fun i ω => by
    rw [hY]
    exact ⟨hg0 _, hg1 _⟩
  have hYL : ∀ i, MemLp (Y i) 2 P := fun i =>
    MemLp.of_bound (hYm i).aestronglyMeasurable (4 * M ^ 2) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hYb i ω).1]
      exact (hYb i ω).2)
  have hmean : ∀ i, ∫ ω, Y i ω ∂P = truncMean μ M := by
    intro i
    have hne : i ≠ n + i := by omega
    have hmap : P.map (fun ω => (X i ω, X (n + i) ω)) = μ.prod μ := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map (hX.measurable i).aemeasurable
        (hX.measurable (n + i)).aemeasurable).mp (hX.indep.indepFun hne), hX.map_eq_of i,
        hX.map_eq_of (n + i)]
    rw [truncMean, ← hmap, integral_map
      ((hX.measurable i).prodMk (hX.measurable (n + i))).aemeasurable
      hgm.aestronglyMeasurable, hY]
  have hpair : Set.Pairwise (↑(Finset.range n)) fun i j => IndepFun (Y i) (Y j) P := by
    intro i hi j hj hij
    simp only [Finset.coe_range, mem_Iio] at hi hj
    rw [hY]
    exact (hX.indep.indepFun_prodMk_prodMk hX.measurable i (n + i) j (n + j) hij (by omega)
      (by omega) (by omega)).comp hgm hgm
  have hAL : MemLp (fun ω => (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, Y i) ω) 2 P :=
    (memLp_finsetSum' _ fun i _ => hYL i).const_mul _
  have hAmean : ∫ ω, (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, Y i) ω ∂P = truncMean μ M := by
    simp_rw [Finset.sum_apply]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => (hYL i).integrable one_le_two]
    simp_rw [hmean]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have hYvar : ∀ i ∈ Finset.range n, variance (Y i) P ≤ 4 * M ^ 4 := fun i _ => by
    have := variance_le_sq_of_bounded (μ := P) (ae_of_all _ fun ω => hYb i ω)
      (hYm i).aemeasurable
    calc _ ≤ _ := this
      _ = 4 * M ^ 4 := by ring
  have hAvar : variance (fun ω => (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, Y i) ω) P ≤
      4 * M ^ 4 * (n : ℝ)⁻¹ := by
    rw [variance_const_mul, IndepFun.variance_sum (fun i _ => hYL i) hpair]
    calc ((n : ℝ)⁻¹) ^ 2 * ∑ i ∈ Finset.range n, variance (Y i) P
        ≤ ((n : ℝ)⁻¹) ^ 2 * ∑ i ∈ Finset.range n, 4 * M ^ 4 := by
          gcongr with i hi
          exact hYvar i hi
      _ = 4 * M ^ 4 * (n : ℝ)⁻¹ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp
  have hcheb := meas_ge_le_variance_div_sq hAL hc
  rw [hAmean] at hcheb
  have hset : {ω | c ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      truncSqDiff (intSurvivalFn (cdf μ)) M (X i ω, X (n + i) ω) - truncMean μ M|} =
      {ω | c ≤ |(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, Y i) ω - truncMean μ M|} := by
    ext ω
    simp only [hY, Finset.sum_apply]
  rw [hset]
  refine hcheb.trans (ENNReal.ofReal_le_ofReal ?_)
  calc _ ≤ 4 * M ^ 4 * (n : ℝ)⁻¹ / c ^ 2 := by gcongr
    _ = _ := by ring

/-! ### `v_M → ∞` -/

omit [IsProbabilityMeasure P] in
/-- If `K ∉ L²(μ)`, then `v_M → ∞` as `M → ∞`. -/
theorem tendsto_ofReal_truncMean [IsProbabilityMeasure μ]
    (hK : ¬ MemLp (intSurvivalFn (cdf μ)) 2 μ) :
    Tendsto (fun M : ℕ => ENNReal.ofReal (truncMean μ M)) atTop (𝓝 ⊤) := by
  have hF := isCDF_cdf μ
  have hKm : Measurable (intSurvivalFn (cdf μ)) := (continuous_intSurvivalFn_cdf μ).measurable
  -- the second moment of `K` is infinite
  have hinf : ∫⁻ b, ENNReal.ofReal (intSurvivalFn (cdf μ) b ^ 2) ∂μ = ⊤ := by
    by_contra hfin
    apply hK
    refine (memLp_two_iff_integrable_sq hKm.aestronglyMeasurable).mpr
      ⟨(hKm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun b => sq_nonneg _)]
    exact lt_top_iff_ne_top.mpr hfin
  have hinner : ∀ a, ∫⁻ b, ENNReal.ofReal
      ((intSurvivalFn (cdf μ) a - intSurvivalFn (cdf μ) b) ^ 2) ∂μ = ⊤ := by
    intro a
    by_contra hfin
    refine absurd hinf ?_
    have hle : ∀ b, ENNReal.ofReal (intSurvivalFn (cdf μ) b ^ 2) ≤
        2 * ENNReal.ofReal ((intSurvivalFn (cdf μ) a - intSurvivalFn (cdf μ) b) ^ 2) +
          ENNReal.ofReal (2 * intSurvivalFn (cdf μ) a ^ 2) := by
      intro b
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by
        nlinarith [sq_nonneg (intSurvivalFn (cdf μ) a +
          (intSurvivalFn (cdf μ) a - intSurvivalFn (cdf μ) b))])
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hle)
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by simp),
      lintegral_const, measure_univ, mul_one]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) hfin, ENNReal.ofReal_ne_top⟩
  have htotal : ∫⁻ p, ENNReal.ofReal
      ((intSurvivalFn (cdf μ) p.1 - intSurvivalFn (cdf μ) p.2) ^ 2)
        ∂(μ.prod μ) = ⊤ := by
    rw [lintegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal
      ((intSurvivalFn (cdf μ) p.1 - intSurvivalFn (cdf μ) p.2) ^ 2)) (ENNReal.measurable_ofReal.comp
      (((hKm.comp measurable_fst).sub (hKm.comp measurable_snd)).pow_const 2)).aemeasurable]
    simp only [hinner, lintegral_const, measure_univ, mul_one]
  -- monotone convergence
  have hconv : Tendsto (fun M : ℕ => ∫⁻ p, ENNReal.ofReal
      (truncSqDiff (intSurvivalFn (cdf μ)) M p) ∂(μ.prod μ))
      atTop (𝓝 ⊤) := by
    rw [← htotal]
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun M => (ENNReal.measurable_ofReal.comp (measurable_truncSqDiff hKm _)).aemeasurable)
      (ae_of_all _ fun p => ?_) (ae_of_all _ fun p => ?_)
    · intro M N hMN
      apply ENNReal.ofReal_le_ofReal
      have hMN' : (M : ℝ) ≤ N := Nat.cast_le.mpr hMN
      unfold truncSqDiff
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd ⟨h1.1.trans hMN', h1.2.trans hMN'⟩ h2
      · exact sq_nonneg _
      · exact le_rfl
    · refine tendsto_atTop_of_eventually_const (i₀ := ⌈max |p.1| |p.2|⌉₊) fun M hM => ?_
      have : max |p.1| |p.2| ≤ M := (Nat.le_ceil _).trans (Nat.cast_le.mpr hM)
      simp only [truncSqDiff, (le_max_left _ _).trans this, (le_max_right _ _).trans this,
        and_self, ↓reduceIte]
  refine hconv.congr fun M => ?_
  rw [truncMean, ofReal_integral_eq_lintegral_ofReal _
    (ae_of_all _ fun p => truncSqDiff_nonneg _ _ p)]
  exact Integrable.of_bound (measurable_truncSqDiff hKm _).aestronglyMeasurable (4 * (M : ℝ) ^ 2)
    (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (truncSqDiff_nonneg _ _ p)]
      exact truncSqDiff_le hF p)

end Prob

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} {X : ℕ → Ω → ℝ}

/-- **The conditional variance diverges** when `E[K(X_1)²] = ∞`, i.e. `K ∉ L²(μ)`. -/
theorem tendsto_measureReal_condVar_le (hX : IIDSample μ P X)
    (hK : ¬ MemLp (intSurvivalFn (cdf μ)) 2 μ) (L : ℝ) :
    Tendsto (fun n => P.real {ω | condVar n (fun j => X j ω) ≤ L}) atTop (𝓝 0) := by
  have := hX.isProbabilityMeasure
  have hF := isCDF_cdf μ
  -- choose the truncation level
  obtain ⟨M, hMv, hM1⟩ : ∃ M : ℕ, 4 * (|L| + 1) < truncMean μ M ∧ 1 ≤ M := by
    have h1 := (tendsto_ofReal_truncMean hK).eventually
      (lt_mem_nhds (ENNReal.ofReal_lt_top (r := 4 * (|L| + 1))))
    obtain ⟨M, hM⟩ := (h1.and (eventually_ge_atTop 1)).exists
    exact ⟨M, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp hM.1, hM.2⟩
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hM0 : (0 : ℝ) ≤ M := by linarith
  have hLa := le_abs_self L
  have hLb := abs_nonneg L
  have hc : 0 < truncMean μ M / 2 := by linarith
  have hs : 0 < (truncMean μ M / 2 - L) / (8 * M) := div_pos (by linarith) (by linarith)
  -- the bound on `P(V_n ≤ L)`
  have hbound : ∀ n : ℕ, 0 < n → P {ω | condVar n (fun j => X j ω) ≤ L} ≤
      ENNReal.ofReal (4 * (M : ℝ) ^ 4 / (truncMean μ M / 2) ^ 2 * (n : ℝ)⁻¹) +
        ENNReal.ofReal (2 * M / ((truncMean μ M / 2 - L) / (8 * M)) * (√(n : ℝ))⁻¹) := by
    intro n hn
    refine (measure_mono ?_).trans ((measure_union_le _ _).trans
      (add_le_add (measure_abs_avg_truncSqDiff_sub_ge_le hX M hn hc)
        (measure_integral_abs_poolCdf_sub_ge_le hX hn hM0 hs)))
    intro ω hω
    simp only [mem_ofPred_eq, mem_union] at hω ⊢
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have hV := condVar_ge hF hM0 hn (fun j => X j ω)
    beta_reduce at hV
    have h1' := (abs_lt.mp h1).1
    rw [lt_div_iff₀ (by linarith)] at h2
    linarith
  -- conclude
  have e1 : Tendsto (fun n : ℕ => 4 * (M : ℝ) ^ 4 / (truncMean μ M / 2) ^ 2 * (n : ℝ)⁻¹)
      atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
      (4 * (M : ℝ) ^ 4 / (truncMean μ M / 2) ^ 2)
    rw [mul_zero] at this
    exact this
  have e2 : Tendsto (fun n : ℕ => 2 * M / ((truncMean μ M / 2 - L) / (8 * M)) *
      (√(n : ℝ))⁻¹) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      tendsto_natCast_atTop_atTop)).const_mul
      (2 * M / ((truncMean μ M / 2 - L) / (8 * M)))
    rw [mul_zero] at this
    exact this
  have hup := (ENNReal.tendsto_ofReal e1).add (ENNReal.tendsto_ofReal e2)
  rw [ENNReal.ofReal_zero, add_zero] at hup
  have hlim : Tendsto (fun n => P {ω | condVar n (fun j => X j ω) ≤ L}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun n => zero_le)
      (by filter_upwards [eventually_gt_atTop 0] with n hn using hbound n hn)
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  simpa [Function.comp_def, measureReal_def] using this

end QuantileProcess.IntegratedQuantile
