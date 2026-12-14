/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.LorenzDefs
import QuantileProcess.IntegratedQuantile.TailsL1
import QuantileProcess.IntegratedQuantile.TailsFiniteMean
import QuantileProcess.Core.Weak.TightSequence
import QuantileProcess.Core.Spaces.Separable
import Mathlib.Probability.StrongLaw
import Mathlib.MeasureTheory.Measure.Portmanteau
import QuantileProcess.IntegratedQuantile.LorenzBasic

/-!
# Slower-rate Lorenz limits

Let `X` be an i.i.d. sample with law `μ` (`IIDSample μ P X`), `E|X| < ∞`, `E X₋² < ∞` and
`m = E X ≠ 0`; let `r_n` be a deterministic sequence with `r_n/√n → 0` and suppose
`r_n (X̄_n - m) ⇝ S`. With `L` the Lorenz curve of `μ` and `L̂_n` the empirical Lorenz curve:

* `lorenzSlow_tendsto_L1`: `(r_n (L̂_n - L), r_n (X̄_n - m)) ⇝ (-L S/m, S)` in `L¹(0, 1) × ℝ`;
* `lorenzSlow_tendsto_A`: the same in `A(0, 1) × ℝ` (primitives in `C([0, 1])`);
* `lorenzSlow_ae_eq_zero_of_unifAsympTight`, `lorenzSlow_not_unifAsympTight`: if `S` is not a.s.
  zero, `r_n (L̂_n - L)` is not asymptotically tight in the uniform norm on `[0, 1]`;
* `lorenzSlow_gini`: `(r_n (ĝ_n - g), r_n (X̄_n - m)) ⇝ ((1 - g) S/m, S)` for the Gini
  coefficient;
* `lorenzSlow_of_nonneg`: the first three conclusions for `X ≥ 0`, `m > 0`.

The scaled process `lorenzSlowProc μ r x n = r_n (L̂_n - L)` is a deterministic function of the
data `x`; `lorenzSlowProcL1 μ r x n` is its class in `L¹(0, 1)` (`0` when it is not integrable,
which never happens when `E|X| < ∞`), and `lorenzL1 μ` is the class of `L`.

Neither `E X² = ∞` nor `r_n → ∞` is assumed: the strong law gives `X̄_n → m`, and
`√n (GL_n - GL)` converges in `L¹(0, 1)` (`primitive_l1`) whenever `E X₋² < ∞` and `E|X| < ∞`, so
`r_n (GL_n - GL) = (r_n/√n) √n (GL_n - GL) → 0` in probability.

For the Pareto law `μ(x, ∞) = x^{-α}`, `x ≥ 1`, the file proves `X > 1` a.s., the quantile and
the integrated quantile, `E|X| < ∞` for `α > 1` and `E X² = ∞` for `α < 2`, and that a law with
characteristic function `exp(α ∫_0^∞ (e^{itx} - 1 - itx) x^{-α-1} dx)` is not a point mass.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

section Defs

/-- The scaled Lorenz process `r_n (L̂_n(u) - L(u))` of the data `x`, `L` the Lorenz curve of
`μ`. -/
noncomputable def lorenzSlowProc (μ : Measure ℝ) (r : ℕ → ℝ) (x : ℕ → ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  r n * (empLorenz x n u - lorenz μ u)

open Classical in
/-- `r_n (L̂_n - L)` as an element of `L¹(0, 1)` (`0` when it is not in `L¹(0, 1)`). -/
noncomputable def lorenzSlowProcL1 (μ : Measure ℝ) (r : ℕ → ℝ) (x : ℕ → ℝ) (n : ℕ) :
    Lp ℝ 1 unifP :=
  if h : MemLp (lorenzSlowProc μ r x n) 1 unifP then h.toLp _ else 0

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Asymptotic tightness in `C([0, 1])` with the uniform norm, for real processes indexed by
`[0, 1]`: for every `ε > 0` there is a compact `K ⊆ C([0, 1])` such that for every `η > 0`,
eventually, the outer probability that the path is not uniformly within `η` of `K` on `[0, 1]` is
at most `ε`. Uniform tightness of `C([0, 1])`-valued versions implies it
(`IsUnifAsympTight.of_uniformlyTight`). -/
def IsUnifAsympTight (P : Measure Ω) (Z : ℕ → Ω → ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ K : Set C(unitInterval, ℝ), IsCompact K ∧ ∀ η > 0, ∀ᶠ n in atTop,
    P {ω | ¬ ∃ f ∈ K, ∀ u : unitInterval, |Z n ω u - f u| < η} ≤ ENNReal.ofReal ε

/-- Uniform tightness of `C([0, 1])`-valued versions (for every `ε > 0` one compact `K` with
`P(Y_n ∉ K) ≤ ε` for all `n`) implies `IsUnifAsympTight`. -/
theorem IsUnifAsympTight.of_uniformlyTight {P : Measure Ω} [IsFiniteMeasure P]
    {Z : ℕ → Ω → ℝ → ℝ} {Y : ℕ → Ω → C(unitInterval, ℝ)}
    (hYZ : ∀ n ω (u : unitInterval), Y n ω u = Z n ω u)
    (hY : ∀ ε > 0, ∃ K : Set C(unitInterval, ℝ), IsCompact K ∧
      ∀ n, P.real {ω | Y n ω ∉ K} ≤ ε) :
    IsUnifAsympTight P Z := by
  intro ε hε
  obtain ⟨K, hK, hKY⟩ := hY ε hε
  refine ⟨K, hK, fun η hη => Eventually.of_forall fun n => ?_⟩
  have hsub : {ω | ¬ ∃ f ∈ K, ∀ u : unitInterval, |Z n ω u - f u| < η} ⊆ {ω | Y n ω ∉ K} := by
    intro ω hω hmem
    exact hω ⟨Y n ω, hmem, fun u => by rw [hYZ, sub_self, abs_zero]; exact hη⟩
  refine (measure_mono hsub).trans ?_
  have h := hKY n
  rw [measureReal_def] at h
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hε.le).mpr h

end Defs

/-! ### Elementary lemmas -/

section Elementary

theorem lorenzSlow_pos_of_sampleMean_ne_zero {n : ℕ} {x : ℕ → ℝ} (h : sampleMean x n ≠ 0) :
    0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd (sampleMean_zero x) h
  · exact hn

/-- `L ↦ ∫_s |f|` is `1`-Lipschitz on `L¹(0, 1)`. -/
theorem lorenzSlow_lipschitz_tail (s : Set ℝ) :
    LipschitzWith 1 (fun g : Lp ℝ 1 unifP => ∫ u in s, |g u| ∂unifP) := by
  refine LipschitzWith.of_dist_le_mul fun g h => ?_
  rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, L1.norm_eq_integral_norm]
  have hg : Integrable (fun u => |g u|) (unifP.restrict s) :=
    (L1.integrable_coeFn g).norm.restrict
  have hh : Integrable (fun u => |h u|) (unifP.restrict s) :=
    (L1.integrable_coeFn h).norm.restrict
  have hgh : Integrable (fun u => ‖(g - h) u‖) unifP := (L1.integrable_coeFn (g - h)).norm
  rw [← integral_sub hg hh]
  calc |∫ u in s, (|g u| - |h u|) ∂unifP| ≤ ∫ u in s, |(|g u| - |h u|)| ∂unifP :=
        abs_integral_le_integral_abs
    _ ≤ ∫ u in s, ‖(g - h) u‖ ∂unifP := by
        refine integral_mono_ae (hg.sub hh).abs hgh.restrict ?_
        filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub g h)] with u hu
        rw [hu, Pi.sub_apply, Real.norm_eq_abs]
        exact abs_abs_sub_abs_le_abs_sub _ _
    _ ≤ ∫ u, ‖(g - h) u‖ ∂unifP :=
        setIntegral_le_integral hgh (ae_of_all _ fun _ => norm_nonneg _)

/-- Compact subsets of `C([0, 1])` are equicontinuous at `1`. -/
theorem lorenzSlow_eventually_equicont {K : Set C(unitInterval, ℝ)} (hK : IsCompact K) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ u in 𝓝 (1 : unitInterval), ∀ f ∈ K, |f u - f 1| ≤ η := by
  obtain ⟨t, ht, hKt⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded (η / 3) (by positivity)
  have hev : ∀ᶠ u in 𝓝 (1 : unitInterval), ∀ y ∈ t, dist (y u) (y 1) < η / 3 :=
    (eventually_all_finite ht).2 fun y _ =>
      (y.continuous.tendsto 1) (Metric.ball_mem_nhds _ (by positivity))
  filter_upwards [hev] with u hu f hf
  obtain ⟨y, hy, hfy⟩ := mem_iUnion₂.mp (hKt hf)
  have hfy' : dist f y < η / 3 := hfy
  have h1 : dist (f u) (y u) < η / 3 := (ContinuousMap.dist_apply_le_dist u).trans_lt hfy'
  have h2 : dist (f 1) (y 1) < η / 3 := (ContinuousMap.dist_apply_le_dist 1).trans_lt hfy'
  have h3 := hu y hy
  rw [Real.dist_eq] at h1 h2 h3
  have e1 := abs_sub_le (f u) (y u) (f 1)
  have e2 := abs_sub_le (y u) (y 1) (f 1)
  rw [abs_sub_comm (y 1) (f 1)] at e2
  linarith

/-- If `ε`-exceptional sets of arbitrarily small probability eventually exist, then the sequence
tends to `0` in probability. -/
theorem lorenzSlow_tendstoInMeasure_of_exceptional {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup E] {D : ℕ → Ω → E}
    (h : ∀ ε > 0, ∀ δ > 0, ∃ N, ∀ n ≥ N, ∃ B : Set Ω, P B ≤ ENNReal.ofReal δ ∧
      ∀ ω ∉ B, ‖D n ω‖ < ε) :
    TendstoInMeasure P D atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.tendsto_atTop_zero]
  intro e he
  by_cases het : e = ∞
  · exact ⟨0, fun n _ => het ▸ le_top⟩
  have hδ : 0 < e.toReal := ENNReal.toReal_pos he.ne' het
  obtain ⟨N, hN⟩ := h ε hε e.toReal hδ
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨B, hB, hBD⟩ := hN n hn
  rw [ENNReal.ofReal_toReal het] at hB
  refine (measure_mono fun ω hω => ?_).trans hB
  by_contra hωB
  have := hBD ω hωB
  simp only [Pi.zero_apply, sub_zero, mem_ofPred_eq] at hω
  linarith

/-- The elementary bound behind the normalization identity: if `|m - μ| < η ≤ |μ|/2`, then
`|m⁻¹ c| w + |m⁻¹ s - s/μ| l ≤ (2/|μ|) |c| R + 2 R' η l/μ²` for `|s| ≤ R'`, `0 ≤ w ≤ R`, `l ≥ 0`. -/
theorem lorenzSlow_key_bound {m μ c s w l R R' η : ℝ} (hμ : μ ≠ 0) (hη : η ≤ |μ| / 2)
    (hm : |m - μ| < η) (hs : |s| ≤ R') (hw0 : 0 ≤ w) (hw : w ≤ R) (hl : 0 ≤ l) :
    |m⁻¹ * c| * w + |m⁻¹ * s - s / μ| * l ≤ 2 / |μ| * |c| * R + 2 * R' * η * l / μ ^ 2 := by
  have hμp : 0 < |μ| := abs_pos.mpr hμ
  have hmμ : |μ| / 2 ≤ |m| := by
    have := abs_sub_abs_le_abs_sub μ m
    rw [abs_sub_comm] at this
    linarith
  have hmp : 0 < |m| := by linarith
  have hm0 : m ≠ 0 := abs_pos.mp hmp
  have hinv : |m⁻¹| ≤ 2 / |μ| := by
    rw [abs_inv, inv_le_comm₀ hmp (by positivity)]
    rw [inv_div]
    exact hmμ
  have h1 : |m⁻¹ * c| * w ≤ 2 / |μ| * |c| * R := by
    rw [abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hinv (abs_nonneg _)) hw hw0 (by positivity)
  have e : m⁻¹ * s - s / μ = s * (μ - m) / (m * μ) := by field_simp
  have hR' : 0 ≤ R' := (abs_nonneg _).trans hs
  have hη0 : 0 ≤ η := (abs_nonneg _).trans hm.le
  have hb : |μ - m| ≤ η := by rw [abs_sub_comm]; exact hm.le
  have a1 : |s| * |μ - m| ≤ R' * η := mul_le_mul hs hb (abs_nonneg _) hR'
  have a2 : |μ| ≤ 2 * |m| := by linarith
  have b1 : |s| * |μ - m| * (|μ| * |μ|) ≤ R' * η * (|μ| * |μ|) :=
    mul_le_mul_of_nonneg_right a1 (mul_nonneg (abs_nonneg μ) (abs_nonneg μ))
  have b2 : R' * η * |μ| * |μ| ≤ R' * η * (2 * |m|) * |μ| :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a2 (mul_nonneg hR' hη0)) (abs_nonneg _)
  have h2 : |m⁻¹ * s - s / μ| ≤ 2 * R' * η / μ ^ 2 := by
    rw [e, abs_div, abs_mul, abs_mul]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : μ ^ 2 = |μ| * |μ| := by rw [← sq_abs]; ring
    rw [hsq]
    nlinarith [b1, b2]
  have h3 : |m⁻¹ * s - s / μ| * l ≤ 2 * R' * η / μ ^ 2 * l := mul_le_mul_of_nonneg_right h2 hl
  have h4 : 2 * R' * η / μ ^ 2 * l = 2 * R' * η * l / μ ^ 2 := by ring
  linarith

end Elementary

/-! ### The normalization identity in `L¹(0, 1)` -/

section Deterministic

variable {μ : Measure ℝ}

/-- The normalization identity, pointwise: on `X̄_n ≠ 0`,
`r_n (L̂_n - L) = X̄_n⁻¹ (r_n/√n) √n (GL_n - GL) - X̄_n⁻¹ r_n (X̄_n - GL(1)) L`. -/
theorem lorenzSlowProc_eq (r : ℕ → ℝ) {n : ℕ} {x : ℕ → ℝ} (hμ : genLorenz μ 1 ≠ 0)
    (hmean : sampleMean x n ≠ 0) :
    lorenzSlowProc μ r x n =
      ((sampleMean x n)⁻¹ * (r n / √(n : ℝ))) • iqProc μ x n -
        ((sampleMean x n)⁻¹ * (r n * (sampleMean x n - genLorenz μ 1))) • lorenz μ := by
  have hn := lorenzSlow_pos_of_sampleMean_ne_zero hmean
  have hsq : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  have hμ' : intQuantileFn (cdf μ) 1 ≠ 0 := hμ
  funext u
  simp only [lorenzSlowProc, empLorenz, hmean, ite_false, lorenz, lorenzFn, iqProc,
    empIntQuantile, genLorenz, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

variable [IsProbabilityMeasure μ]

theorem lorenzSlow_memLp_lorenz (hint : Integrable id μ) : MemLp (lorenz μ) 1 unifP := by
  rw [memLp_one_iff_integrable]
  exact (integrableOn_genLorenz_of_condW (condW_of_integrable hint)).div_const _

theorem lorenzSlow_memLp_proc (hint : Integrable id μ) (r : ℕ → ℝ) (x : ℕ → ℝ) (n : ℕ) :
    MemLp (lorenzSlowProc μ r x n) 1 unifP :=
  ((memLp_empLorenz x n).sub (lorenzSlow_memLp_lorenz hint)).const_mul (r n)

theorem lorenzSlowProcL1_eq_toLp (hint : Integrable id μ) (r : ℕ → ℝ) (x : ℕ → ℝ) (n : ℕ) :
    lorenzSlowProcL1 μ r x n = (lorenzSlow_memLp_proc hint r x n).toLp _ := by
  rw [lorenzSlowProcL1, dite_eq_left (lorenzSlow_memLp_proc hint r x n)]

theorem lorenzL1_eq_toLp (hint : Integrable id μ) :
    lorenzL1 μ = (lorenzSlow_memLp_lorenz hint).toLp _ :=
  lorenzLp_eq_toLp _

theorem coeFn_lorenzSlowProcL1 (hint : Integrable id μ) (r : ℕ → ℝ) (x : ℕ → ℝ) (n : ℕ) :
    (lorenzSlowProcL1 μ r x n : ℝ → ℝ) =ᵐ[unifP] lorenzSlowProc μ r x n := by
  rw [lorenzSlowProcL1_eq_toLp hint]
  exact (lorenzSlow_memLp_proc hint r x n).coeFn_toLp

theorem lorenzSlow_memLp_const (hint : Integrable id μ) (c : ℝ) :
    MemLp (fun u => c * (u - lorenz μ u)) 1 unifP :=
  (memLp_id_unifP.sub (lorenzSlow_memLp_lorenz hint)).const_mul c

/-- The normalization identity in `L¹(0, 1)`, on `X̄_n ≠ 0`. -/
theorem lorenzSlowProcL1_eq (hint : Integrable id μ) (r : ℕ → ℝ) {n : ℕ} {x : ℕ → ℝ}
    (hμ : genLorenz μ 1 ≠ 0) (hmean : sampleMean x n ≠ 0) :
    lorenzSlowProcL1 μ r x n =
      ((sampleMean x n)⁻¹ * (r n / √(n : ℝ))) • iqProcL1 μ x n -
        ((sampleMean x n)⁻¹ * (r n * (sampleMean x n - genLorenz μ 1))) •
          lorenzL1 μ := by
  have hGL := integrableOn_genLorenz_of_condW (condW_of_integrable hint)
  rw [lorenzSlowProcL1_eq_toLp hint, iqProcL1_eq hGL, lorenzL1_eq_toLp hint,
    ← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul, ← MemLp.toLp_sub]
  exact MemLp.toLp_congr _ _ (Eventually.of_forall (congrFun (lorenzSlowProc_eq r hμ hmean)))

theorem lorenzSlowProcL1_eq_of_mean_zero (hint : Integrable id μ) (r : ℕ → ℝ) {n : ℕ}
    {x : ℕ → ℝ} (hmean : sampleMean x n = 0) :
    lorenzSlowProcL1 μ r x n = (lorenzSlow_memLp_const hint (r n)).toLp _ := by
  rw [lorenzSlowProcL1_eq_toLp hint]
  refine MemLp.toLp_congr _ _ (Eventually.of_forall fun u => ?_)
  simp [lorenzSlowProc, empLorenz, hmean]

theorem lorenzSlow_measurable_procL1 {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hint : Integrable id μ) (r : ℕ → ℝ)
    (hμ : genLorenz μ 1 ≠ 0) (n : ℕ) :
    Measurable fun ω => lorenzSlowProcL1 μ r (fun i => X i ω) n := by
  have hmean := measurable_sampleMean_comp hX n
  have e : (fun ω => lorenzSlowProcL1 μ r (fun i => X i ω) n) = fun ω =>
      if sampleMean (fun i => X i ω) n = 0 then (lorenzSlow_memLp_const hint (r n)).toLp _
      else ((sampleMean (fun i => X i ω) n)⁻¹ * (r n / √(n : ℝ))) •
          iqProcL1 μ (fun i => X i ω) n -
        ((sampleMean (fun i => X i ω) n)⁻¹ *
          (r n * (sampleMean (fun i => X i ω) n - genLorenz μ 1))) •
          lorenzL1 μ := by
    funext ω
    split_ifs with h
    · exact lorenzSlowProcL1_eq_of_mean_zero hint r h
    · exact lorenzSlowProcL1_eq hint r hμ h
  rw [e]
  refine Measurable.ite (measurableSet_eq_fun hmean measurable_const) measurable_const ?_
  refine Measurable.sub (Measurable.fun_smul ?_ (measurable_iqProcL1 μ hX n))
    (Measurable.smul_const ?_ _)
  · exact hmean.inv.mul measurable_const
  · exact hmean.inv.mul (measurable_const.mul (hmean.sub measurable_const))

/-- The endpoint condition `r_n (L̂_n(1) - L(1)) = 0`. -/
theorem lorenzSlowProc_one (hint : Integrable id μ) (hμ : ∫ x, x ∂μ ≠ 0) (r : ℕ → ℝ)
    (x : ℕ → ℝ) (n : ℕ) : lorenzSlowProc μ r x n 1 = 0 := by
  have hμ1 : intQuantileFn (cdf μ) 1 ≠ 0 := by
    have h := genLorenz_one hint
    rw [genLorenz] at h
    rw [h]
    exact hμ
  simp only [lorenzSlowProc, empLorenz, lorenz, lorenzFn, div_self hμ1]
  split_ifs with h
  · ring
  · have e : intQuantileFn (empCdf x n) 1 = sampleMean x n :=
      intQuantileFn_empCdf_one (lorenzSlow_pos_of_sampleMean_ne_zero h)
    rw [e, div_self h]
    ring

theorem lorenzSlow_integral_procL1 (hint : Integrable id μ) (r : ℕ → ℝ) (x : ℕ → ℝ) (n : ℕ) :
    ∫ u, (lorenzSlowProcL1 μ r x n : ℝ → ℝ) u ∂unifP =
      r n * ((∫ u in (0 : ℝ)..1, empLorenz x n u) - ∫ u in (0 : ℝ)..1, lorenz μ u) := by
  rw [integral_congr_ae (coeFn_lorenzSlowProcL1 hint r x n),
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
    ← integral_sub (memLp_one_iff_integrable.mp (memLp_empLorenz x n))
      (memLp_one_iff_integrable.mp (lorenzSlow_memLp_lorenz hint)),
    ← integral_const_mul]
  rfl

theorem lorenzSlow_integral_lorenzL1 (hint : Integrable id μ) :
    ∫ u, (lorenzL1 μ : ℝ → ℝ) u ∂unifP = ∫ u in (0 : ℝ)..1, lorenz μ u := by
  rw [integral_congr_ae (coeFn_lorenzL1 hint),
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

end Deterministic

/-! ### Convergence in `L¹(0, 1) × ℝ` -/

section Process

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} {X : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure P] in
theorem lorenzSlow_integrable_X (hX : IIDSample μ P X) (hint : Integrable id μ) :
    Integrable (X 0) P := by
  have h : Integrable id (P.map (X 0)) := hX.map_eq ▸ hint
  exact (integrable_map_measure aestronglyMeasurable_id (hX.measurable 0).aemeasurable).mp h

omit [IsProbabilityMeasure P] in
theorem lorenzSlow_integral_X (hX : IIDSample μ P X) : ∫ ω, X 0 ω ∂P = ∫ x, x ∂μ := by
  rw [← hX.map_eq]
  exact (integral_map (hX.measurable 0).aemeasurable aestronglyMeasurable_id).symm

/-- **Slower-rate Lorenz limit in `L¹(0, 1) × ℝ`.** Let `X` be an i.i.d. sample with law `μ`,
`E|X| < ∞`, `E X₋² < ∞` and `m = E X ≠ 0`, let `r_n/√n → 0`, and suppose `r_n (X̄_n - m) ⇝ S`.
Then `(r_n (L̂_n - L), r_n (X̄_n - m)) ⇝ (-L S/m, S)`. Neither `E X² = ∞` nor `r_n → ∞` is needed,
and no continuity of `F` or `Q` is assumed. -/
theorem lorenzSlow_tendsto_L1 (hX : IIDSample μ P X) (hint : Integrable id μ)
    (h2 : LeftSecondMoment μ) (hμ : ∫ x, x ∂μ ≠ 0) {r : ℕ → ℝ}
    (hr : Tendsto (fun n => r n / √(n : ℝ)) atTop (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {S : Ω' → ℝ}
    (hS : TendstoInDistribution
      (fun n ω => r n * (sampleMean (fun i => X i ω) n - ∫ x, x ∂μ)) atTop S
      (fun _ => P) P') :
    TendstoInDistribution
      (fun n ω => (lorenzSlowProcL1 μ r (fun i => X i ω) n,
        r n * (sampleMean (fun i => X i ω) n - ∫ x, x ∂μ))) atTop
      (fun ω' => ((-(S ω') / ∫ x, x ∂μ) • lorenzL1 μ, S ω'))
      (fun _ => P) P' := by
  have := hX.isProbabilityMeasure
  set m := ∫ x, x ∂μ with hmdef
  have hμ1 : genLorenz μ 1 = m := genLorenz_one hint
  have hμ1' : genLorenz μ 1 ≠ 0 := hμ1 ▸ hμ
  set L1 := lorenzL1 μ
  set mean : ℕ → Ω → ℝ := fun n ω => sampleMean (fun i => X i ω) n
  set Sn : ℕ → Ω → ℝ := fun n ω => r n * (mean n ω - m)
  have hmeanm := measurable_sampleMean_comp hX.measurable
  have hSm : ∀ n, Measurable (Sn n) := fun n =>
    measurable_const.mul ((hmeanm n).sub measurable_const)
  have hWm := measurable_iqProcL1 μ hX.measurable
  -- tightness of `√n (GL_n - GL)` in `L¹(0, 1)` and of `r_n (X̄_n - m)`
  obtain ⟨_hW', ν, _hG, _hc, hWconv⟩ := primitive_l1 hX h2 (condC2_of_integrable hint)
  have hWt := isTightMeasureSet_range_map_of_tendstoInDistribution hWm hWconv
  have hSt := isTightMeasureSet_range_map_of_tendstoInDistribution hSm hS
  -- the strong law
  have hslln := strong_law_ae X (lorenzSlow_integrable_X hX hint)
    (fun i j hij => hX.indep.indepFun hij) hX.identDistrib
  rw [lorenzSlow_integral_X hX] at hslln
  have hmeanP : TendstoInMeasure P mean atTop (fun _ => m) := by
    refine tendstoInMeasure_of_tendsto_ae (fun n => (hmeanm n).aestronglyMeasurable) ?_
    filter_upwards [hslln] with ω hω
    simpa [mean, sampleMean, smul_eq_mul] using hω
  -- the remainder `D_n = r_n (L̂_n - L) + (S_n/m) L → 0` in probability
  have hD : TendstoInMeasure P
      (fun n ω => lorenzSlowProcL1 μ r (fun i => X i ω) n - (-(Sn n ω) / m) • L1) atTop 0 := by
    refine lorenzSlow_tendstoInMeasure_of_exceptional fun ε hε δ hδ => ?_
    have hδ3 : 0 < δ / 3 := by positivity
    obtain ⟨RW, hRW⟩ := exists_norm_le_of_isTightMeasureSet hWm hWt hδ3
    obtain ⟨RS, hRS⟩ := exists_norm_le_of_isTightMeasureSet hSm hSt hδ3
    set RW' := max RW 0
    set RS' := max RS 0
    set η := min (|m| / 2) (ε * m ^ 2 / (8 * (RS' + 1) * (‖L1‖ + 1))) with hηdef
    have hμp : 0 < |m| := abs_pos.mpr hμ
    have hη : 0 < η := lt_min (by positivity) (by positivity)
    have hηle : η ≤ |m| / 2 := min_le_left _ _
    have hηle' : η ≤ ε * m ^ 2 / (8 * (RS' + 1) * (‖L1‖ + 1)) := min_le_right _ _
    -- eventually the sample mean is within `η` of `m` outside a set of probability `δ/3`
    have hm1 := (tendstoInMeasure_iff_norm.mp hmeanP) η hη
    rw [ENNReal.tendsto_atTop_zero] at hm1
    obtain ⟨N1, hN1⟩ := hm1 (ENNReal.ofReal (δ / 3)) (ENNReal.ofReal_pos.mpr hδ3)
    -- eventually `|r_n/√n|` is small
    have hc : 0 < ε * |m| / (8 * (RW' + 1)) := by positivity
    obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp hr _ hc
    refine ⟨max N1 N2, fun n hn => ?_⟩
    refine ⟨{ω | RW < ‖iqProcL1 μ (fun i => X i ω) n‖} ∪ {ω | RS < ‖Sn n ω‖} ∪
      {ω | η ≤ ‖mean n ω - m‖}, ?_, ?_⟩
    · have hb1 : P {ω | RW < ‖iqProcL1 μ (fun i => X i ω) n‖} ≤ ENNReal.ofReal (δ / 3) := by
        have h := hRW n
        rw [measureReal_def] at h
        exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ3.le).mpr h
      have hb2 : P {ω | RS < ‖Sn n ω‖} ≤ ENNReal.ofReal (δ / 3) := by
        have h := hRS n
        rw [measureReal_def] at h
        exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ3.le).mpr h
      have hb3 : P {ω | η ≤ ‖mean n ω - m‖} ≤ ENNReal.ofReal (δ / 3) :=
        hN1 n (le_of_max_le_left hn)
      calc _ ≤ P ({ω | RW < ‖iqProcL1 μ (fun i => X i ω) n‖} ∪ {ω | RS < ‖Sn n ω‖}) +
            P {ω | η ≤ ‖mean n ω - m‖} := measure_union_le _ _
        _ ≤ P {ω | RW < ‖iqProcL1 μ (fun i => X i ω) n‖} + P {ω | RS < ‖Sn n ω‖} +
            P {ω | η ≤ ‖mean n ω - m‖} := by gcongr; exact measure_union_le _ _
        _ ≤ ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3) := by
            gcongr
        _ = ENNReal.ofReal δ := by
            rw [← ENNReal.ofReal_add hδ3.le hδ3.le, ← ENNReal.ofReal_add (by positivity)
              hδ3.le]
            congr 1
            ring
    · intro ω hω
      simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_le] at hω
      obtain ⟨⟨hw, hs⟩, hmω⟩ := hω
      rw [Real.norm_eq_abs] at hs hmω
      have hmne : mean n ω ≠ 0 := by
        intro h0
        rw [h0, zero_sub, abs_neg] at hmω
        linarith
      have hc' : |r n / √(n : ℝ)| < ε * |m| / (8 * (RW' + 1)) := by
        have := hN2 n (le_of_max_le_right hn)
        rwa [Real.dist_eq, sub_zero] at this
      rw [lorenzSlowProcL1_eq hint r hμ1' hmne, hμ1]
      have e : ((mean n ω)⁻¹ * (r n / √(n : ℝ))) • iqProcL1 μ (fun i => X i ω) n -
          ((mean n ω)⁻¹ * (r n * (mean n ω - m))) • L1 - (-(Sn n ω) / m) • L1 =
          ((mean n ω)⁻¹ * (r n / √(n : ℝ))) • iqProcL1 μ (fun i => X i ω) n -
          ((mean n ω)⁻¹ * Sn n ω - Sn n ω / m) • L1 := by
        rw [sub_sub, ← add_smul]
        congr 2
        simp only [Sn]
        ring
      rw [e]
      have hb := lorenzSlow_key_bound (c := r n / √(n : ℝ)) (s := Sn n ω)
        (w := ‖iqProcL1 μ (fun i => X i ω) n‖) (l := ‖L1‖) (R := RW') (R' := RS') hμ hηle hmω
        (hs.trans (le_max_left _ _)) (norm_nonneg _) (hw.trans (le_max_left _ _)) (norm_nonneg _)
      calc _ ≤ ‖((mean n ω)⁻¹ * (r n / √(n : ℝ))) • iqProcL1 μ (fun i => X i ω) n‖ +
            ‖((mean n ω)⁻¹ * Sn n ω - Sn n ω / m) • L1‖ := norm_sub_le _ _
        _ = |(mean n ω)⁻¹ * (r n / √(n : ℝ))| * ‖iqProcL1 μ (fun i => X i ω) n‖ +
            |(mean n ω)⁻¹ * Sn n ω - Sn n ω / m| * ‖L1‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ 2 / |m| * |r n / √(n : ℝ)| * RW' + 2 * RS' * η * ‖L1‖ / m ^ 2 := hb
        _ < ε / 2 + ε / 2 := by
            refine add_lt_add_of_le_of_lt ?_ ?_
            · have hRW0 : 0 ≤ RW' := le_max_right _ _
              calc 2 / |m| * |r n / √(n : ℝ)| * RW' ≤
                    2 / |m| * (ε * |m| / (8 * (RW' + 1))) * RW' := by gcongr
                _ = ε / 4 * (RW' / (RW' + 1)) := by field_simp; ring
                _ ≤ ε / 4 * 1 := by
                    gcongr
                    rw [div_le_one (by positivity)]
                    linarith
                _ ≤ ε / 2 := by linarith
            · have hRS0 : 0 ≤ RS' := le_max_right _ _
              have hμ2 : 0 < m ^ 2 := by positivity
              calc 2 * RS' * η * ‖L1‖ / m ^ 2 ≤
                    2 * RS' * (ε * m ^ 2 / (8 * (RS' + 1) * (‖L1‖ + 1))) * ‖L1‖ / m ^ 2 := by
                    gcongr
                _ = ε / 4 * (RS' / (RS' + 1)) * (‖L1‖ / (‖L1‖ + 1)) := by
                    field_simp
                    ring
                _ ≤ ε / 4 * 1 * 1 := by
                    gcongr
                    · rw [div_le_one (by positivity)]; linarith
                    · rw [div_le_one (by positivity)]; linarith
                _ < ε / 2 := by linarith
        _ = ε := by ring
  -- Slutsky
  have hg : Continuous fun s : ℝ => ((-s / m) • L1, s) := by fun_prop
  have hX' := hS.continuous_comp hg
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hX' ?_ fun n =>
    ((lorenzSlow_measurable_procL1 hX.measurable hint r hμ1' n).prodMk (hSm n)).aemeasurable
  rw [tendstoInMeasure_iff_norm] at hD ⊢
  intro ε hε
  refine (hD ε hε).congr fun n => ?_
  congr 1
  ext ω
  simp only [mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply, sub_zero, Function.comp_apply]
  rw [Prod.norm_def]
  have h0 : r n * (sampleMean (fun i => X i ω) n - m) - Sn n ω = 0 := sub_self _
  simp [h0]

/-! ### Convergence in `A(0, 1) × ℝ` -/

/-- **Slower-rate Lorenz limit in `A(0, 1) × ℝ`**: `A(0, 1)` is represented by primitives in
`C([0, 1])` (`primL1 f (u) = ∫_0^u f`), so the statement is the joint convergence of the
primitives of `r_n (L̂_n - L)` in the uniform norm, with the limit `-(S/m) J L`. -/
theorem lorenzSlow_tendsto_A (hX : IIDSample μ P X) (hint : Integrable id μ)
    (h2 : LeftSecondMoment μ) (hμ : ∫ x, x ∂μ ≠ 0) {r : ℕ → ℝ}
    (hr : Tendsto (fun n => r n / √(n : ℝ)) atTop (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {S : Ω' → ℝ}
    (hS : TendstoInDistribution
      (fun n ω => r n * (sampleMean (fun i => X i ω) n - ∫ x, x ∂μ)) atTop S
      (fun _ => P) P') :
    TendstoInDistribution
      (fun n ω => (primL1 (lorenzSlowProcL1 μ r (fun i => X i ω) n),
        r n * (sampleMean (fun i => X i ω) n - ∫ x, x ∂μ))) atTop
      (fun ω' => ((-(S ω') / ∫ x, x ∂μ) • primL1 (lorenzL1 μ), S ω'))
      (fun _ => P) P' := by
  have hg : Continuous fun p : Lp ℝ 1 unifP × ℝ => (primL1 p.1, p.2) := by fun_prop
  have h := (lorenzSlow_tendsto_L1 hX hint h2 hμ hr hS).continuous_comp hg
  have e : (fun ω' => ((-(S ω') / ∫ x, x ∂μ) • primL1 (lorenzL1 μ), S ω')) =
      (fun p : Lp ℝ 1 unifP × ℝ => (primL1 p.1, p.2)) ∘
      (fun ω' => ((-(S ω') / ∫ x, x ∂μ) • lorenzL1 μ, S ω')) := by
    funext ω'
    simp [map_smul]
  rw [e]
  exact h

/-! ### Non-tightness in the uniform norm -/

theorem lorenzSlow_eq_zero_of_le_ofReal {a : ℝ≥0∞} (ha : a ≠ ∞)
    (h : ∀ ε > 0, a ≤ ENNReal.ofReal ε) : a = 0 := by
  by_contra h0
  have hpos : 0 < a.toReal := ENNReal.toReal_pos h0 ha
  have := (ENNReal.le_ofReal_iff_toReal_le ha (by positivity)).mp (h (a.toReal / 2)
    (by positivity))
  linarith

/-- **Non-tightness**: under the hypotheses of `lorenzSlow_tendsto_L1`, if `r_n (L̂_n - L)` is
asymptotically tight in the uniform norm on `[0, 1]`, then `S = 0` a.s.

Proof: a compact `K ⊆ C([0, 1])` is equicontinuous at `1`, and every path vanishes at `1`; so on
the event that the path is uniformly within `η` of `K`, `|r_n (L̂_n - L)| < 3η` on `(1 - δ, 1)`,
and `Φ(f) = ∫_{(1-δ, 1)} |f|` is at most `3ηδ` there. `Φ` is continuous on `L¹(0, 1)`, and
`Φ(-L S/m) ≥ |S| δ/(2|m|)` once `L > 1/2` on `(1 - δ, 1)`; the portmanteau theorem gives
`P(|S| > 6 |m| η) ≤ ε`. No Prokhorov argument is needed. -/
theorem lorenzSlow_ae_eq_zero_of_unifAsympTight (hX : IIDSample μ P X) (hint : Integrable id μ)
    (h2 : LeftSecondMoment μ) (hμ : ∫ x, x ∂μ ≠ 0) {r : ℕ → ℝ}
    (hr : Tendsto (fun n => r n / √(n : ℝ)) atTop (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {S : Ω' → ℝ}
    (hS : TendstoInDistribution
      (fun n ω => r n * (sampleMean (fun i => X i ω) n - ∫ x, x ∂μ)) atTop S
      (fun _ => P) P')
    (hT : IsUnifAsympTight P (fun n ω => lorenzSlowProc μ r (fun i => X i ω) n)) :
    ∀ᵐ ω' ∂P', S ω' = 0 := by
  have := hX.isProbabilityMeasure
  set m := ∫ x, x ∂μ with hmdef
  have hμ1 : genLorenz μ 1 = m := genLorenz_one hint
  have hμ1' : genLorenz μ 1 ≠ 0 := hμ1 ▸ hμ
  have hμp : 0 < |m| := abs_pos.mpr hμ
  have hpair := lorenzSlow_tendsto_L1 hX hint h2 hμ hr hS
  have hZ : TendstoInDistribution (fun n ω => lorenzSlowProcL1 μ r (fun i => X i ω) n) atTop
      (fun ω' => (-(S ω') / m) • lorenzL1 μ) (fun _ => P) P' :=
    hpair.continuous_comp continuous_fst
  have hD1 := isIntegrableCDF_cdf hint
  have hGLc : ContinuousOn (genLorenz μ) (Icc 0 1) := by
    have h : IntegrableOn (quantileFn (cdf μ)) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioo]
      exact hD1.2
    have := intervalIntegral.continuousOn_primitive_interval h
    rw [uIcc_of_le zero_le_one] at this
    exact this
  have hLc : Tendsto (fun u : unitInterval => lorenz μ u) (𝓝 1) (𝓝 1) := by
    have hc : Continuous fun u : unitInterval => genLorenz μ u :=
      hGLc.comp_continuous continuous_subtype_val fun u => u.2
    have h := (hc.tendsto 1).div_const (genLorenz μ 1)
    simp only [Set.Icc.coe_one, div_self hμ1'] at h
    exact h
  have hmem : ∀ u (hu : u ∈ Ioo (0 : ℝ) 1) (δ : ℝ), u ∈ Ioi (1 - δ) →
      dist (⟨u, hu.1.le, hu.2.le⟩ : unitInterval) 1 < δ := by
    intro u hu δ hus
    rw [Subtype.dist_eq, Real.dist_eq]
    simp only [Set.Icc.coe_one]
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hu.2])]
    linarith [mem_Ioi.mp hus]
  -- the key estimate
  have hkey : ∀ t > 0, ∀ ε > 0, P' {ω' | t < |S ω'|} ≤ ENNReal.ofReal ε := by
    intro t ht ε hε
    obtain ⟨K, hK, hKn⟩ := hT ε hε
    set η := t / (6 * |m|) with hηdef
    have hη : 0 < η := by positivity
    have hev := (lorenzSlow_eventually_equicont hK hη).and
      (hLc.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1)))
    obtain ⟨δ, hδ, hδu⟩ := Metric.eventually_nhds_iff.mp hev
    set s : Set ℝ := Ioi (1 - δ) with hsdef
    set Φ : Lp ℝ 1 unifP → ℝ := fun g => ∫ u in s, |g u| ∂unifP with hΦdef
    have hΦc : Continuous Φ := (lorenzSlow_lipschitz_tail s).continuous
    set ms := unifP.real s with hmsdef
    have hms : 0 < ms := by
      have hsub : Ioo (max (1 - δ) (1 / 2)) 1 ⊆ s ∩ Ioo 0 1 := by
        intro u hu
        exact ⟨lt_of_le_of_lt (le_max_left _ _) hu.1,
          lt_of_le_of_lt (by norm_num) (lt_of_le_of_lt (le_max_right _ _) hu.1), hu.2⟩
      have hlt : max (1 - δ) (1 / 2) < (1 : ℝ) := max_lt (by linarith) (by norm_num)
      have hpos : 0 < unifP s := by
        rw [Measure.restrict_apply measurableSet_Ioi]
        refine lt_of_lt_of_le ?_ (measure_mono hsub)
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (by linarith)
      exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
    have hIoo : ∀ᵐ u ∂unifP, u ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
    -- the bound on the good event
    have hgood : ∀ n ω, (∃ f ∈ K, ∀ u : unitInterval,
        |lorenzSlowProc μ r (fun i => X i ω) n u - f u| < η) →
        Φ (lorenzSlowProcL1 μ r (fun i => X i ω) n) ≤ 3 * η * ms := by
      rintro n ω ⟨f, hfK, hf⟩
      have h1 := coeFn_lorenzSlowProcL1 hint r (fun i => X i ω) n
      have hae : ∀ᵐ u ∂(unifP.restrict s),
          |(lorenzSlowProcL1 μ r (fun i => X i ω) n : ℝ → ℝ) u| ≤ 3 * η := by
        filter_upwards [ae_restrict_of_ae h1, ae_restrict_of_ae hIoo,
          ae_restrict_mem measurableSet_Ioi] with u hu1 hu2 hus
        rw [hu1]
        have hv := (hδu (hmem u hu2 δ hus)).1 f hfK
        have hz1 := hf ⟨u, hu2.1.le, hu2.2.le⟩
        have hz2 := hf 1
        simp only [Set.Icc.coe_one, lorenzSlowProc_one hint hμ, zero_sub,
          abs_neg] at hz2
        have e1 := abs_sub_le (lorenzSlowProc μ r (fun i => X i ω) n u)
          (f ⟨u, hu2.1.le, hu2.2.le⟩) (f 1)
        have e2 : |lorenzSlowProc μ r (fun i => X i ω) n u| ≤
            |lorenzSlowProc μ r (fun i => X i ω) n u - f 1| + |f 1| := by
          have := abs_sub_le (lorenzSlowProc μ r (fun i => X i ω) n u) (f 1) 0
          simpa using this
        have hz1' : |lorenzSlowProc μ r (fun i => X i ω) n u - f ⟨u, hu2.1.le, hu2.2.le⟩| <
            η := hz1
        linarith
      have hint1 : Integrable (fun u => |(lorenzSlowProcL1 μ r (fun i => X i ω) n : ℝ → ℝ) u|)
          (unifP.restrict s) := (L1.integrable_coeFn _).abs.restrict
      calc Φ (lorenzSlowProcL1 μ r (fun i => X i ω) n) ≤ ∫ _ in s, 3 * η ∂unifP :=
            integral_mono_ae hint1 (integrable_const _) hae
        _ = 3 * η * ms := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    -- the lower bound at the limit
    have hlow : ∀ c : ℝ, |c| * (ms / 2) ≤ Φ (c • lorenzL1 μ) := by
      intro c
      have h1 := coeFn_lorenzL1 hint
      have hae : ∀ᵐ u ∂(unifP.restrict s), |c| * (1 / 2) ≤
          |((c • lorenzL1 μ : Lp ℝ 1 unifP) : ℝ → ℝ) u| := by
        filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c (lorenzL1 μ)),
          ae_restrict_of_ae h1, ae_restrict_of_ae hIoo, ae_restrict_mem measurableSet_Ioi]
          with u hu1 hu2 hu3 hus
        rw [hu1, Pi.smul_apply, hu2, smul_eq_mul, abs_mul]
        have := (hδu (hmem u hu3 δ hus)).2
        exact mul_le_mul_of_nonneg_left (this.le.trans (le_abs_self _)) (abs_nonneg _)
      have hint1 : Integrable
          (fun u => |((c • lorenzL1 μ : Lp ℝ 1 unifP) : ℝ → ℝ) u|)
          (unifP.restrict s) := (L1.integrable_coeFn _).abs.restrict
      calc |c| * (ms / 2) = ∫ _ in s, |c| * (1 / 2) ∂unifP := by
            rw [setIntegral_const, smul_eq_mul]; ring
        _ ≤ Φ (c • lorenzL1 μ) :=
            integral_mono_ae (integrable_const _) hint1 hae
    -- the portmanteau theorem
    have hΦZ := hZ.continuous_comp hΦc
    have hpm := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hΦZ.tendsto
      (isOpen_Ioi (a := 3 * η * ms))
    simp only [ProbabilityMeasure.coe_mk] at hpm
    rw [Measure.map_apply_of_aemeasurable hΦZ.aemeasurable_limit measurableSet_Ioi] at hpm
    have hlim : liminf (fun n => (P.map (Φ ∘ fun ω => lorenzSlowProcL1 μ r (fun i => X i ω) n))
        (Ioi (3 * η * ms))) atTop ≤ ENNReal.ofReal ε := by
      refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
      filter_upwards [hKn η hη] with n hn
      rw [Measure.map_apply_of_aemeasurable (hΦZ.forall_aemeasurable n) measurableSet_Ioi]
      refine (measure_mono ?_).trans hn
      intro ω hω hex
      have := hgood n ω hex
      simp only [mem_preimage, Function.comp_apply, mem_Ioi] at hω
      linarith
    refine le_trans (measure_mono fun ω' hω' => ?_) (hpm.trans hlim)
    simp only [mem_ofPred_eq] at hω'
    simp only [mem_preimage, Function.comp_apply, mem_Ioi]
    refine lt_of_lt_of_le ?_ (hlow _)
    have e : |-(S ω') / m| * (ms / 2) - 3 * η * ms = ms / (2 * |m|) * (|S ω'| - t) := by
      rw [abs_div, abs_neg, hηdef]
      field_simp
      ring
    have : 0 < ms / (2 * |m|) * (|S ω'| - t) := mul_pos (by positivity) (by linarith)
    linarith
  -- conclusion
  have hnull : ∀ t > 0, P' {ω' | t < |S ω'|} = 0 := fun t ht =>
    lorenzSlow_eq_zero_of_le_ofReal (measure_ne_top _ _) (hkey t ht)
  rw [ae_iff]
  refine measure_mono_null (fun ω' hω' => ?_) (measure_iUnion_null fun k : ℕ =>
    hnull (1 / ((k : ℝ) + 1)) (by positivity))
  have hpos : 0 < |S ω'| := abs_pos.mpr hω'
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
  exact mem_iUnion.mpr ⟨k, hk⟩

/-- **Non-tightness**: if `S` is not almost surely zero, then `r_n (L̂_n - L)` is not
asymptotically tight (hence not tight) in the uniform norm on `[0, 1]`. -/
theorem lorenzSlow_not_unifAsympTight (hX : IIDSample μ P X) (hint : Integrable id μ)
    (h2 : LeftSecondMoment μ) (hμ : ∫ x, x ∂μ ≠ 0) {r : ℕ → ℝ}
    (hr : Tendsto (fun n => r n / √(n : ℝ)) atTop (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {S : Ω' → ℝ}
    (hS : TendstoInDistribution
      (fun n ω => r n * (sampleMean (fun i => X i ω) n - ∫ x, x ∂μ)) atTop S
      (fun _ => P) P')
    (hS0 : ¬ ∀ᵐ ω' ∂P', S ω' = 0) :
    ¬ IsUnifAsympTight P (fun n ω => lorenzSlowProc μ r (fun i => X i ω) n) := fun hT =>
  hS0 (lorenzSlow_ae_eq_zero_of_unifAsympTight hX hint h2 hμ hr hS hT)

/-! ### The Gini coefficient -/

/-- **Slower-rate Gini limit**: under the hypotheses of `lorenzSlow_tendsto_L1`,
`(r_n (ĝ_n - g), r_n (X̄_n - m)) ⇝ ((1 - g) S/m, S)`, with `g = 1 - 2 ∫_0^1 L`. The scale is
`(1 - g)/m = 2 ∫_0^1 L/m`, with a positive sign. -/
theorem lorenzSlow_gini (hX : IIDSample μ P X) (hint : Integrable id μ)
    (h2 : LeftSecondMoment μ) (hμ : ∫ x, x ∂μ ≠ 0) {r : ℕ → ℝ}
    (hr : Tendsto (fun n => r n / √(n : ℝ)) atTop (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {S : Ω' → ℝ}
    (hS : TendstoInDistribution
      (fun n ω => r n * (sampleMean (fun i => X i ω) n - ∫ x, x ∂μ)) atTop S
      (fun _ => P) P') :
    TendstoInDistribution
      (fun n ω => (r n * (empGini (fun i => X i ω) n - gini μ),
        r n * (sampleMean (fun i => X i ω) n - ∫ x, x ∂μ))) atTop
      (fun ω' => ((1 - gini μ) / (∫ x, x ∂μ) * S ω', S ω'))
      (fun _ => P) P' := by
  have := hX.isProbabilityMeasure
  set g : Lp ℝ 1 unifP × ℝ → ℝ × ℝ := fun p => (-2 * ∫ u, (p.1 : ℝ → ℝ) u ∂unifP, p.2)
    with hgdef
  have hg : Continuous g := by
    refine Continuous.prodMk ?_ continuous_snd
    exact continuous_const.mul (continuous_integral.comp continuous_fst)
  have h := (lorenzSlow_tendsto_L1 hX hint h2 hμ hr hS).continuous_comp hg
  have e1 : (fun n ω => (r n * (empGini (fun i => X i ω) n - gini μ),
      r n * (sampleMean (fun i => X i ω) n - ∫ x, x ∂μ))) = fun n => g ∘
      (fun ω => (lorenzSlowProcL1 μ r (fun i => X i ω) n,
        r n * (sampleMean (fun i => X i ω) n - ∫ x, x ∂μ))) := by
    funext n ω
    simp only [hgdef, Function.comp_apply, lorenzSlow_integral_procL1 hint, empGini, gini_eq]
    congr 1
    ring
  have e2 : (fun ω' => ((1 - gini μ) / (∫ x, x ∂μ) * S ω', S ω')) = g ∘
      (fun ω' => ((-(S ω') / ∫ x, x ∂μ) • lorenzL1 μ, S ω')) := by
    funext ω'
    simp only [hgdef, Function.comp_apply, gini_eq]
    rw [integral_congr_ae (Lp.coeFn_smul _ _)]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul, lorenzSlow_integral_lorenzL1 hint]
    congr 1
    field_simp
    ring
  rw [e1, e2]
  exact h

/-! ### Nonnegative variables -/

/-- **Slower-rate Lorenz limits for `X ≥ 0`, `0 < m = E X < ∞`**, `r_n/√n → 0`,
`r_n (X̄_n - m) ⇝ S`: `(r_n (L̂_n - L), r_n (X̄_n - m)) ⇝ (-L S/m, S)` in `L¹(0, 1) × ℝ` and in
`A(0, 1) × ℝ`, and if `S` is not a.s. zero, `r_n (L̂_n - L)` is not asymptotically tight in the
uniform norm on `[0, 1]`. -/
theorem lorenzSlow_of_nonneg (hX : IIDSample μ P X) (hint : Integrable id μ)
    (hpos : ∀ᵐ x ∂μ, 0 ≤ x) (hμ : 0 < ∫ x, x ∂μ) {r : ℕ → ℝ}
    (hr : Tendsto (fun n => r n / √(n : ℝ)) atTop (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {S : Ω' → ℝ}
    (hS : TendstoInDistribution
      (fun n ω => r n * (sampleMean (fun i => X i ω) n - ∫ x, x ∂μ)) atTop S
      (fun _ => P) P') :
    TendstoInDistribution
      (fun n ω => (lorenzSlowProcL1 μ r (fun i => X i ω) n,
        r n * (sampleMean (fun i => X i ω) n - ∫ x, x ∂μ))) atTop
      (fun ω' => ((-(S ω') / ∫ x, x ∂μ) • lorenzL1 μ, S ω'))
      (fun _ => P) P' ∧
    TendstoInDistribution
      (fun n ω => (primL1 (lorenzSlowProcL1 μ r (fun i => X i ω) n),
        r n * (sampleMean (fun i => X i ω) n - ∫ x, x ∂μ))) atTop
      (fun ω' => ((-(S ω') / ∫ x, x ∂μ) • primL1 (lorenzL1 μ), S ω'))
      (fun _ => P) P' ∧
    ((¬ ∀ᵐ ω' ∂P', S ω' = 0) →
      ¬ IsUnifAsympTight P (fun n ω => lorenzSlowProc μ r (fun i => X i ω) n)) := by
  have h2 : LeftSecondMoment μ := by
    refine MemLp.zero.ae_eq ?_
    filter_upwards [hpos] with x hx
    rw [Pi.zero_apply]
    exact (max_eq_right (by linarith)).symm
  exact ⟨lorenzSlow_tendsto_L1 hX hint h2 hμ.ne' hr hS,
    lorenzSlow_tendsto_A hX hint h2 hμ.ne' hr hS,
    lorenzSlow_not_unifAsympTight hX hint h2 hμ.ne' hr hS⟩

end Process

/-! ### The Pareto law -/

section Pareto

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}

/-- The cdf of a law with `μ(x, ∞) = x^{-α}` for `x ≥ 1`. -/
theorem cdf_of_paretoTail (hPar : ∀ x : ℝ, 1 ≤ x → μ (Ioi x) = ENNReal.ofReal (x ^ (-α)))
    (x : ℝ) : cdf μ x = if 1 ≤ x then 1 - x ^ (-α) else 0 := by
  have hc : ∀ y, cdf μ y = 1 - μ.real (Ioi y) := by
    intro y
    have h := measureReal_add_measureReal_compl (μ := μ) (measurableSet_Iic (a := y))
    rw [compl_Iic, probReal_univ] at h
    rw [cdf_eq_real]
    linarith
  have ht : ∀ y, 1 ≤ y → μ.real (Ioi y) = y ^ (-α) := by
    intro y hy
    rw [measureReal_def, hPar y hy, ENNReal.toReal_ofReal (Real.rpow_nonneg (by linarith) _)]
  split_ifs with hx
  · rw [hc, ht x hx]
  · have h1 : cdf μ 1 = 0 := by rw [hc, ht 1 le_rfl, Real.one_rpow]; ring
    have hmono := monotone_cdf μ (le_of_lt (not_le.mp hx))
    have hnn := cdf_nonneg μ x
    linarith

/-- The quantile `Q(v) = (1 - v)^{-1/α}` on `(0, 1)` of a law with `μ(x, ∞) = x^{-α}`,
`x ≥ 1`. -/
theorem quantile_of_paretoTail (hα : 0 < α)
    (hPar : ∀ x : ℝ, 1 ≤ x → μ (Ioi x) = ENNReal.ofReal (x ^ (-α))) {v : ℝ}
    (hv : v ∈ Ioo (0 : ℝ) 1) : quantile μ v = (1 - v) ^ (-1 / α) := by
  have h1v : 0 < 1 - v := by linarith [hv.2]
  have hz : -1 / α < 0 := by rw [neg_div]; exact neg_neg_of_pos (by positivity)
  have hq1 : 1 ≤ (1 - v) ^ (-1 / α) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1v (by linarith [hv.1]) hz.le
  have hset : {x | v ≤ cdf μ x} = Ici ((1 - v) ^ (-1 / α)) := by
    ext x
    simp only [mem_ofPred_eq, mem_Ici, cdf_of_paretoTail hPar x]
    split_ifs with hx
    · have hx0 : 0 < x := by linarith
      have hxa : 0 < x ^ (-α) := Real.rpow_pos_of_pos hx0 _
      have hxx : (x ^ (-α)) ^ (-1 / α) = x := by
        rw [← Real.rpow_mul hx0.le, show -α * (-1 / α) = 1 by field_simp, Real.rpow_one]
      have e : v ≤ 1 - x ^ (-α) ↔ x ^ (-α) ≤ 1 - v := by
        constructor <;> intro h <;> linarith
      rw [e, ← Real.rpow_le_rpow_iff_of_neg h1v hxa hz, hxx]
    · constructor
      · intro h; linarith [hv.1]
      · intro h; linarith [not_le.mp hx]
  rw [quantile, quantileFn, hset, csInf_Ici]

/-- The generalized Lorenz curve `GL(u) = (1 - (1 - u)^{1 - 1/α})/(1 - 1/α)` on `[0, 1]` of a
law with `μ(x, ∞) = x^{-α}`, `x ≥ 1`, `α > 1`. -/
theorem genLorenz_of_paretoTail (hα : 1 < α)
    (hPar : ∀ x : ℝ, 1 ≤ x → μ (Ioi x) = ENNReal.ofReal (x ^ (-α))) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    genLorenz μ u = (1 - (1 - u) ^ (1 - 1 / α)) / (1 - 1 / α) := by
  have hα0 : 0 < α := by linarith
  have hp : -1 < -1 / α := by
    rw [neg_div, neg_lt_neg_iff]; exact (div_lt_one hα0).mpr hα
  have e1 : genLorenz μ u = ∫ v in (0 : ℝ)..u, (1 - v) ^ (-1 / α) := by
    unfold genLorenz intQuantileFn
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with v hv1 hv
    rw [uIoc_of_le hu.1] at hv
    exact quantile_of_paretoTail hα0 hPar ⟨hv.1, lt_of_le_of_ne (hv.2.trans hu.2) hv1⟩
  have e2 := intervalIntegral.integral_comp_sub_left (f := fun x : ℝ => x ^ (-1 / α))
    (a := 0) (b := u) 1
  simp only [sub_zero] at e2
  rw [e1, e2, integral_rpow (Or.inl hp), Real.one_rpow, show -1 / α + 1 = 1 - 1 / α by ring]

/-- A law with `μ(x, ∞) = x^{-α}`, `x ≥ 1`, `α > 1`, has a finite mean. -/
theorem integrable_of_paretoTail (hα : 1 < α)
    (hPar : ∀ x : ℝ, 1 ≤ x → μ (Ioi x) = ENNReal.ofReal (x ^ (-α))) :
    Integrable id μ := by
  have hG := isCDF_cdf μ
  have hα0 : 0 < α := by linarith
  have hp : -1 < -1 / α := by
    rw [neg_div, neg_lt_neg_iff]; exact (div_lt_one hα0).mpr hα
  have hQ : IntegrableOn (quantileFn (cdf μ)) (Ioo 0 1) := by
    have h1 : IntervalIntegrable (fun x : ℝ => x ^ (-1 / α)) volume 1 0 :=
      intervalIntegral.intervalIntegrable_rpow' hp
    have h2 := h1.comp_sub_left 1
    simp only [sub_self, sub_zero] at h2
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h2
    exact h2.congr_fun (fun v hv => (quantile_of_paretoTail hα0 hPar hv).symm)
      measurableSet_Ioo
  have hq : Integrable (quantileMk (cdf μ)) unifP := hQ.congr hG.quantileFn_ae_eq_quantileMk
  have h3 : Integrable id (unifP.map (quantileMk (cdf μ))) :=
    (integrable_map_measure aestronglyMeasurable_id
      (measurable_quantileMk _).aemeasurable).mpr hq
  rwa [map_quantileMk_cdf] at h3

/-- A law with `μ(x, ∞) = x^{-α}`, `x ≥ 1`, `1 < α < 2`, has an infinite second moment. -/
theorem not_memLp_two_of_paretoTail (hα1 : 1 < α) (hα2 : α < 2)
    (hPar : ∀ x : ℝ, 1 ≤ x → μ (Ioi x) = ENNReal.ofReal (x ^ (-α))) :
    ¬ MemLp id 2 μ := by
  intro h2
  have hG := isCDF_cdf μ
  have hα0 : 0 < α := by linarith
  have hsq : Integrable (fun x : ℝ => x ^ 2) μ := h2.integrable_sq
  have hsm : AEStronglyMeasurable (fun x : ℝ => x ^ 2) (unifP.map (quantileMk (cdf μ))) :=
    (measurable_id.pow_const 2).aestronglyMeasurable
  rw [← map_quantileMk_cdf μ] at hsq
  have h4 : Integrable (fun v => quantileMk (cdf μ) v ^ 2) unifP :=
    (integrable_map_measure hsm (measurable_quantileMk _).aemeasurable).mp hsq
  have h5 : IntegrableOn (fun v => (quantileFn (cdf μ) v) ^ 2) (Ioo 0 1) :=
    h4.congr (hG.quantileFn_ae_eq_quantileMk.symm.fun_comp (· ^ 2))
  have h6 : IntegrableOn (fun v : ℝ => (1 - v) ^ (-2 / α)) (Ioo 0 1) := by
    refine h5.congr_fun (fun v hv => ?_) measurableSet_Ioo
    show quantile μ v ^ 2 = (1 - v) ^ (-2 / α)
    rw [quantile_of_paretoTail hα0 hPar hv, ← Real.rpow_natCast,
      ← Real.rpow_mul (by linarith [hv.2])]
    congr 1
    push_cast
    ring
  have h7 : IntegrableOn (fun x : ℝ => x ^ (-2 / α)) (Ioo 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h6 ⊢
    have := h6.comp_sub_left 1
    simp only [sub_sub_cancel, sub_self, sub_zero] at this
    exact this.symm
  have h8 := (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mp h7
  have h9 : 1 < 2 / α := (one_lt_div hα0).mpr hα2
  rw [neg_div] at h8
  linarith

/-- A law with `μ(x, ∞) = x^{-α}` for `x ≥ 1` is carried by `(1, ∞)`. -/
theorem ae_one_lt_of_paretoTail
    (hPar : ∀ x : ℝ, 1 ≤ x → μ (Ioi x) = ENNReal.ofReal (x ^ (-α))) : ∀ᵐ x ∂μ, 1 < x := by
  have h1 : μ (Ioi 1) = 1 := by rw [hPar 1 le_rfl, Real.one_rpow, ENNReal.ofReal_one]
  have := (prob_compl_eq_zero_iff (measurableSet_Ioi (a := (1 : ℝ)))).mpr h1
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) this
  simpa using hx

end Pareto

/-! ### The stable kernel and nondegeneracy of the stable law -/

/-- The integrand `(e^{itx} - 1 - itx) x^{-α-1}` of the exponent of the stable characteristic
function. -/
noncomputable def paretoStableKernel (α t x : ℝ) : ℂ :=
  (Complex.exp (t * x * Complex.I) - 1 - t * x * Complex.I) * ((x ^ (-α - 1) : ℝ) : ℂ)

section Kernel

variable {α : ℝ}

theorem norm_paretoStableKernel_one_le_of_le_one {α x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    ‖paretoStableKernel α 1 x‖ ≤ 3 / 4 * x ^ (1 - α) := by
  have hx0 : 0 < x := hx.1
  have hz : ‖(x : ℂ) * Complex.I‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hx0]
    exact hx.2
  have hb := Complex.exp_bound hz (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, zero_add] at hb
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hx0] at hb
  unfold paretoStableKernel
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
  have e : Complex.exp (((1 : ℝ) : ℂ) * x * Complex.I) - 1 - ((1 : ℝ) : ℂ) * x * Complex.I =
      Complex.exp (x * Complex.I) - (1 + x * Complex.I) := by
    simp only [Complex.ofReal_one, one_mul]; ring
  rw [e]
  have hpow : x ^ 2 * x ^ (-α - 1) = x ^ (1 - α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx0]
    congr 1
    push_cast
    ring
  have hb' : ‖Complex.exp (x * Complex.I) - (1 + x * Complex.I)‖ ≤ x ^ 2 * (3 / 4) := by
    convert hb using 2
    norm_num [Nat.factorial]
  calc ‖Complex.exp (x * Complex.I) - (1 + x * Complex.I)‖ * x ^ (-α - 1) ≤
        x ^ 2 * (3 / 4) * x ^ (-α - 1) :=
        mul_le_mul_of_nonneg_right hb' (Real.rpow_nonneg hx0.le _)
    _ = 3 / 4 * (x ^ 2 * x ^ (-α - 1)) := by ring
    _ = 3 / 4 * x ^ (1 - α) := by rw [hpow]

theorem norm_paretoStableKernel_one_le_of_one_lt {α x : ℝ} (hx : 1 < x) :
    ‖paretoStableKernel α 1 x‖ ≤ 3 * x ^ (-α) := by
  have hx0 : 0 < x := by linarith
  unfold paretoStableKernel
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
  simp only [Complex.ofReal_one, one_mul]
  have h1 : ‖Complex.exp (x * Complex.I) - 1 - x * Complex.I‖ ≤ 3 * x := by
    have a1 := norm_sub_le (Complex.exp (x * Complex.I) - 1) (x * Complex.I)
    have a2 := norm_sub_le (Complex.exp (x * Complex.I)) 1
    rw [Complex.norm_exp_ofReal_mul_I, norm_one] at a2
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hx0] at a1
    linarith
  have hpow : x * x ^ (-α - 1) = x ^ (-α) := by
    have := Real.rpow_add hx0 1 (-α - 1)
    rw [Real.rpow_one, show (1 : ℝ) + (-α - 1) = -α by ring] at this
    exact this.symm
  calc ‖Complex.exp (x * Complex.I) - 1 - x * Complex.I‖ * x ^ (-α - 1) ≤
        3 * x * x ^ (-α - 1) := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hx0.le _)
    _ = 3 * x ^ (-α) := by rw [mul_assoc, hpow]

theorem measurable_paretoStableKernel (α t : ℝ) : Measurable (paretoStableKernel α t) := by
  unfold paretoStableKernel
  fun_prop

theorem integrableOn_paretoStableKernel_one (hα1 : 1 < α) (hα2 : α < 2) :
    IntegrableOn (paretoStableKernel α 1) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  constructor
  · have hb : IntegrableOn (fun x : ℝ => 3 / 4 * x ^ (1 - α)) (Ioc 0 1) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      exact ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr (by linarith)).const_mul _
    refine hb.mono' (measurable_paretoStableKernel α 1).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact norm_paretoStableKernel_one_le_of_le_one hx
  · have hb : IntegrableOn (fun x : ℝ => 3 * x ^ (-α)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _
    refine hb.mono' (measurable_paretoStableKernel α 1).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact norm_paretoStableKernel_one_le_of_one_lt hx

theorem re_paretoStableKernel_one (α x : ℝ) :
    (paretoStableKernel α 1 x).re = (Real.cos x - 1) * x ^ (-α - 1) := by
  unfold paretoStableKernel
  simp [Complex.mul_re, Complex.sub_re, Complex.exp_ofReal_mul_I_re]

/-- `Re ∫_0^∞ (e^{ix} - 1 - ix) x^{-α-1} dx = ∫_0^∞ (cos x - 1) x^{-α-1} dx < 0`. -/
theorem re_integral_paretoStableKernel_one_lt_zero (hα1 : 1 < α) (hα2 : α < 2) :
    (∫ x in Ioi (0 : ℝ), paretoStableKernel α 1 x).re < 0 := by
  have hk := integrableOn_paretoStableKernel_one hα1 hα2
  have hre : (∫ x in Ioi (0 : ℝ), paretoStableKernel α 1 x).re =
      ∫ x in Ioi (0 : ℝ), (Real.cos x - 1) * x ^ (-α - 1) := by
    have h := integral_re hk
    simp only [RCLike.re_to_complex, re_paretoStableKernel_one] at h
    exact h.symm
  rw [hre]
  have hgi : IntegrableOn (fun x : ℝ => (Real.cos x - 1) * x ^ (-α - 1)) (Ioi 0) :=
    hk.re.congr_fun (fun x _ => re_paretoStableKernel_one α x) measurableSet_Ioi
  have hpos : 0 < ∫ x in Ioi (0 : ℝ), -((Real.cos x - 1) * x ^ (-α - 1)) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub : Ioo (Real.pi / 2) Real.pi ⊆
          Function.support (fun x : ℝ => -((Real.cos x - 1) * x ^ (-α - 1))) ∩ Ioi 0 := by
        intro x hx
        have hx0 : 0 < x := by linarith [hx.1, Real.pi_pos]
        have hc : Real.cos x < 0 :=
          Real.cos_neg_of_pi_div_two_lt_of_lt hx.1 (by linarith [hx.2, Real.pi_pos])
        have hr : 0 < x ^ (-α - 1) := Real.rpow_pos_of_pos hx0 _
        refine ⟨?_, hx0⟩
        rw [Function.mem_support]
        have : 0 < -((Real.cos x - 1) * x ^ (-α - 1)) := by
          have := mul_pos (by linarith : 0 < -(Real.cos x - 1)) hr
          linarith
        exact this.ne'
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith [Real.pi_pos])
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have h1 : 0 ≤ x ^ (-α - 1) := Real.rpow_nonneg (le_of_lt hx) _
      have h2 := Real.cos_le_one x
      have := mul_nonneg (by linarith : 0 ≤ -(Real.cos x - 1)) h1
      simp only [Pi.zero_apply]
      linarith
    · exact hgi.neg
  rw [integral_neg] at hpos
  linarith

/-- A law whose characteristic function at `1` is `exp(α ∫_0^∞ (e^{ix} - 1 - ix) x^{-α-1} dx)`,
`1 < α < 2`, is not a point mass at `0`. -/
theorem not_ae_eq_zero_of_charFun_paretoStable (hα1 : 1 < α) (hα2 : α < 2)
    (ν : ProbabilityMeasure ℝ)
    (hcf : charFun (ν : Measure ℝ) 1 =
      Complex.exp (α * ∫ x in Ioi (0 : ℝ), paretoStableKernel α 1 x)) :
    ¬ ∀ᵐ x ∂(ν : Measure ℝ), x = 0 := by
  intro h0
  have h1 : charFun (ν : Measure ℝ) 1 = 1 := by
    rw [charFun_apply_real]
    have : ∫ x, Complex.exp (((1 : ℝ) : ℂ) * x * Complex.I) ∂(ν : Measure ℝ) =
        ∫ _x, (1 : ℂ) ∂(ν : Measure ℝ) := by
      refine integral_congr_ae ?_
      filter_upwards [h0] with x hx
      simp [hx]
    rw [this, integral_const]
    simp
  rw [h1] at hcf
  have hn := congrArg norm hcf
  rw [norm_one, Complex.norm_exp] at hn
  have hre : ((α : ℂ) * ∫ x in Ioi (0 : ℝ), paretoStableKernel α 1 x).re < 0 := by
    rw [Complex.re_ofReal_mul]
    exact mul_neg_of_pos_of_neg (by linarith) (re_integral_paretoStableKernel_one_lt_zero hα1 hα2)
  have := Real.exp_lt_exp.mpr hre
  rw [Real.exp_zero] at this
  linarith

end Kernel

end QuantileProcess.IntegratedQuantile
