/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.PPProcess.SecondMoment
import QuantileProcess.QuantileL1.LowerBound
import QuantileProcess.QuantileL1.MeasureCompare
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Necessity of absolute continuity (Theorem 3)

If `√n (R_n - R)` converges in distribution in `L¹(0, 1)` to some random element `ζ`, then the
P–P curve `R` is absolutely continuous on `[0, 1]`
(`absolutelyContinuousOnInterval_ppCurve`).

Let `H` be the cdf of `F(Y_i)`; by Lemma 2 its quantile function is `R` almost everywhere. The
proof follows the paper's bound (8), in the form
`E ∫ 1(a < H(x) < b) |B(H(x))| dx ≤ E ∫_a^b |ζ| + κ (b - a)` for all `0 ≤ a ≤ b ≤ 1`:

* Lemma 3.4 of the Bernoulli paper (`lintegral_bridge_le_liminf`), applied to the sample
  `{F(Y_i)}` with empirical quantile function `F ∘ Q_n` (Lemma 2), bounds the left side by
  `liminf E √n ∫_a^b |F ∘ Q_n - R|`. That lemma needs no continuity of the quantile function at
  `a` and `b`, so neither does (8) here.
* `√n ∫_a^b |F ∘ Q_n - R| ≤ √n ∫_a^b |R_n - R| + (b - a) √n ‖F_n - F‖_∞`, and
  `E √n ‖F_n - F‖_∞ ≤ κ = 1 + ksSqBound` (Core's uniform second-moment bound; no DKW).
* Lemma 3 and convergence in distribution give `limsup E √n ∫_a^b |R_n - R| ≤ E ∫_a^b |ζ|`.

The left side is `ρ(a, b)` for `ρ = m dR̄`, `m(u) = E |B(u)| > 0`. So `ρ ≤ ν + κ λ` with
`ν(A) = E ∫_A |ζ|`, hence `dR̄ ≪ λ` on `(0, 1)`. As in the Bernoulli paper, `R̄` is then locally
absolutely continuous on `(0, 1)`, so `R̄ = R` there. Finally, `R` is monotone and continuous at
`0` and `1` by construction, so `R(u) = R(0) + ∫_0^u R'` on `[0, 1]`
(`absolutelyContinuousOnInterval_of_local`). The paper instead bounds `dR(A)` for finite unions
of closed intervals directly.

Only the marginals of the sample enter: `X` and `Y` are i.i.d. sequences on a common
probability space with arbitrary dependence. A Brownian bridge is taken as given, as in the
Bernoulli paper's Theorem 3.2.
-/

namespace QuantileProcess.PPProcess

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
  QuantileProcess.QuantileL1
open scoped ENNReal

/-! ### Continuity of `endExt` at the endpoints -/

section EndExt

variable {g : ℝ → ℝ} (hg : MonotoneOn g (Ioo 0 1)) (hg0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ g u)
  (hg1 : ∀ u ∈ Ioo (0 : ℝ) 1, g u ≤ 1)
include hg hg0 hg1

theorem continuousWithinAt_endExt_zero : ContinuousWithinAt (endExt g) (Ici 0) 0 := by
  have hm := monotone_endExt hg hg0 hg1
  have : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have h0 : endExt g 0 = ⨅ v : Ioo (0 : ℝ) 1, g v := ite_eq_left le_rfl
  obtain ⟨v, hv⟩ := exists_lt_of_ciInf_lt
    (show ⨅ v : Ioo (0 : ℝ) 1, g v < (⨅ v : Ioo (0 : ℝ) 1, g v) + ε by linarith)
  refine ⟨v, v.2.1, fun {w} hw hwd => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (show (0 : ℝ) ≤ w from hw)] at hwd
  have h1 : endExt g 0 ≤ endExt g w := hm hw
  have h2 : endExt g w ≤ endExt g v := hm hwd.le
  rw [endExt_of_mem v.2] at h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem continuousWithinAt_endExt_one : ContinuousWithinAt (endExt g) (Iic 1) 1 := by
  have hm := monotone_endExt hg hg0 hg1
  have : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have h1 : endExt g 1 = ⨆ v : Ioo (0 : ℝ) 1, g v := by
    rw [endExt, ite_eq_right (by norm_num), ite_eq_left le_rfl]
  obtain ⟨v, hv⟩ := exists_lt_of_lt_ciSup
    (show (⨆ v : Ioo (0 : ℝ) 1, g v) - ε < ⨆ v : Ioo (0 : ℝ) 1, g v by linarith)
  refine ⟨1 - v, by linarith [v.2.2], fun {w} hw hwd => ?_⟩
  rw [Real.dist_eq, abs_lt] at hwd
  have h2 : endExt g v ≤ endExt g w := hm (by linarith [hwd.1])
  have h3 : endExt g w ≤ endExt g 1 := hm hw
  rw [endExt_of_mem v.2] at h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end EndExt

theorem continuousWithinAt_ppCurve_zero (μX μY : Measure ℝ) [IsProbabilityMeasure μY] :
    ContinuousWithinAt (ppCurve μX μY) (Ici 0) 0 :=
  continuousWithinAt_endExt_zero (monotoneOn_ppCurveFn μX μY) (fun _ _ => cdf_nonneg _ _)
    (fun _ _ => cdf_le_one _ _)

theorem continuousWithinAt_ppCurve_one (μX μY : Measure ℝ) [IsProbabilityMeasure μY] :
    ContinuousWithinAt (ppCurve μX μY) (Iic 1) 1 :=
  continuousWithinAt_endExt_one (monotoneOn_ppCurveFn μX μY) (fun _ _ => cdf_nonneg _ _)
    (fun _ _ => cdf_le_one _ _)

/-! ### Absolute continuity on `[0, 1]` from local absolute continuity -/

/-- A monotone function that is continuous at `0` from the right, continuous at `1` from the
left, and absolutely continuous on every compact subinterval of `(0, 1)` is absolutely continuous
on `[0, 1]`. -/
theorem absolutelyContinuousOnInterval_of_local {R : ℝ → ℝ} (hR : Monotone R)
    (h0 : ContinuousWithinAt R (Ici 0) 0) (h1 : ContinuousWithinAt R (Iic 1) 1)
    (hloc : ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 → AbsolutelyContinuousOnInterval R a b) :
    AbsolutelyContinuousOnInterval R 0 1 := by
  set r := deriv R
  have hr : IntervalIntegrable r volume 0 1 := (hR.monotoneOn _).intervalIntegrable_deriv
  set Pr : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, r t with hPr
  have hPc : ContinuousOn Pr (Icc 0 1) := by
    have := intervalIntegral.continuousOn_primitive_interval' hr left_mem_uIcc
    rwa [uIcc_of_le zero_le_one] at this
  have hrab : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      IntervalIntegrable r volume a b := fun a b ha hb =>
    hr.mono_set (by rw [uIcc_of_le (zero_le_one' ℝ)]; exact uIcc_subset_Icc ha hb)
  set φ : ℝ → ℝ := fun x => R x - Pr x with hφ
  have hkey : ∀ a u : ℝ, a ∈ Ioo (0 : ℝ) 1 → u ∈ Ioo (0 : ℝ) 1 → a ≤ u → φ u = φ a := by
    intro a u ha hu hau
    have h := (hloc a u ha.1 hau hu.2).integral_deriv_eq_sub
    have h2 : Pr u - Pr a = ∫ t in a..u, r t :=
      intervalIntegral.integral_interval_sub_left (hrab 0 u ⟨le_rfl, zero_le_one⟩
        (Ioo_subset_Icc_self hu)) (hrab 0 a ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self ha))
    simp only [hφ]
    linarith
  have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hconst : ∀ u ∈ Ioo (0 : ℝ) 1, φ u = φ (1 / 2) := by
    intro u hu
    rcases le_total u (1 / 2) with h | h
    · exact (hkey u (1 / 2) hu hh h).symm
    · exact hkey (1 / 2) u hh hu h
  have hφ0 : φ 0 = φ (1 / 2) := by
    have hc : ContinuousWithinAt φ (Ioo 0 (1 / 2)) 0 :=
      ((h0.mono Icc_subset_Ici_self).sub (hPc 0 ⟨le_rfl, zero_le_one⟩)).mono
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by norm_num)))
    have : (𝓝[Ioo (0 : ℝ) (1 / 2)] 0).NeBot := left_nhdsWithin_Ioo_neBot (by norm_num)
    refine tendsto_nhds_unique hc.tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (hconst u ⟨hu.1, by linarith [hu.2]⟩).symm
  have hφ1 : φ 1 = φ (1 / 2) := by
    have hc : ContinuousWithinAt φ (Ioo (1 / 2) 1) 1 :=
      ((h1.mono Icc_subset_Iic_self).sub (hPc 1 ⟨zero_le_one, le_rfl⟩)).mono
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) le_rfl))
    have : (𝓝[Ioo (1 / 2 : ℝ) 1] 1).NeBot := right_nhdsWithin_Ioo_neBot (by norm_num)
    refine tendsto_nhds_unique hc.tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (hconst u ⟨by linarith [hu.1], hu.2⟩).symm
  have hP0 : Pr 0 = 0 := intervalIntegral.integral_same
  have hrep : ∀ u ∈ uIcc (0 : ℝ) 1, R 0 + Pr u = R u := by
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    have hu' : φ u = φ 0 := by
      rcases eq_or_lt_of_le hu.1 with h | h
      · rw [← h]
      rcases eq_or_lt_of_le hu.2 with h' | h'
      · rw [h', hφ1, hφ0]
      rw [hconst u ⟨h, h'⟩, hφ0]
    simp only [hφ, hP0, sub_zero] at hu'
    linarith
  have hAC : AbsolutelyContinuousOnInterval ((fun _ => R 0) + Pr) 0 1 :=
    (LipschitzWith.const (R 0)).lipschitzOnWith.absolutelyContinuousOnInterval.add
      (hr.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  exact hAC.congr fun u hu => hrep u hu

/-! ### The law of `F(Y_i)` lives on `[0, 1]` -/

section Support

variable (μX μY : Measure ℝ) [IsProbabilityMeasure μY]

theorem cdf_map_cdf_of_neg {t : ℝ} (ht : t < 0) : cdf (μY.map (cdf μX)) t = 0 := by
  rw [cdf_map_cdf_eq, show cdf μX ⁻¹' Iic t = ∅ from
    eq_empty_of_forall_notMem fun z (hz : cdf μX z ≤ t) =>
      absurd (cdf_nonneg μX z) (not_le.mpr (hz.trans_lt ht)), measureReal_empty]

theorem cdf_map_cdf_of_one_le {t : ℝ} (ht : 1 ≤ t) : cdf (μY.map (cdf μX)) t = 1 := by
  rw [cdf_map_cdf_eq, show cdf μX ⁻¹' Iic t = univ from
    eq_univ_of_forall fun z => ((cdf_le_one μX z).trans ht : cdf μX z ≤ t), probReal_univ]

/-- Condition (1) of the Bernoulli paper holds for the law of `F(Y_i)`. -/
theorem lintegral_sqrt_cdf_map_lt_top :
    ∫⁻ x, ENNReal.ofReal √(cdf (μY.map (cdf μX)) x * (1 - cdf (μY.map (cdf μX)) x)) < ∞ := by
  refine lt_of_le_of_lt (lintegral_mono (g := (Ico (0 : ℝ) 1).indicator 1) fun x => ?_) ?_
  · by_cases hx : x ∈ Ico (0 : ℝ) 1
    · rw [indicator_of_mem hx, Pi.one_apply, ENNReal.ofReal_le_one]
      have h0 := cdf_nonneg (μY.map (cdf μX)) x
      have h1 := cdf_le_one (μY.map (cdf μX)) x
      exact Real.sqrt_le_one.mpr (by nlinarith)
    · rw [indicator_of_notMem hx]
      rw [mem_Ico, not_and_or, not_le, not_lt] at hx
      rcases hx with hx | hx
      · simp [cdf_map_cdf_of_neg μX μY hx]
      · simp [cdf_map_cdf_of_one_le μX μY hx]
  · rw [lintegral_indicator_one measurableSet_Ico, Real.volume_Ico]
    exact ENNReal.ofReal_lt_top

end Support

/-! ### The local bound -/

section Local

variable (μX μY : Measure ℝ) [IsProbabilityMeasure μY]

theorem ofReal_setNorm_ppProcN_eq (x y : ℕ → ℝ) (n : ℕ) (A : Set ℝ) :
    ENNReal.ofReal (setNorm A (ppProcN μX μY x y n)) =
      ENNReal.ofReal √(n : ℝ) * ∫⁻ u in A, ‖ppPlot x y n u - ppCurve μX μY u‖ₑ ∂unifP := by
  rw [ofReal_setNorm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae (ae_restrict_of_ae ((coeFn_ppProcN μX μY x y n).mono fun u hu => ?_))
  dsimp only
  rw [hu, enorm_mul, Real.enorm_of_nonneg (Real.sqrt_nonneg _)]

/-- `√n ∫_a^b |F ∘ Q_n - R̄| ≤ √n ∫_a^b |R_n - R| + (b - a) √n ‖F_n - F‖_∞` for
`0 ≤ a ≤ b ≤ 1`, with `F ∘ Q_n` the empirical quantile function of `{F(y_i)}` and `R̄` the
quantile function of `F(Y_i)`. -/
theorem lintegral_quantile_comp_le (x y : ℕ → ℝ) {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ 1) :
    ENNReal.ofReal √(n : ℝ) * ∫⁻ u in Ioo a b,
        ‖empQuantile (fun i => cdf μX (y i)) n u - quantile (μY.map (cdf μX)) u‖ₑ ≤
      ENNReal.ofReal (setNorm (Ioo a b) (ppProcN μX μY x y n)) +
        ENNReal.ofReal (b - a) * ENNReal.ofReal (√(n : ℝ) * ⨆ t, |empCdf x n t - cdf μX t|) := by
  set DF := ⨆ t, |empCdf x n t - cdf μX t| with hDF
  have hsub : Ioo a b ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo ha hb
  have hres : ∀ f : ℝ → ℝ≥0∞, ∫⁻ u in Ioo a b, f u ∂unifP = ∫⁻ u in Ioo a b, f u := fun f => by
    rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr hsub]
  rw [ofReal_setNorm_ppProcN_eq, hres]
  have hae : ∀ᵐ u ∂(volume.restrict (Ioo a b)),
      quantile (μY.map (cdf μX)) u = ppCurve μX μY u :=
    ae_restrict_of_ae_restrict_of_subset hsub (quantile_map_ae_eq μX μY)
  calc ENNReal.ofReal √(n : ℝ) * ∫⁻ u in Ioo a b,
        ‖empQuantile (fun i => cdf μX (y i)) n u - quantile (μY.map (cdf μX)) u‖ₑ
      = ENNReal.ofReal √(n : ℝ) * ∫⁻ u in Ioo a b,
          ‖cdf μX (empQuantile y n u) - ppCurve μX μY u‖ₑ := by
        congr 1
        refine lintegral_congr_ae ?_
        filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with u h1 hu
        rw [h1, empQuantile_comp (cdf μX).mono y hn (hsub hu)]
    _ ≤ ENNReal.ofReal √(n : ℝ) * ∫⁻ u in Ioo a b,
          (‖ppPlot x y n u - ppCurve μX μY u‖ₑ + ENNReal.ofReal DF) := by
        refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioo fun u hu => ?_)
        rw [ppPlot_of_mem x y n (hsub hu), show cdf μX (empQuantile y n u) - ppCurve μX μY u =
          (empCdf x n (empQuantile y n u) - ppCurve μX μY u) +
            (cdf μX (empQuantile y n u) - empCdf x n (empQuantile y n u)) by ring]
        refine (enorm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [← ofReal_norm, Real.norm_eq_abs, abs_sub_comm]
        exact ENNReal.ofReal_le_ofReal (le_ciSup (bddAbove_abs_empCdf_sub x n μX) _)
    _ = ENNReal.ofReal √(n : ℝ) * (∫⁻ u in Ioo a b, ‖ppPlot x y n u - ppCurve μX μY u‖ₑ) +
          ENNReal.ofReal (b - a) * ENNReal.ofReal (√(n : ℝ) * DF) := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ioo, mul_add,
          ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
        ring

end Local

/-! ### Theorem 3 -/

/-- **Theorem 3** (necessity): if the P–P process `√n (R_n - R)` converges in distribution in
`L¹(0, 1)` to some random element `ζ`, then the P–P curve `R` is absolutely continuous on
`[0, 1]`. Here `X` and `Y` are i.i.d. with laws `μX` and `μY` on a common probability space, with
arbitrary dependence, and a Brownian bridge `B` is taken as given. -/
theorem absolutelyContinuousOnInterval_ppCurve {μX μY : Measure ℝ} [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ} (hX : IIDSample μX P X) (hY : IIDSample μY P Y)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : ℝ → Ω' → ℝ} (hB : IsBrownianBridge B P')
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {Z : Ω'' → L1Unit}
    (hconv : TendstoInDistribution
      (fun n ω => ppProcN μX μY (fun i => X i ω) (fun i => Y i ω) n) atTop Z (fun _ => P) P'') :
    AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1 := by
  set ν := μY.map (cdf μX) with hνdef
  have hH := isCDF_cdf ν
  have hW := hY.comp_measurable (measurable_cdf_coe μX)
  have hPQ' := lintegral_sqrt_cdf_map_lt_top μX μY
  -- the second-moment bound (Lemma 3)
  set C : ℝ≥0∞ := ENNReal.ofReal (4 * ksSqBound)
  have hC : C ≠ ∞ := ENNReal.ofReal_ne_top
  have hbound : ∀ᶠ n in atTop, ∫⁻ ω, ENNReal.ofReal (setNorm univ
      (ppProcN μX μY (fun i => X i ω) (fun i => Y i ω) n)) ^ 2 ∂P ≤ C :=
    Eventually.of_forall fun n => lintegral_sq_ppProcN_le μX μY hX hY n
  -- `E √n ‖F_n - F‖_∞ ≤ κ`
  set SF : ℕ → Ω → ℝ := fun n ω =>
    √(n : ℝ) * ⨆ t, |empCdf (fun i => X i ω) n t - cdf μX t| with hSF
  have hSF0 : ∀ n ω, 0 ≤ SF n ω := fun n ω =>
    mul_nonneg (Real.sqrt_nonneg _) (Real.iSup_nonneg fun _ => abs_nonneg _)
  have hSFm : ∀ n, Measurable (SF n) := fun n =>
    (measurable_sup_empCdf hX.measurable n μX).const_mul _
  set κ : ℝ≥0∞ := 1 + ENNReal.ofReal ksSqBound with hκdef
  have hκ : ∀ n, ∫⁻ ω, ENNReal.ofReal (SF n ω) ∂P ≤ κ := by
    intro n
    calc ∫⁻ ω, ENNReal.ofReal (SF n ω) ∂P
        ≤ ∫⁻ ω, (1 + ENNReal.ofReal (SF n ω ^ 2)) ∂P := lintegral_mono fun ω => by
          rw [ENNReal.ofReal_pow (hSF0 n ω)]; exact ofReal_le_one_add_sq (hSF0 n ω)
      _ = 1 + ∫⁻ ω, ENNReal.ofReal (SF n ω ^ 2) ∂P := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ κ := add_le_add le_rfl (lintegral_sq_sqrt_sup_le hX n)
  -- the comparison measures
  set ρ := (lsMeasure (cdf ν)).withDensity (bridgeAbsMean B P') with hρdef
  set νZ := meanNormMeasure Z P'' hconv.aemeasurable_limit with hνZdef
  have hνZfin : νZ univ < ∞ := by
    rw [hνZdef, meanNormMeasure_apply _ MeasurableSet.univ]
    exact (lintegral_setNorm_univ_le hconv hbound).trans_lt
      (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hC.lt_top⟩)
  set ν' : Measure ℝ := νZ + κ • volume.restrict (Ioo (0 : ℝ) 1) with hν'def
  have hκtop : κ ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩
  have hν'fin : ν' univ < ∞ := by
    rw [hν'def, Measure.add_apply, Measure.smul_apply, Measure.restrict_apply_univ,
      Real.volume_Ioo, smul_eq_mul]
    exact ENNReal.add_lt_top.mpr ⟨hνZfin, ENNReal.mul_lt_top hκtop.lt_top ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure ν' := ⟨hν'fin⟩
  -- (8) on open intervals
  have hE : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → ρ (Ioo a b) ≤ ν' (Ioo a b) := by
    intro a b ha hb
    rcases le_or_gt b a with hba | hab
    · rw [Ioo_eq_empty (not_lt.mpr hba), measure_empty]; exact bot_le
    rw [hρdef, withDensity_bridgeAbsMean_Ioo hB hH ha hb]
    refine (lintegral_bridge_le_liminf hPQ' hW hB ha hb).trans (le_trans liminf_le_limsup ?_)
    set xs : ℕ → ℝ≥0∞ := fun n => ∫⁻ ω, ENNReal.ofReal
      (setNorm (Ioo a b) (ppProcN μX μY (fun i => X i ω) (fun i => Y i ω) n)) ∂P with hxs
    set c : ℝ≥0∞ := ENNReal.ofReal (b - a) * κ with hc
    have hle : ∀ᶠ n : ℕ in atTop, ∫⁻ ω, ENNReal.ofReal √(n : ℝ) * (∫⁻ u in Ioo a b,
        ‖empQuantile (fun i => cdf μX (Y i ω)) n u - quantile ν u‖ₑ) ∂P ≤ xs n + c := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      calc ∫⁻ ω, ENNReal.ofReal √(n : ℝ) * (∫⁻ u in Ioo a b,
            ‖empQuantile (fun i => cdf μX (Y i ω)) n u - quantile ν u‖ₑ) ∂P
          ≤ ∫⁻ ω, (ENNReal.ofReal (setNorm (Ioo a b)
              (ppProcN μX μY (fun i => X i ω) (fun i => Y i ω) n)) +
              ENNReal.ofReal (b - a) * ENNReal.ofReal (SF n ω)) ∂P :=
            lintegral_mono fun ω =>
              lintegral_quantile_comp_le μX μY (fun i => X i ω) (fun i => Y i ω) hn ha hb
        _ = xs n + ENNReal.ofReal (b - a) * ∫⁻ ω, ENNReal.ofReal (SF n ω) ∂P := by
            rw [lintegral_add_right _ ((hSFm n).ennreal_ofReal.const_mul _),
              lintegral_const_mul _ (hSFm n).ennreal_ofReal]
        _ ≤ xs n + c := by rw [hc]; gcongr; exact hκ n
    calc limsup (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal √(n : ℝ) * (∫⁻ u in Ioo a b,
          ‖empQuantile (fun i => cdf μX (Y i ω)) n u - quantile ν u‖ₑ) ∂P) atTop
        ≤ limsup (fun n : ℕ => xs n + c) atTop := limsup_le_limsup hle
      _ = limsup xs atTop + c :=
          limsup_add_const atTop xs c (by isBoundedDefault) (by isBoundedDefault)
      _ ≤ νZ (Ioo a b) + κ * ENNReal.ofReal (b - a) := by
          rw [hc, mul_comm]
          gcongr
          rw [hνZdef, meanNormMeasure_apply _ measurableSet_Ioo]
          exact limsup_lintegral_setNorm_le hconv hbound hC (Ioo a b)
      _ = ν' (Ioo a b) := by
          rw [hν'def, Measure.add_apply, Measure.smul_apply,
            Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr (Ioo_subset_Ioo ha hb),
            Real.volume_Ioo, smul_eq_mul]
  -- `ρ ≤ ν'`, hence `dR̄ ≪ λ`
  have hρc : ρ (Ioo 0 1)ᶜ = 0 :=
    withDensity_absolutelyContinuous _ _ hH.lsMeasure_compl_Ioo
  have hρsplit : ∀ s : Set ℝ, ρ s ≤ ρ (s ∩ Ioo 0 1) := by
    intro s
    calc ρ s ≤ ρ (s ∩ Ioo 0 1 ∪ (Ioo 0 1)ᶜ) :=
          measure_mono fun y hy => by
            by_cases h : y ∈ Ioo (0 : ℝ) 1
            · exact Or.inl ⟨hy, h⟩
            · exact Or.inr h
      _ ≤ ρ (s ∩ Ioo 0 1) + ρ (Ioo 0 1)ᶜ := measure_union_le _ _
      _ = ρ (s ∩ Ioo 0 1) := by rw [hρc, add_zero]
  have : IsFiniteMeasure ρ := ⟨by
    refine ((hρsplit univ).trans ?_).trans_lt hν'fin
    rw [univ_inter]
    exact (hE 0 1 le_rfl le_rfl).trans (measure_mono (subset_univ _))⟩
  have hcomp : ∀ a b : ℝ, a < b → ρ (Ioo a b) ≤ ν' (Ioo a b) := by
    intro a b _
    have e : Ioo a b ∩ Ioo 0 1 = Ioo (max a 0) (min b 1) := by
      ext y
      simp only [mem_inter_iff, mem_Ioo, max_lt_iff, lt_min_iff]
      tauto
    refine (hρsplit _).trans ?_
    rw [e]
    exact (hE _ _ (le_max_right _ _) (min_le_right _ _)).trans
      (measure_mono (Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)))
  have hν'ac : ν' ≪ volume :=
    Measure.AbsolutelyContinuous.add_left_iff.mpr ⟨meanNormMeasure_absolutelyContinuous _,
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left κ⟩
  have hρac : ρ ≪ volume :=
    (Measure.absolutelyContinuous_of_le (Measure.le_of_forall_Ioo_le hcomp)).trans hν'ac
  have hQac : lsMeasure (cdf ν) ≪ volume := by
    refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    have h1 : ρ A = 0 := hρac h0
    rw [hρdef, withDensity_apply _ hA, lintegral_eq_zero_iff (measurable_bridgeAbsMean hB)] at h1
    have h2 : ∀ᵐ u ∂(lsMeasure (cdf ν)).restrict A, False := by
      filter_upwards [h1, ae_restrict_of_ae hH.ae_lsMeasure_mem_Ioo] with u hu hu'
      exact (bridgeAbsMean_pos hB hu').ne' hu
    rw [ae_iff] at h2
    simpa [Measure.restrict_apply_univ] using h2
  have hloc : LocallyAbsCont (quantile ν) := locallyAbsCont_of_absolutelyContinuous hH hQac
  -- `R̄ = R` on `(0, 1)`
  have hR := monotone_ppCurve μX μY
  have hqR : ∀ u ∈ Ioo (0 : ℝ) 1, quantile ν u = ppCurve μX μY u := by
    intro u hu
    refine le_antisymm ((quantile_map_eq_leftLim μX μY hu).trans_le (hR.leftLim_le le_rfl)) ?_
    set b := (u + 1) / 2 with hbdef
    have hub : u < b := by rw [hbdef]; linarith [hu.2]
    have hb1 : b < 1 := by rw [hbdef]; linarith [hu.2]
    have hcont : ContinuousWithinAt (quantile ν) (Ioo u b) u :=
      ((hloc u b hu.1 hub.le hb1).continuousOn u left_mem_uIcc).mono
        (Ioo_subset_Icc_self.trans (by rw [uIcc_of_le hub.le]))
    have : (𝓝[Ioo u b] u).NeBot := left_nhdsWithin_Ioo_neBot hub
    refine ge_of_tendsto hcont (eventually_of_mem self_mem_nhdsWithin fun w hw => ?_)
    rw [quantile_map_eq_leftLim μX μY ⟨hu.1.trans hw.1, hw.2.trans hb1⟩]
    exact hR.le_leftLim hw.1
  refine absolutelyContinuousOnInterval_of_local hR (continuousWithinAt_ppCurve_zero μX μY)
    (continuousWithinAt_ppCurve_one μX μY) fun a b ha hab hb => ?_
  refine (hloc a b ha hab hb).congr fun u hu => ?_
  rw [uIcc_of_le hab] at hu
  exact hqR u ⟨ha.trans_le hu.1, hu.2.trans_lt hb⟩

end QuantileProcess.PPProcess
