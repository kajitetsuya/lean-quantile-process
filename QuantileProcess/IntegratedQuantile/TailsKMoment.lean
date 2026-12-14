/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.TailsConditions
import Mathlib.Probability.Moments.Variance

/-!
# The second moment of `K(X)`

For a random variable `X₀` with cdf `F = cdf (P.map X₀)`, `F̄ = 1 - F`, `K = intSurvivalFn F`
(`K(x) = ∫_0^x F̄`, oriented) and `Q` the quantile function of `F`:

* `memLp_intSurvivalFn_iff`: `E[K(X)²] < ∞` iff `E[X₋²] < ∞` and (R3), `E[K(X₊)²] < ∞`;
* `condW_of_memLp_intSurvivalFn`: `E[K(X)²] < ∞` implies (W);
* `monotoneOn_intSurvivalQuantile_cdf`: `K ∘ Q` is monotone on `(0, 1)`;
* `ae_intSurvivalFn_le_gammaTop`: `K(X) ≤ sup_{w ∈ (0,1)} K(Q(w))` almost surely;
* `exists_ae_eq_const_of_variance_intSurvivalFn_eq_zero`: if `Var K(X) = 0`, then `X` is a.s.
  constant.

The real-variable facts about `K` used here (`IsCDF.monotone_intSurvivalFn`,
`IsCDF.abs_intSurvivalFn_le_abs`, `IsCDF.fbar_mul_le_neg_intSurvivalFn`,
`IsCDF.intSurvivalFn_lt_of_lt`) hold for any cdf `F`.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

/-! ### Real-variable properties of `K` -/

section CDF

variable {F : ℝ → ℝ}

theorem intSurvivalFn_zero (F : ℝ → ℝ) : intSurvivalFn F 0 = 0 := intervalIntegral.integral_same

/-- `K(y) = K(x) + ∫_x^y F̄`. -/
theorem _root_.QuantileProcess.Core.IsCDF.intSurvivalFn_eq_add (hF : IsCDF F) (x y : ℝ) :
    intSurvivalFn F y = intSurvivalFn F x + ∫ t in x..y, (1 - F t) :=
  (intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable_fbar 0 x)
    (hF.intervalIntegrable_fbar x y)).symm

/-- `K` is nondecreasing, since `F̄ ≥ 0`. -/
theorem _root_.QuantileProcess.Core.IsCDF.monotone_intSurvivalFn (hF : IsCDF F) : Monotone (intSurvivalFn F) := by
  intro x y hxy
  rw [hF.intSurvivalFn_eq_add x y]
  have : 0 ≤ ∫ t in x..y, (1 - F t) :=
    intervalIntegral.integral_nonneg hxy fun t _ => hF.fbar_nonneg t
  linarith

/-- `|K(x)| ≤ |x|`, since `0 ≤ F̄ ≤ 1`. -/
theorem _root_.QuantileProcess.Core.IsCDF.abs_intSurvivalFn_le_abs (hF : IsCDF F) (x : ℝ) : |intSurvivalFn F x| ≤ |x| := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x) (C := 1)
    (f := fun t => 1 - F t) fun t _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hF.fbar_nonneg t)]
      exact hF.fbar_le_one t
  simpa [intSurvivalFn] using this

/-- `|K(x)| ≤ x₋ = -x` for `x ≤ 0`. -/
theorem _root_.QuantileProcess.Core.IsCDF.abs_intSurvivalFn_le_of_nonpos (hF : IsCDF F) {x : ℝ} (hx : x ≤ 0) : |intSurvivalFn F x| ≤ -x := by
  simpa [abs_of_nonpos hx] using hF.abs_intSurvivalFn_le_abs x

/-- `F̄(m) (m - x) ≤ -K(x)` for `x ≤ m ≤ 0`, since `F̄ ≥ F̄(m)` on `(-∞, m]`. -/
theorem _root_.QuantileProcess.Core.IsCDF.fbar_mul_le_neg_intSurvivalFn (hF : IsCDF F) {x m : ℝ} (hxm : x ≤ m) (hm : m ≤ 0) :
    (1 - F m) * (m - x) ≤ -intSurvivalFn F x := by
  have h1 := intervalIntegral.integral_mono_on hxm intervalIntegrable_const
    (hF.intervalIntegrable_fbar x m) (fun t ht => hF.antitone_fbar ht.2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  have h2 := hF.intSurvivalFn_eq_add x m
  have h3 : intSurvivalFn F m ≤ 0 := intSurvivalFn_zero F ▸ hF.monotone_intSurvivalFn hm
  rw [mul_comm]
  linarith

/-- `K(a) < K(x)` for `a < x` when `F(a) < 1`, by the right-continuity of `F` at `a`. -/
theorem _root_.QuantileProcess.Core.IsCDF.intSurvivalFn_lt_of_lt (hF : IsCDF F) {a x : ℝ} (ha : F a < 1) (hax : a < x) :
    intSurvivalFn F a < intSurvivalFn F x := by
  have hev : ∀ᶠ t in 𝓝[≥] a, F t < 1 := (hF.rightCts a).eventually (gt_mem_nhds ha)
  obtain ⟨b, hb, hbs⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hev
  have hac : a < min b x := lt_min hb hax
  have hpos : 0 < ∫ t in a..min b x, (1 - F t) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hF.intervalIntegrable_fbar a _)
      (fun t ht => sub_pos.mpr (hbs ⟨ht.1.le, ht.2.trans_le (min_le_left _ _)⟩)) hac
  have hnn : 0 ≤ ∫ t in min b x..x, (1 - F t) :=
    intervalIntegral.integral_nonneg (min_le_right _ _) fun t _ => hF.fbar_nonneg t
  rw [hF.intSurvivalFn_eq_add a x, ← intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable_fbar a (min b x)) (hF.intervalIntegrable_fbar (min b x) x)]
  linarith

/-- `K ∘ Q` is monotone on `(0, 1)`. -/
theorem _root_.QuantileProcess.Core.IsCDF.monotoneOn_intSurvivalQuantile (hF : IsCDF F) :
    MonotoneOn (intSurvivalQuantile F) (Ioo 0 1) :=
  fun _ hv _ hw hvw =>
    EReal.coe_le_coe_iff.mpr (hF.monotone_intSurvivalFn (hF.monotoneOn_quantile hv hw hvw))

end CDF

/-! ### `K(X)` for `F = cdf (P.map X₀)` -/

section Sample

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → ℝ}

theorem measurable_intSurvivalFn_comp (hm : Measurable X₀) :
    Measurable fun ω => intSurvivalFn (cdf (P.map X₀)) (X₀ ω) :=
  (isCDF_cdf (P.map X₀)).continuous_intSurvivalFn.measurable.comp hm

/-- Equivalent forms of the moment condition:
`E[K(X)²] < ∞` iff `E[X₋²] < ∞` and (R3), `E[K(X₊)²] < ∞`. -/
theorem memLp_intSurvivalFn_iff (hm : Measurable X₀) :
    MemLp (fun ω => intSurvivalFn (cdf (P.map X₀)) (X₀ ω)) 2 P ↔
      LeftSecondMoment (P.map X₀) ∧ CondC3 (P.map X₀) := by
  have hF : IsCDF (cdf (P.map X₀)) := isCDF_cdf _
  have hKm := measurable_intSurvivalFn_comp (P := P) hm
  have hKpm : Measurable fun ω => intSurvivalFn (cdf (P.map X₀)) (max (X₀ ω) 0) :=
    hF.continuous_intSurvivalFn.measurable.comp (hm.max measurable_const)
  have hnm : Measurable fun ω => max (-X₀ ω) 0 := hm.neg.max measurable_const
  rw [leftSecondMoment_map_iff hm, condC3_map_iff hm]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · -- `X₋ ≤ F̄(m)⁻¹ |K(X)| + |m|` for some `m ≤ 0` with `F̄(m) > 0`
      obtain ⟨m, hm1, hm0⟩ := ((hF.tendsto_atBot.eventually (gt_mem_nhds zero_lt_one)).and
        (eventually_le_atBot 0)).exists
      have hc : 0 < 1 - cdf (P.map X₀) m := sub_pos.mpr hm1
      refine ((h.norm.const_mul (1 - cdf (P.map X₀) m)⁻¹).add (memLp_const |m|)).mono'
        hnm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
      simp only [Pi.add_apply]
      have hnn : 0 ≤ (1 - cdf (P.map X₀) m)⁻¹ * ‖intSurvivalFn (cdf (P.map X₀)) (X₀ ω)‖ := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      refine max_le ?_ (by positivity)
      rcases le_or_gt (X₀ ω) m with hxm | hxm
      · have h1 := hF.fbar_mul_le_neg_intSurvivalFn hxm hm0
        have h2 : m - X₀ ω ≤ (1 - cdf (P.map X₀) m)⁻¹ * ‖intSurvivalFn (cdf (P.map X₀)) (X₀ ω)‖ := by
          rw [le_inv_mul_iff₀ hc, Real.norm_eq_abs]
          exact h1.trans (neg_le_abs _)
        linarith [neg_le_abs m]
      · linarith [neg_le_abs m]
    · refine h.mono hKpm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
      rcases le_total 0 (X₀ ω) with h0 | h0
      · rw [max_eq_left h0]
      · rw [max_eq_right h0, intSurvivalFn_zero, norm_zero]
        exact norm_nonneg _
  · rintro ⟨h1, h3⟩
    refine (h1.norm.add h3.norm).mono' hKm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    simp only [Pi.add_apply]
    have hn1 := norm_nonneg (max (-X₀ ω) 0)
    have hn3 := norm_nonneg (intSurvivalFn (cdf (P.map X₀)) (max (X₀ ω) 0))
    rcases le_total 0 (X₀ ω) with h0 | h0
    · rw [max_eq_left h0] at hn3 ⊢
      linarith
    · have h := hF.abs_intSurvivalFn_le_of_nonpos h0
      have h' : -X₀ ω ≤ ‖max (-X₀ ω) 0‖ := (le_max_left _ _).trans (Real.le_norm_self _)
      rw [Real.norm_eq_abs]
      linarith

/-- `E[K(X)²] < ∞` implies (W): `E[X₋] < ∞` since `E[X₋²] < ∞`, and `∫_0^∞ F̄² < ∞` by (R3) and
`k_square`. -/
theorem condW_of_memLp_intSurvivalFn (hm : Measurable X₀)
    (h : MemLp (fun ω => intSurvivalFn (cdf (P.map X₀)) (X₀ ω)) 2 P) : CondW (P.map X₀) := by
  obtain ⟨h1, h3⟩ := (memLp_intSurvivalFn_iff hm).mp h
  exact (condW_map_iff hm).mpr ⟨((leftSecondMoment_map_iff hm).mp h1).integrable one_le_two,
    ((isCDF_cdf (P.map X₀)).tendsto_of_integrableOn_intSurvivalFn_sq
      ((condC3_map_iff_integrableOn hm).mp h3)).2.2.2⟩

omit [IsProbabilityMeasure P] in
/-- `K ∘ Q` is monotone on `(0, 1)`, for the cdf of a probability law `μ`. -/
theorem monotoneOn_intSurvivalQuantile_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MonotoneOn (intSurvivalQuantile (cdf μ)) (Ioo 0 1) :=
  (isCDF_cdf μ).monotoneOn_intSurvivalQuantile

/-- `K(X) ≤ sup_{w ∈ (0,1)} K(Q(w))` almost surely: the event `K(X) > sup K ∘ Q` is contained in
`{X > Q(w)}`, of probability `1 - F(Q(w)) ≤ 1 - w`, for every `w ∈ (0, 1)`. -/
theorem ae_intSurvivalFn_le_gammaTop (hm : Measurable X₀) :
    ∀ᵐ ω ∂P, ((intSurvivalFn (cdf (P.map X₀)) (X₀ ω) : ℝ) : EReal) ≤
      gammaTop (intSurvivalQuantile (cdf (P.map X₀))) := by
  have hF : IsCDF (cdf (P.map X₀)) := isCDF_cdf _
  rw [ae_iff]
  set E := {ω | ¬((intSurvivalFn (cdf (P.map X₀)) (X₀ ω) : ℝ) : EReal) ≤ gammaTop (intSurvivalQuantile (cdf (P.map X₀)))}
    with hEdef
  have hbound : ∀ w ∈ Ioo (0 : ℝ) 1, P E ≤ ENNReal.ofReal (1 - w) := by
    intro w hw
    have hsub : E ⊆ {ω | quantileFn (cdf (P.map X₀)) w < X₀ ω} := by
      intro ω hω
      simp only [hEdef, mem_ofPred_eq, not_le] at hω
      have h1 : intSurvivalQuantile (cdf (P.map X₀)) w ≤ gammaTop (intSurvivalQuantile (cdf (P.map X₀))) :=
        le_iSup₂ (f := fun v (_ : v ∈ Ioo (0 : ℝ) 1) => intSurvivalQuantile (cdf (P.map X₀)) v) w hw
      have h2 : intSurvivalFn (cdf (P.map X₀)) (quantileFn (cdf (P.map X₀)) w) < intSurvivalFn (cdf (P.map X₀)) (X₀ ω) :=
        EReal.coe_lt_coe_iff.mp (h1.trans_lt hω)
      by_contra hc
      exact absurd (hF.monotone_intSurvivalFn (not_lt.mp hc)) (not_le.mpr h2)
    calc P E ≤ P {ω | quantileFn (cdf (P.map X₀)) w < X₀ ω} := measure_mono hsub
      _ = ENNReal.ofReal (1 - cdf (P.map X₀) (quantileFn (cdf (P.map X₀)) w)) :=
          measure_lt_eq_ofReal_fbar hm _
      _ ≤ ENNReal.ofReal (1 - w) :=
          ENNReal.ofReal_le_ofReal (by linarith [hF.le_apply_quantile hw])
  have ht : Tendsto (fun w : ℝ => ENNReal.ofReal (1 - w)) (𝓝[<] 1) (𝓝 0) := by
    have h1 : Tendsto (fun w : ℝ => 1 - w) (𝓝[<] 1) (𝓝 0) := by
      have h0 : Tendsto (fun w : ℝ => 1 - w) (𝓝 1) (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    simpa using ENNReal.tendsto_ofReal h1
  have hle : P E ≤ 0 := ge_of_tendsto ht (by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)] with w hw using hbound w hw)
  exact le_antisymm hle bot_le

/-- If `F` takes no value in `(0, 1)`, then `X₀` is a.s. equal to `Q(1/2)`. -/
theorem ae_eq_quantile_half_of_forall (hm : Measurable X₀)
    (h : ∀ a, 0 < cdf (P.map X₀) a → 1 ≤ cdf (P.map X₀) a) :
    X₀ =ᵐ[P] fun _ => quantileFn (cdf (P.map X₀)) (1 / 2) := by
  have hF : IsCDF (cdf (P.map X₀)) := isCDF_cdf _
  set q := quantileFn (cdf (P.map X₀)) (1 / 2) with hqdef
  have hhalf : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hq : cdf (P.map X₀) q = 1 :=
    le_antisymm (hF.le_one q) (h q (lt_of_lt_of_le (by norm_num) (hF.le_apply_quantile hhalf)))
  have hle : ∀ x < q, P {ω | X₀ ω ≤ x} = 0 := fun x hx => by
    have h1 := hF.apply_lt_of_lt_quantile hhalf hx
    have h0 : cdf (P.map X₀) x = 0 := by
      by_contra hne
      have := h x (lt_of_le_of_ne (hF.nonneg x) (Ne.symm hne))
      linarith
    rwa [cdf_map_eq_measureReal hm, measureReal_eq_zero_iff] at h0
  have hgt : P {ω | q < X₀ ω} = 0 := by
    rw [measure_lt_eq_ofReal_fbar hm, hq, sub_self, ENNReal.ofReal_zero]
  have hlt : P {ω | X₀ ω < q} = 0 := by
    have e : {ω | X₀ ω < q} = ⋃ n : ℕ, {ω | X₀ ω ≤ q - 1 / (n + 1)} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · intro hω
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hω)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have : (0 : ℝ) < 1 / (n + 1) := by positivity
        linarith
    rw [e]
    refine measure_iUnion_null fun n => hle _ ?_
    have : (0 : ℝ) < 1 / (n + 1) := by positivity
    linarith
  refine ae_iff.mpr (measure_mono_null (fun ω hω => ?_) (measure_union_null hlt hgt))
  exact lt_or_gt_of_ne hω

/-- If `Var K(X) = 0`, then `X` is a.s. constant. Otherwise some `a`
has `0 < F(a) < 1`; then `K(X) ≤ K(a)` on `{X ≤ a}` and `K(X) > K(a)` on `{X > a}`, both events
of positive probability. -/
theorem exists_ae_eq_const_of_variance_intSurvivalFn_eq_zero (hm : Measurable X₀)
    (h : MemLp (fun ω => intSurvivalFn (cdf (P.map X₀)) (X₀ ω)) 2 P)
    (hv : Var[fun ω => intSurvivalFn (cdf (P.map X₀)) (X₀ ω); P] = 0) :
    ∃ c : ℝ, X₀ =ᵐ[P] fun _ => c := by
  have hF : IsCDF (cdf (P.map X₀)) := isCDF_cdf _
  obtain ⟨c, hK⟩ : ∃ c, ∀ᵐ ω ∂P, intSurvivalFn (cdf (P.map X₀)) (X₀ ω) = c :=
    ⟨_, ae_eq_integral_of_variance_eq_zero h hv⟩
  by_contra hX
  obtain ⟨a, ha0, ha1⟩ : ∃ a, 0 < cdf (P.map X₀) a ∧ cdf (P.map X₀) a < 1 := by
    by_contra h01
    push Not at h01
    exact hX ⟨_, ae_eq_quantile_half_of_forall hm h01⟩
  rcases le_or_gt c (intSurvivalFn (cdf (P.map X₀)) a) with hc | hc
  · have h0 : P {ω | a < X₀ ω} = 0 := by
      have hsub : {ω | a < X₀ ω} ⊆ {ω | ¬intSurvivalFn (cdf (P.map X₀)) (X₀ ω) = c} :=
        fun ω (hω : a < X₀ ω) (he : intSurvivalFn (cdf (P.map X₀)) (X₀ ω) = c) => by
          have := hF.intSurvivalFn_lt_of_lt ha1 hω
          linarith
      exact measure_mono_null hsub (ae_iff.mp hK)
    rw [measure_lt_eq_ofReal_fbar hm, ENNReal.ofReal_eq_zero] at h0
    linarith
  · have h0 : P {ω | X₀ ω ≤ a} = 0 := by
      have hsub : {ω | X₀ ω ≤ a} ⊆ {ω | ¬intSurvivalFn (cdf (P.map X₀)) (X₀ ω) = c} :=
        fun ω (hω : X₀ ω ≤ a) (he : intSurvivalFn (cdf (P.map X₀)) (X₀ ω) = c) => by
          have := hF.monotone_intSurvivalFn hω
          linarith
      exact measure_mono_null hsub (ae_iff.mp hK)
    have h' : cdf (P.map X₀) a = 0 := by rw [cdf_map_eq_measureReal hm, measureReal_def, h0, ENNReal.toReal_zero]
    linarith

end Sample

end QuantileProcess.IntegratedQuantile
