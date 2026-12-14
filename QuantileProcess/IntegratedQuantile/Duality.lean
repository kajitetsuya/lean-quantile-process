/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.Core.Spaces.Primitive

/-!
# The integrated distribution/quantile duality

`IntegratedDuality` states, and `integratedDuality` proves, the conjugacy between the primitive
`JG` of a cdf and the integrated quantile `J_u G⁻¹`, with the description of the maximizers.

Let `G ∈ 𝔻¹`, write `Q = G⁻¹` for the left quantile, and let `V` be uniform on `(0, 1)`.
The quantile transform gives `P(Q(V) ≤ t) = G(t)`, so by Tonelli
`(JG)(x) = ∫_{-∞}^x G = E (x - Q(V))₊`. For `u ∈ [0, 1]` and real `x` this yields the gap
identity

`(J_u G⁻¹)(u) - (u x - (JG)(x)) = ∫_0^u (Q(v) - x)₊ dv + ∫_u^1 (x - Q(v))₊ dv ≥ 0`.

Hence `(J_u G⁻¹)(u)` is an upper bound of `x ↦ u x - (JG)(x)`.

* For `u ∈ (0, 1)` the gap vanishes at `x = Q(u)`, since `Q` is nondecreasing. More precisely,
  the gap vanishes exactly when the integrand is zero almost everywhere, that is, when
  `Q ≤ x` a.e. on `(0, u)` and `Q ≥ x` a.e. on `(u, 1)`; through the Galois connection
  `Q(v) ≤ t ↔ v ≤ G(t)` this is `G(x-) ≤ u ≤ G(x)`.
* For `u = 0` and `u = 1` the gap tends to `0` as `x → -∞`, respectively `x → +∞`, by dominated
  convergence with the integrable envelope `|Q|`; the supremum need not be attained.

The argument uses neither the Fenchel–Moreau theorem nor any other result from the literature.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory QuantileProcess.Core

/-- **Integrated distribution/quantile duality**.

Ogryczak and Ruszczyński (2002), *SIAM J. Optim.* 13, Theorem 3.1 (p. 65) and Corollary 3.3
(p. 66), which state it in this form; see also Gushchin and Borzykh (2017), *Mod. Stoch. Theory
Appl.* 4, item 5 (p. 293) and Theorem 1(vi) (p. 289).

For `G ∈ 𝔻¹` and `u ∈ [0, 1]`, `(J_u G⁻¹)(u)` is the least upper bound of
`x ↦ u x - (JG)(x)` over `x ∈ ℝ`. For `u ∈ (0, 1)`, the maximizers are exactly the `x` with
`G(x-) ≤ u ≤ G(x)`; the left-limit condition `G(x-) ≤ u` is written `∀ y < x, G y ≤ u`.

The statement is proved below as `integratedDuality`, by a direct argument through the quantile
transform; it is not a hypothesis of any theorem. -/
def IntegratedDuality : Prop :=
  ∀ G : ℝ → ℝ, IsIntegrableCDF G → ∀ u ∈ Icc (0 : ℝ) 1,
    IsLUB (range fun x => u * x - intCdf G x) (intQuantileFn G u) ∧
      (u ∈ Ioo 0 1 → ∀ x, u * x - intCdf G x = intQuantileFn G u ↔
        (∀ y < x, G y ≤ u) ∧ u ≤ G x)

namespace Duality

variable {G : ℝ → ℝ}

/-- `(JG)(x) = ∫_0^1 (x - Q(v))₊ dv`. -/
theorem intCdf_eq (hG : IsIntegrableCDF G) (x : ℝ) :
    intCdf G x = ∫ v, max (x - quantileFn G v) 0 ∂unifP := by
  obtain ⟨-, heq⟩ := integral_Iic_cdf hG.integrable_quantileMk (measurable_quantileMk G) x
  have hcdf : (fun t => unifP.real {u | quantileMk G u ≤ t}) = G :=
    funext hG.1.unifP_real_quantileMk_le
  rw [hcdf] at heq
  rw [intCdf, heq]
  refine integral_congr_ae (hG.1.quantileFn_ae_eq_quantileMk.mono fun v hv => ?_)
  simp only [hv]

/-- `(J_u G⁻¹)(u) = ∫_{(0, u)} Q` for `u ∈ [0, 1]`. -/
theorem intQuantileFn_eq {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    intQuantileFn G u = ∫ v in Iio u, quantileFn G v ∂unifP := by
  rw [Measure.restrict_restrict measurableSet_Iio, intQuantileFn,
    intervalIntegral.integral_of_le hu.1, integral_Ioc_eq_integral_Ioo]
  congr 2
  ext v
  exact ⟨fun h => ⟨h.2, h.1, h.2.trans_le hu.2⟩, fun h => ⟨h.2.1, h.1⟩⟩

theorem real_Iio {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : unifP.real (Iio u) = u := by
  rw [measureReal_restrict_apply measurableSet_Iio]
  have : Iio u ∩ Ioo 0 1 = Ioo 0 u := by
    ext v
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans_le hu.2⟩⟩
  rw [this, Real.volume_real_Ioo, sub_zero, max_eq_left hu.1]

/-- The integrand of the duality gap: `(Q(v) - x)₊` for `v < u` and `(x - Q(v))₊` for
`v ≥ u`. -/
noncomputable def gapFn (G : ℝ → ℝ) (u x v : ℝ) : ℝ :=
  if v < u then max (quantileFn G v - x) 0 else max (x - quantileFn G v) 0

theorem gapFn_nonneg (u x : ℝ) : 0 ≤ gapFn G u x := fun v => by
  unfold gapFn
  split_ifs <;> exact le_max_right _ _

theorem gapFn_of_lt {u x v : ℝ} (h : v < u) : gapFn G u x v = max (quantileFn G v - x) 0 :=
  by simp only [gapFn, h, ↓reduceIte]

theorem gapFn_of_le {u x v : ℝ} (h : u ≤ v) : gapFn G u x v = max (x - quantileFn G v) 0 :=
  by simp only [gapFn, not_lt.mpr h, ↓reduceIte]

theorem gapFn_eq (u x v : ℝ) :
    gapFn G u x v =
      (Iio u).indicator (fun v => quantileFn G v - x) v + max (x - quantileFn G v) 0 := by
  simp only [gapFn, indicator_apply, mem_Iio]
  split_ifs <;> simp only [max_def] <;> split_ifs <;> linarith

theorem integrable_indicator_sub (hG : IsIntegrableCDF G) (u x : ℝ) :
    Integrable (fun v => (Iio u).indicator (fun v => quantileFn G v - x) v) unifP :=
  ((show Integrable (quantileFn G) unifP from hG.2).sub (integrable_const x)).indicator
    measurableSet_Iio

theorem integrable_pos_sub (hG : IsIntegrableCDF G) (x : ℝ) :
    Integrable (fun v => max (x - quantileFn G v) 0) unifP :=
  ((integrable_const x).sub (show Integrable (quantileFn G) unifP from hG.2)).pos_part

theorem integrable_gapFn (hG : IsIntegrableCDF G) (u x : ℝ) : Integrable (gapFn G u x) unifP := by
  have : gapFn G u x = fun v =>
      (Iio u).indicator (fun v => quantileFn G v - x) v + max (x - quantileFn G v) 0 :=
    funext (gapFn_eq u x)
  rw [this]
  exact (integrable_indicator_sub hG u x).add (integrable_pos_sub hG x)

/-- The gap identity: `(J_u G⁻¹)(u) - (u x - (JG)(x)) = ∫ gapFn`. -/
theorem gap_eq (hG : IsIntegrableCDF G) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    intQuantileFn G u - (u * x - intCdf G x) = ∫ v, gapFn G u x v ∂unifP := by
  have hQ : Integrable (quantileFn G) unifP := hG.2
  simp only [gapFn_eq]
  rw [integral_add (integrable_indicator_sub hG u x) (integrable_pos_sub hG x), ← intCdf_eq hG,
    integral_indicator measurableSet_Iio, integral_sub hQ.integrableOn (integrable_const x),
    setIntegral_const, ← intQuantileFn_eq hu, real_Iio hu, smul_eq_mul]
  ring

/-- An almost-everywhere property on `(0, 1)` holds somewhere in every nondegenerate
subinterval. -/
theorem exists_mem_Ioo_of_ae {a b : ℝ} (hab : a < b) (h0 : 0 ≤ a) (h1 : b ≤ 1) {p : ℝ → Prop}
    (hp : ∀ᵐ v ∂unifP, p v) : ∃ v ∈ Ioo a b, p v := by
  by_contra hne
  push Not at hne
  have hS : unifP (Ioo a b) = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr (hp.mono fun v hv hvS => hne v hvS hv)
  rw [Measure.restrict_eq_self _ (Ioo_subset_Ioo h0 h1), Real.volume_Ioo,
    ENNReal.ofReal_eq_zero] at hS
  linarith

/-- For `u ∈ (0, 1)`, the gap integrand vanishes almost everywhere exactly when
`G(x-) ≤ u ≤ G(x)`. -/
theorem gapFn_ae_zero_iff (hG : IsCDF G) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    gapFn G u x =ᵐ[unifP] 0 ↔ (∀ y < x, G y ≤ u) ∧ u ≤ G x := by
  constructor
  · intro h
    constructor
    · intro y hy
      by_contra hlt
      push Not at hlt
      obtain ⟨v, hv, hv0⟩ := exists_mem_Ioo_of_ae hlt hu.1.le (hG.le_one y) h
      have hv01 : v ∈ Ioo (0 : ℝ) 1 := ⟨hu.1.trans hv.1, hv.2.trans_le (hG.le_one y)⟩
      have hq : quantileFn G v ≤ y := (hG.quantile_le_iff hv01).mpr hv.2.le
      rw [Pi.zero_apply, gapFn_of_le hv.1.le] at hv0
      have : x - quantileFn G v ≤ 0 := hv0 ▸ le_max_left _ _
      linarith
    · by_contra hlt
      push Not at hlt
      obtain ⟨v, hv, hv0⟩ := exists_mem_Ioo_of_ae hlt (hG.nonneg x) hu.2.le h
      have hv01 : v ∈ Ioo (0 : ℝ) 1 := ⟨(hG.nonneg x).trans_lt hv.1, hv.2.trans hu.2⟩
      have hq : x < quantileFn G v :=
        not_le.mp fun hle => absurd ((hG.quantile_le_iff hv01).mp hle) (not_le.mpr hv.1)
      rw [Pi.zero_apply, gapFn_of_lt hv.2] at hv0
      have : quantileFn G v - x ≤ 0 := hv0 ▸ le_max_left _ _
      linarith
  · rintro ⟨hleft, hright⟩
    have hne : ∀ᵐ v ∂unifP, v ∉ ({u} : Set ℝ) :=
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (measure_singleton u))
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hne] with v hv hvu
    rw [Pi.zero_apply, gapFn]
    split_ifs with hvu'
    · have := (hG.quantile_le_iff hv).mpr (hvu'.le.trans hright)
      exact max_eq_right (by linarith)
    · have hlt : u < v := lt_of_le_of_ne (not_lt.mp hvu') (Ne.symm hvu)
      refine max_eq_right ?_
      by_contra hc
      push Not at hc
      obtain ⟨y, hy1, hy2⟩ := exists_between (show quantileFn G v < x by linarith)
      have := (hG.quantile_le_iff hv).mp hy1.le
      linarith [hleft y hy2]

/-- For `u = 0` the gap tends to `0` as `x → -∞`. -/
theorem tendsto_gap_zero (hG : IsIntegrableCDF G) :
    Tendsto (fun x => ∫ v, gapFn G 0 x v ∂unifP) atBot (𝓝 0) := by
  have hQ : Integrable (quantileFn G) unifP := hG.2
  suffices h : Tendsto (fun x => ∫ v, gapFn G 0 x v ∂unifP) atBot
      (𝓝 (∫ _, (0 : ℝ) ∂unifP)) by
    simpa using h
  refine tendsto_integral_filter_of_dominated_convergence (fun v => |quantileFn G v|)
    (Eventually.of_forall fun x => (integrable_gapFn hG 0 x).aestronglyMeasurable) ?_ hQ.abs ?_
  · filter_upwards [eventually_le_atBot 0] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    rw [gapFn_of_le hv.1.le, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [neg_abs_le (quantileFn G v)]) (abs_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot (quantileFn G v)] with x hx
    rw [gapFn_of_le hv.1.le, max_eq_right (by linarith)]

/-- For `u = 1` the gap tends to `0` as `x → +∞`. -/
theorem tendsto_gap_one (hG : IsIntegrableCDF G) :
    Tendsto (fun x => ∫ v, gapFn G 1 x v ∂unifP) atTop (𝓝 0) := by
  have hQ : Integrable (quantileFn G) unifP := hG.2
  suffices h : Tendsto (fun x => ∫ v, gapFn G 1 x v ∂unifP) atTop
      (𝓝 (∫ _, (0 : ℝ) ∂unifP)) by
    simpa using h
  refine tendsto_integral_filter_of_dominated_convergence (fun v => |quantileFn G v|)
    (Eventually.of_forall fun x => (integrable_gapFn hG 1 x).aestronglyMeasurable) ?_ hQ.abs ?_
  · filter_upwards [eventually_ge_atTop 0] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    rw [gapFn_of_lt hv.2, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [le_abs_self (quantileFn G v)]) (abs_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (quantileFn G v)] with x hx
    rw [gapFn_of_lt hv.2, max_eq_right (by linarith)]

/-- For every `u ∈ [0, 1]` the gap tends to `0` along some nontrivial filter. -/
theorem exists_tendsto_gap (hG : IsIntegrableCDF G) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ l : Filter ℝ, l.NeBot ∧ Tendsto (fun x => ∫ v, gapFn G u x v ∂unifP) l (𝓝 0) := by
  rcases eq_or_lt_of_le hu.1 with h0 | h0
  · subst h0
    exact ⟨atBot, inferInstance, tendsto_gap_zero hG⟩
  rcases eq_or_lt_of_le hu.2 with h1 | h1
  · subst h1
    exact ⟨atTop, inferInstance, tendsto_gap_one hG⟩
  have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨h0, h1⟩
  refine ⟨pure (quantileFn G u), inferInstance, ?_⟩
  have hz : ∫ v, gapFn G u (quantileFn G u) v ∂unifP = 0 := by
    refine integral_eq_zero_of_ae ((gapFn_ae_zero_iff hG.1 hu' _).mpr ⟨fun y hy => ?_, ?_⟩)
    · exact (hG.1.apply_lt_of_lt_quantile hu' hy).le
    · exact hG.1.le_apply_quantile hu'
  have := tendsto_pure_nhds (fun x => ∫ v, gapFn G u x v ∂unifP) (quantileFn G u)
  rwa [hz] at this

end Duality

open Duality in
/-- **Integrated distribution/quantile duality**: for `G ∈ 𝔻¹` and
`u ∈ [0, 1]`, `(J_u G⁻¹)(u) = sup_x {u x - (JG)(x)}`, and for `u ∈ (0, 1)` the maximizers are
exactly the `x` with `G(x-) ≤ u ≤ G(x)`. -/
theorem integratedDuality : IntegratedDuality := by
  intro G hG u hu
  have hval : ∀ x, u * x - intCdf G x = intQuantileFn G u - ∫ v, gapFn G u x v ∂unifP :=
    fun x => by linarith [gap_eq hG hu x]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨x, rfl⟩
    rw [show (fun x => u * x - intCdf G x) x = _ from hval x]
    linarith [integral_nonneg (μ := unifP) (gapFn_nonneg (G := G) u x)]
  · intro b hb
    have hb' : ∀ x, intQuantileFn G u - ∫ v, gapFn G u x v ∂unifP ≤ b :=
      fun x => hval x ▸ hb ⟨x, rfl⟩
    obtain ⟨l, hl, hlim⟩ := exists_tendsto_gap hG hu
    have hlim' := hlim.const_sub (intQuantileFn G u)
    rw [sub_zero] at hlim'
    exact le_of_tendsto hlim' (Eventually.of_forall hb')
  · intro hu' x
    rw [hval x, sub_eq_self, integral_eq_zero_iff_of_nonneg (gapFn_nonneg u x)
      (integrable_gapFn hG u x)]
    exact gapFn_ae_zero_iff hG.1 hu' x

end QuantileProcess.IntegratedQuantile
