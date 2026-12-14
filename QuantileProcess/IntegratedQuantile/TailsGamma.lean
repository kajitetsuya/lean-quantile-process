/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.TailsDefs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.Monotone
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The operator `Γ` is a contraction into `C₀([0, 1])`

For `k : ℝ → EReal`, monotone on `(0, 1)`, the operator `Γ` (`gammaFun`),

`(Γf)(u) = -(1 - u) ∫_0^u f(k(w)) (1 - w)^{-2} dw` for `u < 1`, and
`(Γf)(u) = -f(sup_{w ∈ (0,1)} k(w))` for `u ≥ 1`,

is a contraction from `C(EReal, ℝ)` into `C₀([0, 1])`, the continuous functions on `[0, 1]`
vanishing at `0`.

* `integrableOn_gammaIntegrand`: for `u < 1`, `w ↦ f(k(w)) (1 - w)^{-2}` is integrable on
  `(0, u)`; it is measurable there because `k` is monotone on `(0, 1)`.
* `gammaFun_add`, `gammaFun_smul`: linearity in `f`.
* `gammaFun_zero`, `abs_gammaFun_le_mul`, `abs_gammaFun_le`: `(Γf)(0) = 0`,
  `|(Γf)(u)| ≤ ‖f‖ u` for `u ∈ [0, 1)`, and `|(Γf)(u)| ≤ ‖f‖` for `u ≥ 0`, using
  `(1 - u) ∫_0^u (1 - w)^{-2} dw = u`.
* `continuousOn_gammaFun`: `Γf` is continuous on `[0, 1]`. At `u = 1` this uses
  `k(w) → sup k` as `w → 1⁻`.
* `gammaC k`: `Γ` as a continuous linear map `C(EReal, ℝ) →L[ℝ] C([0, 1], ℝ)` of norm at most `1`
  (the zero map when `k` is not monotone on `(0, 1)`).
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory QuantileProcess.Core

/-! ### The kernel `(1 - w)^{-2}` -/

/-- `w ↦ 1 / (1 - w) ^ 2` is integrable on `(0, u)` for `u < 1`. -/
theorem integrableOn_one_div_one_sub_sq {u : ℝ} (hu : u < 1) :
    IntegrableOn (fun w : ℝ => 1 / (1 - w) ^ 2) (Ioo 0 u) := by
  have hc : ContinuousOn (fun w : ℝ => 1 / (1 - w) ^ 2) (Icc 0 u) := by
    refine continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2) ?_
    intro w hw
    exact pow_ne_zero 2 (sub_pos.2 (hw.2.trans_lt hu)).ne'
  exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self

/-- `∫_0^u (1 - w)^{-2} dw = u / (1 - u)` for `0 ≤ u < 1`. -/
theorem integral_one_div_one_sub_sq {u : ℝ} (hu0 : 0 ≤ u) (hu : u < 1) :
    ∫ w in Ioo 0 u, 1 / (1 - w) ^ 2 = u / (1 - u) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu0]
  have hd : ∀ w ∈ uIcc 0 u, HasDerivAt (fun w : ℝ => (1 - w)⁻¹) (1 / (1 - w) ^ 2) w := by
    intro w hw
    rw [uIcc_of_le hu0] at hw
    have hne : 1 - w ≠ 0 := (sub_pos.2 (hw.2.trans_lt hu)).ne'
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) w := by
      simpa using (hasDerivAt_id' w).const_sub 1
    refine (h1.inv hne).congr_deriv ?_
    ring
  have hi : IntervalIntegrable (fun w : ℝ => 1 / (1 - w) ^ 2) volume 0 u :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hu0).2 (integrableOn_one_div_one_sub_sq hu)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  have hne : 1 - u ≠ 0 := (sub_pos.2 hu).ne'
  field_simp
  ring

/-- `‖f(y) / (1 - w) ^ 2‖ ≤ ‖f‖ (1 - w)^{-2}`. -/
theorem norm_div_one_sub_sq_le (f : C(EReal, ℝ)) (y : EReal) (w : ℝ) :
    ‖f y / (1 - w) ^ 2‖ ≤ ‖f‖ * (1 / (1 - w) ^ 2) := by
  have hpos : 0 ≤ 1 / (1 - w) ^ 2 := by positivity
  rw [div_eq_mul_one_div, norm_mul, Real.norm_of_nonneg hpos]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) hpos

variable {k : ℝ → EReal}

/-! ### Integrability -/

/-- `w ↦ f(k(w))` is a.e.-strongly measurable on `(0, u)` for `u ≤ 1`, by monotonicity of `k`. -/
theorem aestronglyMeasurable_comp_of_monotoneOn (hk : MonotoneOn k (Ioo 0 1)) (f : C(EReal, ℝ))
    {u : ℝ} (hu : u ≤ 1) :
    AEStronglyMeasurable (fun w => f (k w)) (volume.restrict (Ioo 0 u)) := by
  have h1 : AEMeasurable k (volume.restrict (Ioo (0 : ℝ) 1)) :=
    aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hk
  have h2 : AEMeasurable k (volume.restrict (Ioo (0 : ℝ) u)) :=
    h1.mono_set (Ioo_subset_Ioo_right hu)
  exact (f.continuous.measurable.comp_aemeasurable h2).aestronglyMeasurable

/-- For `u < 1`, `w ↦ f(k(w)) (1 - w)^{-2}` is integrable on `(0, u)`. -/
theorem integrableOn_gammaIntegrand (hk : MonotoneOn k (Ioo 0 1)) (f : C(EReal, ℝ))
    {u : ℝ} (hu : u < 1) :
    IntegrableOn (fun w => f (k w) / (1 - w) ^ 2) (Ioo 0 u) := by
  have he : (fun w => f (k w) / (1 - w) ^ 2) = fun w => f (k w) * (1 / (1 - w) ^ 2) := by
    funext w
    rw [div_eq_mul_one_div]
  refine Integrable.mono' ((integrableOn_one_div_one_sub_sq hu).const_mul ‖f‖) ?_ ?_
  · rw [he]
    exact (aestronglyMeasurable_comp_of_monotoneOn hk f hu.le).mul
      (by fun_prop : Measurable fun w : ℝ => 1 / (1 - w) ^ 2).aestronglyMeasurable
  · exact Eventually.of_forall fun w => norm_div_one_sub_sq_le f (k w) w

/-! ### Linearity and bounds -/

/-- `Γ(f + g) = Γf + Γg`. -/
theorem gammaFun_add (hk : MonotoneOn k (Ioo 0 1)) (f g : C(EReal, ℝ)) (u : ℝ) :
    gammaFun k (f + g) u = gammaFun k f u + gammaFun k g u := by
  unfold gammaFun
  split_ifs with hu
  · simp only [ContinuousMap.add_apply, add_div]
    rw [integral_add (integrableOn_gammaIntegrand hk f hu) (integrableOn_gammaIntegrand hk g hu)]
    ring
  · simp only [ContinuousMap.add_apply]
    ring

/-- `Γ(c f) = c Γf`. -/
theorem gammaFun_smul (c : ℝ) (f : C(EReal, ℝ)) (u : ℝ) :
    gammaFun k (c • f) u = c * gammaFun k f u := by
  unfold gammaFun
  split_ifs with hu
  · simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_div_assoc]
    rw [integral_const_mul]
    ring
  · simp only [ContinuousMap.smul_apply, smul_eq_mul]
    ring

/-- `(Γf)(0) = 0`. -/
theorem gammaFun_zero (f : C(EReal, ℝ)) : gammaFun k f 0 = 0 := by
  simp [gammaFun]

/-- `|(Γf)(u)| ≤ ‖f‖ u` for `u ∈ [0, 1)`. -/
theorem abs_gammaFun_le_mul (f : C(EReal, ℝ)) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) : |gammaFun k f u| ≤ ‖f‖ * u := by
  set I := ∫ w in Ioo 0 u, f (k w) / (1 - w) ^ 2 with hI
  have hb : ‖I‖ ≤ ∫ w in Ioo 0 u, ‖f‖ * (1 / (1 - w) ^ 2) :=
    norm_integral_le_of_norm_le ((integrableOn_one_div_one_sub_sq hu1).const_mul ‖f‖)
      (Eventually.of_forall fun w => norm_div_one_sub_sq_le f (k w) w)
  rw [integral_const_mul, integral_one_div_one_sub_sq hu0 hu1, Real.norm_eq_abs] at hb
  have h1u : 0 < 1 - u := sub_pos.2 hu1
  have hval : gammaFun k f u = -((1 - u) * I) := by simp [gammaFun, hu1, hI]
  rw [hval, abs_neg, abs_mul, abs_of_pos h1u]
  have hcu : (1 - u) * (u / (1 - u)) = u := by field_simp
  calc (1 - u) * |I| ≤ (1 - u) * (‖f‖ * (u / (1 - u))) := mul_le_mul_of_nonneg_left hb h1u.le
    _ = ‖f‖ * ((1 - u) * (u / (1 - u))) := by ring
    _ = ‖f‖ * u := by rw [hcu]

/-- `|(Γf)(u)| ≤ ‖f‖` for `u ≥ 0`. -/
theorem abs_gammaFun_le (f : C(EReal, ℝ)) {u : ℝ} (hu0 : 0 ≤ u) :
    |gammaFun k f u| ≤ ‖f‖ := by
  by_cases hu1 : u < 1
  · have h := abs_gammaFun_le_mul (k := k) f hu0 hu1
    have : ‖f‖ * u ≤ ‖f‖ := mul_le_of_le_one_right (norm_nonneg f) hu1.le
    linarith
  · have h := f.norm_coe_le_norm (gammaTop k)
    rw [Real.norm_eq_abs] at h
    simpa [gammaFun, hu1] using h

/-! ### Continuity -/

/-- `Γf` is continuous on `[0, b]` for `0 ≤ b < 1`. -/
theorem continuousOn_gammaFun_Icc (hk : MonotoneOn k (Ioo 0 1)) (f : C(EReal, ℝ)) {b : ℝ}
    (hb0 : 0 ≤ b) (hb : b < 1) : ContinuousOn (gammaFun k f) (Icc 0 b) := by
  have hint : IntegrableOn (fun w => f (k w) / (1 - w) ^ 2) (uIcc 0 b) := by
    rw [uIcc_of_le hb0]
    exact (integrableOn_Icc_iff_integrableOn_Ioo (f := fun w => f (k w) / (1 - w) ^ 2)
      (a := 0) (b := b) (μ := volume)).2 (integrableOn_gammaIntegrand hk f hb)
  have hp := intervalIntegral.continuousOn_primitive_interval hint
  rw [uIcc_of_le hb0] at hp
  have hc : ContinuousOn
      (fun x => -((1 - x) * ∫ w in (0 : ℝ)..x, f (k w) / (1 - w) ^ 2)) (Icc 0 b) :=
    ((continuousOn_const.sub continuousOn_id).mul hp).neg
  refine hc.congr fun x hx => ?_
  have hx1 : x < 1 := hx.2.trans_lt hb
  simp only [gammaFun, hx1, ite_true]
  rw [intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo]

/-- `k(w) → sup_{(0,1)} k` as `w → 1⁻`. -/
theorem tendsto_nhdsLT_one_gammaTop (hk : MonotoneOn k (Ioo 0 1)) :
    Tendsto k (𝓝[<] 1) (𝓝 (gammaTop k)) := by
  have h := hk.tendsto_nhdsWithin_Ioo_left (x := 1) (y := 0) ⟨1 / 2, by norm_num, by norm_num⟩
    (OrderTop.bddAbove _)
  rwa [sSup_image] at h

/-- `Γf` is continuous at `1` within `[0, 1]`. -/
theorem continuousWithinAt_gammaFun_one (hk : MonotoneOn k (Ioo 0 1)) (f : C(EReal, ℝ)) :
    ContinuousWithinAt (gammaFun k f) (Icc 0 1) 1 := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set c := f (gammaTop k) with hc
  have hlim : Tendsto (fun w => f (k w)) (𝓝[<] 1) (𝓝 c) :=
    (f.continuous.tendsto _).comp (tendsto_nhdsLT_one_gammaTop hk)
  have hev := (Metric.tendsto_nhds.1 hlim) (ε / 2) (by positivity)
  obtain ⟨l, hl1, hl⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hev
  obtain ⟨δ, hδ, hδdef⟩ : ∃ δ : ℝ, 0 < δ ∧ δ = 1 - l := ⟨1 - l, sub_pos.2 hl1, rfl⟩
  have hfc : ∀ y : EReal, |f y| ≤ ‖f‖ := fun y => by
    have := f.norm_coe_le_norm y
    rwa [Real.norm_eq_abs] at this
  -- Pointwise: `|f(k(w)) - c| ≤ ε/2 + 2‖f‖ (1 - w)^2 / δ^2` for `w < 1`.
  have hpt : ∀ w, w < 1 → |f (k w) - c| ≤ ε / 2 + 2 * ‖f‖ * (1 - w) ^ 2 / δ ^ 2 := by
    intro w hw1
    have h0 : 0 ≤ 2 * ‖f‖ * (1 - w) ^ 2 / δ ^ 2 := by positivity
    by_cases hwl : l < w
    · have hd : dist (f (k w)) c < ε / 2 := hl ⟨hwl, hw1⟩
      rw [Real.dist_eq] at hd
      linarith
    · replace hwl := not_lt.1 hwl
      have h2 : |f (k w) - c| ≤ 2 * ‖f‖ := by
        have := abs_sub (f (k w)) c
        linarith [hfc (k w), hfc (gammaTop k)]
      have hδw : δ ≤ 1 - w := by rw [hδdef]; linarith
      have h1 : 1 ≤ (1 - w) ^ 2 / δ ^ 2 :=
        (one_le_div (by positivity)).2 (pow_le_pow_left₀ hδ.le hδw 2)
      have : 2 * ‖f‖ ≤ 2 * ‖f‖ * (1 - w) ^ 2 / δ ^ 2 := by
        rw [mul_div_assoc]
        exact le_mul_of_one_le_right (by positivity) h1
      linarith
  obtain ⟨A, hA, hAdef⟩ : ∃ A : ℝ, 0 ≤ A ∧ A = 2 * ‖f‖ / δ ^ 2 := ⟨_, by positivity, rfl⟩
  obtain ⟨K, hK, hKdef⟩ : ∃ K : ℝ, 0 ≤ K ∧ K = A + |c| := ⟨_, by positivity, rfl⟩
  refine ⟨ε / (2 * (K + 1)), by positivity, fun {u} hu hdist => ?_⟩
  have h1 : gammaFun k f 1 = -c := by simp [gammaFun, hc]
  rcases eq_or_lt_of_le hu.2 with rfl | hu1
  · simpa using hε
  have hu0 : 0 ≤ u := hu.1
  have h1u : 0 < 1 - u := sub_pos.2 hu1
  have hgi := integrableOn_gammaIntegrand hk f hu1
  have hsi := integrableOn_one_div_one_sub_sq hu1
  have hJ := integral_one_div_one_sub_sq hu0 hu1
  set I := ∫ w in Ioo 0 u, f (k w) / (1 - w) ^ 2 with hI
  have hval : gammaFun k f u = -((1 - u) * I) := by simp [gammaFun, hu1, hI]
  have hIh : ∫ w in Ioo 0 u, (f (k w) / (1 - w) ^ 2 - c * (1 / (1 - w) ^ 2)) =
      I - c * (u / (1 - u)) := by
    rw [integral_sub hgi (hsi.const_mul c), integral_const_mul, hJ]
  have hAi : IntegrableOn (fun _ : ℝ => A) (Ioo 0 u) := integrableOn_const measure_Ioo_lt_top.ne
  have hbound : |I - c * (u / (1 - u))| ≤ ε / 2 * (u / (1 - u)) + u * A := by
    rw [← hIh]
    have hB : IntegrableOn (fun w => ε / 2 * (1 / (1 - w) ^ 2) + A) (Ioo 0 u) :=
      (hsi.const_mul _).add hAi
    have hn : ‖∫ w in Ioo 0 u, (f (k w) / (1 - w) ^ 2 - c * (1 / (1 - w) ^ 2))‖ ≤
        ∫ w in Ioo 0 u, (ε / 2 * (1 / (1 - w) ^ 2) + A) := norm_integral_le_of_norm_le hB ?_
    · rw [integral_add (hsi.const_mul _) hAi, integral_const_mul, hJ,
        setIntegral_const, Real.volume_real_Ioo_of_le hu0, smul_eq_mul, sub_zero,
        Real.norm_eq_abs] at hn
      exact hn
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
      have hw1 : w < 1 := hw.2.trans hu1
      have hp : 0 < 1 - w := sub_pos.2 hw1
      have e : f (k w) / (1 - w) ^ 2 - c * (1 / (1 - w) ^ 2) =
          (f (k w) - c) * (1 / (1 - w) ^ 2) := by ring
      rw [e, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 1 / (1 - w) ^ 2)]
      calc |f (k w) - c| * (1 / (1 - w) ^ 2)
          ≤ (ε / 2 + 2 * ‖f‖ * (1 - w) ^ 2 / δ ^ 2) * (1 / (1 - w) ^ 2) :=
            mul_le_mul_of_nonneg_right (hpt w hw1) (by positivity)
        _ = ε / 2 * (1 / (1 - w) ^ 2) + A := by
            rw [hAdef]
            field_simp
  have hcu : (1 - u) * (u / (1 - u)) = u := by field_simp
  set D := I - c * (u / (1 - u)) with hD
  have hexp : -((1 - u) * I) - -c = -((1 - u) * D) + c * (1 - u) := by
    rw [hD]
    linear_combination (-c) * hcu
  have hη : 1 - u < ε / (2 * (K + 1)) := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos h1u] at hdist
    exact hdist
  have hKη : (1 - u) * K < ε / 2 := by
    calc (1 - u) * K ≤ ε / (2 * (K + 1)) * K := mul_le_mul_of_nonneg_right hη.le hK
      _ < ε / 2 := by
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  have hD1 : (1 - u) * |D| ≤ (1 - u) * (ε / 2 * (u / (1 - u)) + u * A) :=
    mul_le_mul_of_nonneg_left hbound h1u.le
  have hD2 : (1 - u) * (ε / 2 * (u / (1 - u)) + u * A) = ε / 2 * u + (1 - u) * (u * A) := by
    rw [show (1 - u) * (ε / 2 * (u / (1 - u)) + u * A) =
      ε / 2 * ((1 - u) * (u / (1 - u))) + (1 - u) * (u * A) by ring, hcu]
  have hD3 : (1 - u) * (u * A) ≤ (1 - u) * A :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hA hu.2) h1u.le
  have hD4 : ε / 2 * u ≤ ε / 2 := mul_le_of_le_one_right (by positivity) hu.2
  have hD5 : (1 - u) * K = (1 - u) * A + |c| * (1 - u) := by rw [hKdef]; ring
  rw [hval, h1, Real.dist_eq, hexp]
  calc |-((1 - u) * D) + c * (1 - u)| ≤ |-((1 - u) * D)| + |c * (1 - u)| := abs_add_le _ _
    _ = (1 - u) * |D| + |c| * (1 - u) := by rw [abs_neg, abs_mul, abs_mul, abs_of_pos h1u]
    _ < ε := by linarith

/-- `Γf` is continuous on `[0, 1]`. -/
theorem continuousOn_gammaFun (hk : MonotoneOn k (Ioo 0 1)) (f : C(EReal, ℝ)) :
    ContinuousOn (gammaFun k f) (Icc 0 1) := by
  intro x hx
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · exact continuousWithinAt_gammaFun_one hk f
  · have hxb : x < (x + 1) / 2 := by linarith
    have h := continuousOn_gammaFun_Icc hk f (b := (x + 1) / 2) (by linarith [hx.1])
      (by linarith) x ⟨hx.1, hxb.le⟩
    refine h.mono_of_mem_nhdsWithin ?_
    have hsub : Icc 0 1 ∩ Iio ((x + 1) / 2) ⊆ Icc 0 ((x + 1) / 2) :=
      fun y hy => ⟨hy.1.1, hy.2.le⟩
    exact mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds hxb)) hsub

/-! ### `Γ` as a continuous linear map -/

/-- `Γf` as a continuous function on the unit interval, for `k` monotone on `(0, 1)`. -/
private noncomputable def gammaCMAux (hk : MonotoneOn k (Ioo 0 1)) (f : C(EReal, ℝ)) :
    C(unitInterval, ℝ) :=
  ⟨fun u => gammaFun k f u,
    (continuousOn_gammaFun hk f).comp_continuous continuous_subtype_val fun u => u.2⟩

/-- `Γ` as a continuous linear map, for `k` monotone on `(0, 1)`. -/
private noncomputable def gammaCAux (hk : MonotoneOn k (Ioo 0 1)) :
    C(EReal, ℝ) →L[ℝ] C(unitInterval, ℝ) :=
  LinearMap.mkContinuous
    { toFun := gammaCMAux hk
      map_add' := fun f g => by
        ext u
        exact gammaFun_add hk f g u
      map_smul' := fun c f => by
        ext u
        exact gammaFun_smul c f u }
    1 fun f => by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg f)).2 fun u => ?_
      rw [Real.norm_eq_abs]
      exact abs_gammaFun_le (k := k) f u.2.1

open Classical in
/-- The operator `Γ : C(EReal, ℝ) → C([0, 1], ℝ)` for `k` monotone on `(0, 1)`, a contraction
(`norm_gammaC_apply_le`); defined as `0` when `k` is not monotone on `(0, 1)`. -/
noncomputable def gammaC (k : ℝ → EReal) : C(EReal, ℝ) →L[ℝ] C(unitInterval, ℝ) :=
  if hk : MonotoneOn k (Ioo 0 1) then gammaCAux hk else 0

/-- For `k` monotone on `(0, 1)`, `gammaC k f` is `gammaFun k f` restricted to `[0, 1]`. -/
theorem gammaC_apply (hk : MonotoneOn k (Ioo 0 1)) (f : C(EReal, ℝ)) (u : unitInterval) :
    gammaC k f u = gammaFun k f u := by
  simp only [gammaC, hk, dite_true]
  rfl

/-- `Γ` is a contraction: `‖Γf‖_∞ ≤ ‖f‖_∞`. -/
theorem norm_gammaC_apply_le (k : ℝ → EReal) (f : C(EReal, ℝ)) : ‖gammaC k f‖ ≤ ‖f‖ := by
  by_cases hk : MonotoneOn k (Ioo 0 1)
  · refine (ContinuousMap.norm_le _ (norm_nonneg f)).2 fun u => ?_
    rw [Real.norm_eq_abs, gammaC_apply hk]
    exact abs_gammaFun_le (k := k) f u.2.1
  · simp only [gammaC, hk, dite_false, zero_apply, norm_zero]
    exact norm_nonneg f

/-- `(Γf)(0) = 0`, so `Γ` maps into `C₀([0, 1])`. -/
theorem gammaC_apply_zero (k : ℝ → EReal) (f : C(EReal, ℝ)) : gammaC k f 0 = 0 := by
  by_cases hk : MonotoneOn k (Ioo 0 1)
  · rw [gammaC_apply hk]
    exact gammaFun_zero f
  · simp only [gammaC, hk, dite_false]
    rfl

/-- `(Γf)(1) = -f(sup_{(0,1)} k)` for `k` monotone on `(0, 1)`. -/
theorem gammaC_apply_one (hk : MonotoneOn k (Ioo 0 1)) (f : C(EReal, ℝ)) :
    gammaC k f 1 = -f (gammaTop k) := by
  rw [gammaC_apply hk]
  show gammaFun k f 1 = _
  simp [gammaFun]

end QuantileProcess.IntegratedQuantile
