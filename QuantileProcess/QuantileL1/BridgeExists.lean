/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.QuantileL1.BridgeBasic
import QuantileProcess.External.BrownianExists
import QuantileProcess.External.Discharge.BrownianExists

/-!
# Existence of a Brownian bridge

`exists_isBrownianBridge`: from the existence of Brownian motion with continuous paths
(`BrownianExists`, Karatzas–Shreve 1991, Cor. 2.2.11, proved as `External.brownianExists`), there
is a Brownian bridge in the sense of `IsBrownianBridge`: `B_t = W_t - W_0 - t (W_1 - W_0)` for a
measurable version `W` of the Brownian motion with every path continuous.

* `exists_measurable_continuous_version`: a process with every path continuous and each
  coordinate almost-everywhere measurable has a version with every coordinate measurable and
  every path continuous (set it to `0` off a measurable full-measure set on which the process
  agrees with measurable versions at the times `k / (n + 1)`, and take limits along these times).
-/

namespace QuantileProcess.QuantileL1

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- The times `k / (n + 1)`. -/
noncomputable def gridTime (p : ℕ × ℕ) : ℝ≥0 := Real.toNNReal (p.1 / ((p.2 : ℝ) + 1))

theorem tendsto_gridTime (t : ℝ≥0) :
    Tendsto (fun n : ℕ => gridTime (⌊(t : ℝ) * ((n : ℝ) + 1)⌋₊, n)) atTop (𝓝 t) := by
  have h : Tendsto (fun n : ℕ => (⌊(t : ℝ) * ((n : ℝ) + 1)⌋₊ : ℝ) / ((n : ℝ) + 1)) atTop
      (𝓝 (t : ℝ)) := by
    have hlow : Tendsto (fun n : ℕ => (t : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (t : ℝ)) := by
      have := (tendsto_const_nhds (x := (t : ℝ))).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n => ?_)
      (fun n => ?_)
    · have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have := Nat.lt_floor_add_one ((t : ℝ) * ((n : ℝ) + 1))
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn]
      linarith
    · have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_le_iff₀ hn]
      exact Nat.floor_le (by positivity)
  have := (continuous_real_toNNReal.tendsto _).comp h
  simpa [gridTime, Function.comp_def] using this

/-- A measurable version with every path continuous. -/
theorem exists_measurable_continuous_version {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : ∀ t, AEMeasurable (W t) P) (hc : ∀ ω, Continuous fun t => W t ω) :
    ∃ W' : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (W' t)) ∧ (∀ ω, Continuous fun t => W' t ω) ∧
      ∀ t, W' t =ᵐ[P] W t := by
  set S : Set Ω := {ω | ∀ p : ℕ × ℕ, W (gridTime p) ω = (hW (gridTime p)).mk _ ω} with hSdef
  have hS : ∀ᵐ ω ∂P, ω ∈ S := ae_all_iff.mpr fun p => (hW (gridTime p)).ae_eq_mk
  set G : Set Ω := (toMeasurable P Sᶜ)ᶜ with hGdef
  have hGm : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have hGS : G ⊆ S := by
    intro ω hω
    by_contra h
    exact hω (subset_toMeasurable P Sᶜ h)
  have hG : ∀ᵐ ω ∂P, ω ∈ G := by
    rw [ae_iff]
    simp only [not_not, hGdef, mem_compl_iff]
    rw [show {a | a ∈ toMeasurable P Sᶜ} = toMeasurable P Sᶜ from rfl, measure_toMeasurable]
    exact ae_iff.mp hS
  refine ⟨fun t => G.indicator (W t), fun t => ?_, fun ω => ?_, fun t => ?_⟩
  · set k : ℕ → ℕ := fun n => ⌊(t : ℝ) * ((n : ℝ) + 1)⌋₊
    refine measurable_of_tendsto_metrizable
      (f := fun n => G.indicator ((hW (gridTime (k n, n))).mk _))
      (fun n => ((hW _).measurable_mk).indicator hGm) (tendsto_pi_nhds.mpr fun ω => ?_)
    by_cases hω : ω ∈ G
    · simp only [indicator_of_mem hω]
      have e : ∀ n, (hW (gridTime (k n, n))).mk _ ω = W (gridTime (k n, n)) ω :=
        fun n => (hGS hω (k n, n)).symm
      simp_rw [e]
      exact ((hc ω).tendsto t).comp (tendsto_gridTime t)
    · simp only [indicator_of_notMem hω]
      exact tendsto_const_nhds
  · by_cases hω : ω ∈ G
    · simpa [indicator_of_mem hω] using hc ω
    · simpa [indicator_of_notMem hω] using continuous_const
  · filter_upwards [hG] with ω hω
    rw [indicator_of_mem hω]

/-- `E[(X - sZ)(Y - tZ)] = E[XY] - t E[XZ] - s E[ZY] + st E[Z²]` for square-integrable `X, Y, Z`. -/
theorem integral_sub_smul_mul_sub_smul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y Z : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P) (s t : ℝ) :
    ∫ ω, (X ω - s * Z ω) * (Y ω - t * Z ω) ∂P =
      ∫ ω, X ω * Y ω ∂P - t * ∫ ω, X ω * Z ω ∂P - s * ∫ ω, Z ω * Y ω ∂P +
        s * t * ∫ ω, Z ω * Z ω ∂P := by
  have i1 : Integrable (fun ω => X ω * Y ω) P := hX.integrable_mul hY
  have i2 : Integrable (fun ω => t * (X ω * Z ω)) P := (hX.integrable_mul hZ).const_mul t
  have i3 : Integrable (fun ω => s * (Z ω * Y ω)) P := (hZ.integrable_mul hY).const_mul s
  have i4 : Integrable (fun ω => s * t * (Z ω * Z ω)) P :=
    (hZ.integrable_mul hZ).const_mul (s * t)
  have i12 : Integrable (fun ω => X ω * Y ω - t * (X ω * Z ω)) P := i1.sub i2
  have i123 : Integrable (fun ω => X ω * Y ω - t * (X ω * Z ω) - s * (Z ω * Y ω)) P :=
    i12.sub i3
  have e : (fun ω => (X ω - s * Z ω) * (Y ω - t * Z ω)) = fun ω =>
      X ω * Y ω - t * (X ω * Z ω) - s * (Z ω * Y ω) + s * t * (Z ω * Z ω) := by
    funext ω; ring
  rw [e, integral_add i123 i4, integral_sub i12 i3, integral_sub i1 i2,
    integral_const_mul, integral_const_mul, integral_const_mul]

/-- **Existence of a Brownian bridge**, from the existence of Brownian motion. -/
theorem exists_isBrownianBridge :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (B : ℝ → Ω → ℝ), IsBrownianBridge B P := by
  obtain ⟨Ω, mΩ, P, hP, W, hW, hWc⟩ := External.brownianExists
  obtain ⟨V, hVm, hVc, hVW⟩ := exists_measurable_continuous_version
    (fun t => hW.toIsPreBrownianReal.aemeasurable t) hWc
  have hV : IsPreBrownianReal V P := hW.toIsPreBrownianReal.congr fun t => (hVW t).symm
  have hVG := hV.isGaussianProcess
  have hV0 : ∀ᵐ ω ∂P, V 0 ω = 0 := hV.eval_zero_ae_eq_zero
  have hL2 : ∀ t, MemLp (V t) 2 P := fun t => (hVG.hasGaussianLaw_eval t).memLp_two
  have hmean : ∀ t, ∫ ω, V t ω ∂P = 0 := fun t => hV.integral_eval t
  have hcov : ∀ a b : ℝ≥0, ∫ ω, V a ω * V b ω ∂P = min (a : ℝ) b := by
    intro a b
    have h := hV.covariance_eval a b
    rw [covariance_eq_sub (hL2 a) (hL2 b), hmean a, hmean b, mul_zero, sub_zero] at h
    simpa [Pi.mul_apply, NNReal.coe_min] using h
  set B : ℝ → Ω → ℝ := fun t ω =>
    V (Real.toNNReal t) ω - V 0 ω - t * (V 1 ω - V 0 ω) with hBdef
  refine ⟨Ω, mΩ, P, hP, B, ?_⟩
  -- `B t = V t - t V 1` almost surely
  have hBae : ∀ t, B t =ᵐ[P] fun ω => V (Real.toNNReal t) ω - t * V 1 ω := fun t => by
    filter_upwards [hV0] with ω hω
    simp only [hBdef, hω, sub_zero]
  refine ⟨fun t => ?_, ?_, fun t ht => ?_, fun s hs t ht => ?_, fun ω => ?_, fun ω => ?_,
    fun ω => ?_⟩
  · exact ((hVm _).sub (hVm 0)).sub (measurable_const.mul ((hVm 1).sub (hVm 0)))
  · classical
    refine hVG.of_isGaussianProcess fun s => ⟨{Real.toNNReal s.1, 0, 1},
      { toFun := fun x => x ⟨Real.toNNReal s.1, by simp⟩ - x ⟨0, by simp⟩ -
          s.1 • (x ⟨1, by simp⟩ - x ⟨0, by simp⟩)
        map_add' := fun x y => by simp only [Pi.add_apply, smul_eq_mul]; ring
        map_smul' := fun c x => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring },
      fun ω => ?_⟩
    simp [hBdef, Finset.restrict_def, smul_eq_mul]
  · rw [integral_congr_ae (hBae t), integral_sub ((hL2 _).integrable one_le_two)
      (((hL2 1).integrable one_le_two).const_mul t), integral_const_mul, hmean, hmean]
    ring
  · have h : (fun ω => B s ω * B t ω) =ᵐ[P] fun ω =>
        (V (Real.toNNReal s) ω - s * V 1 ω) * (V (Real.toNNReal t) ω - t * V 1 ω) := by
      filter_upwards [hBae s, hBae t] with ω h1 h2
      rw [h1, h2]
    rw [integral_congr_ae h, integral_sub_smul_mul_sub_smul (hL2 _) (hL2 _) (hL2 1), hcov, hcov,
      hcov, hcov]
    simp only [Real.coe_toNNReal _ hs.1, Real.coe_toNNReal _ ht.1, NNReal.coe_one,
      min_eq_left hs.2, min_eq_right ht.2, min_self]
    ring
  · exact (((hVc ω).comp continuous_real_toNNReal).sub continuous_const |>.sub
      (continuous_id.mul continuous_const)).continuousOn
  · simp only [hBdef, Real.toNNReal_zero]
    ring
  · simp only [hBdef, Real.toNNReal_one]
    ring

end QuantileProcess.QuantileL1
