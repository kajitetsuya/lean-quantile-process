/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.EfficiencyAL
import QuantileProcess.IntegratedQuantile.EfficiencyLevel

/-!
# Efficiency from asymptotic linearity

Efficiency here is "regular, with the Gaussian limit of the bound":
an estimator is efficient if it is regular and its limit is the centered Gaussian law with
marginals `b* ↦ N(0, ‖θ̇* b*‖²)`. This is `IsEfficient`.

* `asympLin_regular_efficient`: an asymptotically linear estimator whose influence function is
  the tilt derivative is regular and efficient (Le Cam's third lemma enters through its proof
  `leCamThird`).
* `level_isEfficient_div_reg`: the rescaled real case.

The convolution representation ("every regular limit law is the law of `V + Ξ`")
is `convolution_banach`, and its one-dimensional case on a tilt submodel
is `convolutionTilt1`.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core QuantileProcess.External

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]

/-- **Asymptotically linear estimators: regularity and efficiency.**
Under (i) asymptotic linearity with influence function `ψ` (`E‖ψ‖² < ∞`, mean `0`), (ii) the
convergence `n^{-1/2} ∑ ψ(X_i) ⇝ V`, and (iii) the pathwise derivative `P[hψ]` along every
bounded tilt: `θ` is differentiable along bounded tilts with `θ̇ h = P[hψ]`, `V` has the marginals
`N(0, P(b*ψ)²) = N(0, ‖θ̇* b*‖²)`, `T_n` is regular with limit `V`, hence efficient, and
`E ℓ(√n (T_n - θ(P_{n,h}))) → E ℓ(V)` for bounded continuous `ℓ`. -/
theorem asympLin_regular_efficient (P : Measure ℝ)
    [IsProbabilityMeasure P] (θ : Measure ℝ → B) (ψ : ℝ → B) (hψm : Measurable ψ)
    (hψ2 : MemLp ψ 2 P) (hψ0 : ∫ x, ψ x ∂P = 0) (T : ∀ n, (Fin n → ℝ) → B)
    (hTm : ∀ n, Measurable (T n))
    (hi : ∀ ε > 0, Tendsto (fun n : ℕ => sampleLaw P n {x | ε ≤
      ‖√(n : ℝ) • (T n x - θ P) - (√(n : ℝ))⁻¹ • ∑ i, ψ (x i)‖}) atTop (𝓝 0))
    (V : Measure B) [IsProbabilityMeasure V]
    (hii : TendstoInDistribution (fun (n : ℕ) (x : Fin n → ℝ) => (√(n : ℝ))⁻¹ • ∑ i, ψ (x i))
      atTop id (fun n => sampleLaw P n) V)
    (hiii : ∀ h, BddScore P h → Tendsto (fun t : ℝ => t⁻¹ • (θ (tilt P h t) - θ P))
      (𝓝[≠] 0) (𝓝 (∫ x, h x • ψ x ∂P))) :
    DiffAlongTilts P θ (fun h => ∫ x, h x • ψ x ∂P) ∧
    (∀ b : StrongDual ℝ B, V.map b = gaussianReal 0 (∫ x, b (ψ x) ^ 2 ∂P).toNNReal) ∧
    (∀ b : StrongDual ℝ B,
      adjNormSq P (fun h => ∫ x, h x • ψ x ∂P) b = ∫ x, b (ψ x) ^ 2 ∂P) ∧
    IsRegular P θ T V ∧ IsEfficient P θ T ∧
    (∀ ℓ : B → ℝ, Continuous ℓ → (∃ C, ∀ y, |ℓ y| ≤ C) → ∀ h, BddScore P h →
      Tendsto (fun n : ℕ => ∫ x, ℓ (√(n : ℝ) • (T n x - θ (pathLaw P h n)))
        ∂(sampleLaw (pathLaw P h n) n)) atTop (𝓝 (∫ y, ℓ y ∂V))) := by
  have hdiff := asympLin_diffAlongTilts θ hψ2 hiii
  have hmarg : ∀ b : StrongDual ℝ B, V.map b = gaussianReal 0 (∫ x, b (ψ x) ^ 2 ∂P).toNNReal :=
    asympLin_map_dual hψm hψ2 hψ0 V hii
  have hadj := asympLin_adjNormSq hψm hψ2 hψ0
  have hG : ∀ b : StrongDual ℝ B, V.map b =
      gaussianReal 0 (adjNormSq P (fun h => ∫ x, h x • ψ x ∂P) b).toNNReal := fun b => by
    rw [hadj b, hmarg b]
  have hreg : IsRegular P θ T V :=
    ⟨hTm, fun h hh => asympLin_regular θ hψm hψ2 hψ0 T hTm hi V hii hmarg hh (hdiff.tendsto_pathLaw hh)⟩
  refine ⟨hdiff, hmarg, hadj, hreg, ⟨_, hdiff, V, inferInstance, hreg, hG⟩,
    fun ℓ hℓc hℓb h hh => ?_⟩
  obtain ⟨C, hC⟩ := hℓb
  let f : BoundedContinuousFunction B ℝ := BoundedContinuousFunction.mkOfBound ⟨ℓ, hℓc⟩ (2 * C)
    (fun x y => by
      rw [Real.dist_eq]
      have := abs_sub (ℓ x) (ℓ y)
      simp only [ContinuousMap.coe_mk]
      linarith [hC x, hC y])
  have hr := hreg.2 h hh
  have := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hr.forall_aemeasurable
    aemeasurable_id).mp hr f
  simpa [f] using this

omit [CompleteSpace B] [SecondCountableTopology B] in
/-- Regularity depends on the limit law only. -/
theorem isRegular_congr_law {P : Measure ℝ} [IsProbabilityMeasure P] {θ : Measure ℝ → B}
    {T : ∀ n, (Fin n → ℝ) → B} {L L' : Measure B} [IsProbabilityMeasure L]
    [IsProbabilityMeasure L'] (hL : L = L') (h : IsRegular P θ T L) : IsRegular P θ T L' := by
  subst hL
  exact h

/-- `asympLin_regular_efficient` with `B = ℝ`, applied to
`θ / c` and `T / c` with influence function `ψ / c`. -/
theorem level_isEfficient_div_reg (P : Measure ℝ)
    [IsProbabilityMeasure P] (θ : Measure ℝ → ℝ) (T : ∀ n, (Fin n → ℝ) → ℝ)
    (hTm : ∀ n, Measurable (T n)) (ψ : ℝ → ℝ) (hψm : Measurable ψ) (hψ2 : MemLp ψ 2 P)
    (hψ0 : ∫ x, ψ x ∂P = 0)
    (hi : ∀ ε > 0, Tendsto (fun n : ℕ => sampleLaw P n {x | ε ≤
      |√(n : ℝ) * (T n x - θ P) - (√(n : ℝ))⁻¹ * ∑ i, ψ (x i)|}) atTop (𝓝 0))
    (hiii : ∀ h, BddScore P h → Tendsto (fun t : ℝ => t⁻¹ • (θ (tilt P h t) - θ P))
      (𝓝[≠] 0) (𝓝 (∫ x, h x * ψ x ∂P)))
    {c : ℝ} (hc : c ≠ 0) :
    IsRegular P (fun R => θ R / c) (fun n x => T n x / c)
      (gaussianReal 0 (∫ x, (c⁻¹ * ψ x) ^ 2 ∂P).toNNReal) ∧
    IsEfficient P (fun R => θ R / c) (fun n x => T n x / c) := by
  have hψcm : Measurable fun x => c⁻¹ * ψ x := measurable_const.mul hψm
  have hψc2 : MemLp (fun x => c⁻¹ * ψ x) 2 P := hψ2.const_mul c⁻¹
  have hψc0 : ∫ x, c⁻¹ * ψ x ∂P = 0 := by rw [integral_const_mul, hψ0, mul_zero]
  have hall := asympLin_regular_efficient (B := ℝ) P (fun R => θ R / c) (fun x => c⁻¹ * ψ x) hψcm
    hψc2 hψc0 (fun n x => T n x / c) (fun n => (hTm n).div_const c) ?_ _
    (level_clt_sample P _ hψcm hψc2 hψc0) ?_
  · obtain ⟨-, hmarg, -, hreg, heff, -⟩ := hall
    have hV := hmarg (ContinuousLinearMap.id ℝ ℝ)
    simp only [ContinuousLinearMap.coe_id', Measure.map_id, ContinuousLinearMap.id_apply] at hV
    exact ⟨isRegular_congr_law hV hreg, heff⟩
  · intro ε hε
    refine (hi (ε * |c|) (mul_pos hε (abs_pos.mpr hc))).congr fun n => ?_
    congr 1
    ext x
    simp only [mem_ofPred_eq, smul_eq_mul, Real.norm_eq_abs]
    have e : √(n : ℝ) * (T n x / c - θ P / c) - (√(n : ℝ))⁻¹ * ∑ i, c⁻¹ * ψ (x i) =
        (√(n : ℝ) * (T n x - θ P) - (√(n : ℝ))⁻¹ * ∑ i, ψ (x i)) / c := by
      rw [← Finset.mul_sum]
      field_simp
    rw [e, abs_div, le_div_iff₀ (abs_pos.mpr hc)]
  · intro h hh
    have hl : ∫ x, h x • (c⁻¹ * ψ x) ∂P = (∫ x, h x * ψ x ∂P) / c := by
      simp only [smul_eq_mul]
      rw [div_eq_inv_mul, ← integral_const_mul]
      congr 1
      funext x
      ring
    rw [hl]
    refine ((hiii h hh).div_const c).congr fun t => ?_
    simp only [smul_eq_mul]
    ring

end QuantileProcess.IntegratedQuantile
