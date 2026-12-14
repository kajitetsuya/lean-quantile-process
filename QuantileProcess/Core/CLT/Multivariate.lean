/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.Core.CLT.Moments
import EmpiricalProcess.Weak.FiniteDimCLT

/-!
# The multivariate central limit theorem for normalized sums

For i.i.d. `X₀, X₁, …` and real functions `f_j` with `f_j(X₀) ∈ L²`, the vector of normalized
sums `𝔾ₙ f_j = n^{-1/2} (∑_{i<n} f_j(Xᵢ) − n E f_j(X₀))`.

From the separate empirical-process package `EmpiricalProcess` (`Weak/FiniteDimCLT.lean`),
exported into this namespace:

* `empiricalVec`, `empiricalCovMatrix`, `posSemidef_empiricalCovMatrix`,
  `measurable_empiricalVec`;
* `tendstoInDistribution_empiricalVec`: convergence in distribution to the centred Gaussian law
  with covariance matrix `Cov(f_j(X₀), f_l(X₀))` (van der Vaart and Wellner 2023, Cramér–Wold
  device, Example 1.3.5, pp. 18–19, with the scalar central limit theorem).

Proved here:

* `lintegral_ofReal_empiricalVec_sq_le`: `E (𝔾ₙ f_j)² ≤ S_{jj}`;
* `tendsto_lintegral_abs_mul_empiricalVec`: `E|𝔾ₙ f₀ 𝔾ₙ f₁| → E_{N(0, S)}|v₀ v₁|`.
-/

namespace QuantileProcess.Core

export EmpiricalProcess (empiricalVec empiricalCovMatrix dotProduct_empiricalCovMatrix_mulVec
  posSemidef_empiricalCovMatrix measurable_empiricalVec inner_empiricalVec
  tendstoInDistribution_empiricalVec)

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Moments of the normalized sums -/

section MultivariateCLT

open Matrix
open scoped RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝒳 : Type*} [MeasurableSpace 𝒳] {X : ℕ → Ω → 𝒳} {k : ℕ} {f : Fin k → 𝒳 → ℝ}

/-- `E (𝔾ₙ f_j)² ≤ S_{jj}`. -/
theorem lintegral_ofReal_empiricalVec_sq_le (hX : ∀ i, Measurable (X i))
    (hf : ∀ j, Measurable (f j)) (h2 : ∀ j, MemLp (f j ∘ X 0) 2 P) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (n : ℕ) (j : Fin k) :
    ∫⁻ ω, ENNReal.ofReal (empiricalVec P X f n ω j ^ 2) ∂P ≤
      ENNReal.ofReal (empiricalCovMatrix P X f j j) := by
  have h := lintegral_ofReal_sq_normSum_le (ξ := fun i => f j ∘ X i) (fun i => (hf j).comp (hX i))
    (h2 j) (hindep.comp (fun _ => f j) fun _ => hf j) (fun i => (hident i).comp (hf j)) n
  have hcov : empiricalCovMatrix P X f j j = Var[f j ∘ X 0; P] := by
    simp only [empiricalCovMatrix, Matrix.of_apply]
    exact covariance_self ((hf j).comp (hX 0)).aemeasurable
  rw [hcov]
  exact h

/-- `E|a b| + E(a² + b² − |a b|) = E a² + E b²` for a random vector `(a, b)`. -/
theorem lintegral_abs_mul_add_eq {α : Type*} [MeasurableSpace α] (ρ : Measure α)
    {W : α → EuclideanSpace ℝ (Fin 2)} (hW : Measurable W) :
    ∫⁻ x, ENNReal.ofReal |W x 0 * W x 1| ∂ρ +
        ∫⁻ x, ENNReal.ofReal (W x 0 ^ 2 + W x 1 ^ 2 - |W x 0 * W x 1|) ∂ρ =
      ∫⁻ x, ENNReal.ofReal (W x 0 ^ 2) ∂ρ + ∫⁻ x, ENNReal.ofReal (W x 1 ^ 2) ∂ρ := by
  have hc : ∀ j : Fin 2, Measurable fun x => W x j := fun j =>
    (measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 _).comp hW)
  have m1 : Measurable fun x => ENNReal.ofReal |W x 0 * W x 1| :=
    (continuous_abs.measurable.comp ((hc 0).mul (hc 1))).ennreal_ofReal
  have m2 : Measurable fun x => ENNReal.ofReal (W x 0 ^ 2) :=
    ((hc 0).pow_const 2).ennreal_ofReal
  rw [← lintegral_add_left m1, ← lintegral_add_left m2]
  refine lintegral_congr fun x => ?_
  have hab : |W x 0 * W x 1| ≤ W x 0 ^ 2 + W x 1 ^ 2 := by
    rw [abs_mul]
    nlinarith [sq_abs (W x 0), sq_abs (W x 1), sq_nonneg (|W x 0| - |W x 1|),
      abs_nonneg (W x 0), abs_nonneg (W x 1)]
  rw [← ENNReal.ofReal_add (abs_nonneg _) (by linarith),
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  congr 1
  ring

/-- **Convergence of `E|𝔾ₙ f₀ · 𝔾ₙ f₁|`**: for i.i.d. `Xᵢ` and `f_j(X₀) ∈ L²`,
`E|𝔾ₙ f₀ 𝔾ₙ f₁| → E_{N(0, S)}|v₀ v₁|`. The proof: the bivariate central limit theorem
(`tendstoInDistribution_empiricalVec`) and van der Vaart and Wellner (2023), Theorem 1.11.3 (ii),
p. 68 (`tendsto_lintegral_of_tendstoInDistribution_of_add_le`), applied to `h = |v₀ v₁|` and
`g = v₀² + v₁² − |v₀ v₁| ≥ 0`, with `E (𝔾ₙ f_j)² ≤ S_{jj} = E_{N(0, S)} v_j²`. -/
theorem tendsto_lintegral_abs_mul_empiricalVec (hX : ∀ i, Measurable (X i))
    {f : Fin 2 → 𝒳 → ℝ} (hf : ∀ j, Measurable (f j)) (h2 : ∀ j, MemLp (f j ∘ X 0) 2 P)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    Tendsto (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal
        |empiricalVec P X f n ω 0 * empiricalVec P X f n ω 1| ∂P) atTop
      (𝓝 (∫⁻ v, ENNReal.ofReal |v 0 * v 1|
        ∂(multivariateGaussian 0 (empiricalCovMatrix P X f)))) := by
  set S := empiricalCovMatrix P X f
  have hS : S.PosSemidef := posSemidef_empiricalCovMatrix h2
  set ν := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S
  set V := empiricalVec P X f
  have hVm : ∀ n, Measurable (V n) := measurable_empiricalVec hX hf
  have hc : ∀ j : Fin 2, Continuous fun v : EuclideanSpace ℝ (Fin 2) => v j := fun j =>
    (continuous_apply j).comp (PiLp.continuous_ofLp 2 _)
  set h : EuclideanSpace ℝ (Fin 2) → ℝ := fun v => |v 0 * v 1|
  set g : EuclideanSpace ℝ (Fin 2) → ℝ := fun v => v 0 ^ 2 + v 1 ^ 2 - |v 0 * v 1|
  have hg0 : 0 ≤ g := fun v => by
    have hab : |v 0 * v 1| ≤ v 0 ^ 2 + v 1 ^ 2 := by
      rw [abs_mul]
      nlinarith [sq_abs (v 0), sq_abs (v 1), sq_nonneg (|v 0| - |v 1|),
        abs_nonneg (v 0), abs_nonneg (v 1)]
    simp only [g, Pi.zero_apply]
    linarith
  have hhc : Continuous h := continuous_abs.comp ((hc 0).mul (hc 1))
  have hgc : Continuous g := (((hc 0).pow 2).add ((hc 1).pow 2)).sub hhc
  have hkeyI : ∫⁻ v, ENNReal.ofReal (h (id v)) ∂ν + ∫⁻ v, ENNReal.ofReal (g (id v)) ∂ν =
      ENNReal.ofReal (S 0 0) + ENNReal.ofReal (S 1 1) := by
    have := lintegral_abs_mul_add_eq ν (W := id) measurable_id
    simp only [id] at this
    simp only [h, g, id]
    rw [this, lintegral_ofReal_sq_eval_multivariateGaussian hS,
      lintegral_ofReal_sq_eval_multivariateGaussian hS]
  have hfin : ∫⁻ v, ENNReal.ofReal (g (id v)) ∂ν ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
      (le_add_self.trans_eq hkeyI)
  refine tendsto_lintegral_of_tendstoInDistribution_of_add_le
    (tendstoInDistribution_empiricalVec hf h2 hindep hident) hhc hgc (fun v => abs_nonneg _)
    hg0 hfin fun n => ?_
  rw [hkeyI]
  have := lintegral_abs_mul_add_eq P (hVm n)
  simp only [h, g]
  rw [this]
  exact add_le_add (lintegral_ofReal_empiricalVec_sq_le hX hf h2 hindep hident n 0)
    (lintegral_ofReal_empiricalVec_sq_le hX hf h2 hindep hident n 1)

end MultivariateCLT

end QuantileProcess.Core
