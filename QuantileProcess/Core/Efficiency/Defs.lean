/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.Core.Empirical.Sample
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Local experiments, regularity and efficiency: definitions

On the finite sample spaces `Fin n → ℝ` with laws `sampleLaw μ n = μ^⊗n`.

* `BddScore P h`: `h ∈ 𝓗 = L^∞_0(P)`, bounded measurable with `Ph = 0`; `supNorm h = sup |h|`.
* `tilt P h t`: `dP_{t,h} = (1 + t h) dP`; `pathLaw P h n = P_{n,h}`, the tilt at
  `t = n^{-1/2}` when `n > ‖h‖_∞²` and the tilt is a probability measure, and `P` otherwise.
* `TiltDQM P h`: differentiability in quadratic mean of `t ↦ P_{t,h}` at `0` with score `h`.
* `DiffAlongTilts P θ θdot`: `(θ(P_{t,h}) - θ(P))/t → θdot h` as `t → 0` for every `h ∈ 𝓗`,
  with `θdot` linear on `𝓗` and continuous for the `L²(P)` norm; `tendsto_tiltPaths_of_pos`
  reduces this to `t ↓ 0`.
* `adjNormSq P θdot b* = ‖θdot* b*‖² = sup_{h ∈ 𝓗, Ph² > 0} (b* θdot h)² / Ph²`.
* `IsRegular P θ T L`, `IsEfficient P θ T`: regular and efficient estimator sequences.
* `AsympNormalOn P H`, `AsympNormalTilts P`: asymptotic normality of the bounded-tilt
  experiments.
-/

namespace QuantileProcess.Core

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- `h ∈ 𝓗`: bounded measurable with `Ph = 0`. -/
def BddScore (P : Measure ℝ) (h : ℝ → ℝ) : Prop :=
  Measurable h ∧ (∃ C, ∀ x, |h x| ≤ C) ∧ ∫ x, h x ∂P = 0

/-- `‖h‖_∞ = sup_x |h x|`. -/
noncomputable def supNorm (h : ℝ → ℝ) : ℝ := ⨆ x, |h x|

/-- The bounded tilt `dP_{t,h} = (1 + t h) dP`. -/
noncomputable def tilt (P : Measure ℝ) (h : ℝ → ℝ) (t : ℝ) : Measure ℝ :=
  P.withDensity fun x => ENNReal.ofReal (1 + t * h x)

open Classical in
/-- `P_{n,h}`: the tilt at `t = n^{-1/2}` when `n > ‖h‖_∞²` and the tilt is a probability measure
(always the case then, for `h ∈ 𝓗`), and `P` otherwise. -/
noncomputable def pathLaw (P : Measure ℝ) (h : ℝ → ℝ) (n : ℕ) : Measure ℝ :=
  if supNorm h ^ 2 < n ∧ IsProbabilityMeasure (tilt P h (√(n : ℝ))⁻¹) then
    tilt P h (√(n : ℝ))⁻¹ else P

instance (P : Measure ℝ) [IsProbabilityMeasure P] (h : ℝ → ℝ) (n : ℕ) :
    IsProbabilityMeasure (pathLaw P h n) := by
  unfold pathLaw
  split_ifs with hc
  · exact hc.2
  · infer_instance


/-- Differentiability in quadratic mean of `t ↦ P_{t,h}` at `0` with score `h`. -/
def TiltDQM (P : Measure ℝ) (h : ℝ → ℝ) : Prop :=
  Tendsto (fun t : ℝ => ∫ x, ((√(1 + t * h x) - 1) / t - h x / 2) ^ 2 ∂P) (𝓝[≠] 0) (𝓝 0)

section Efficiency

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- **Differentiability along the tilt paths** (Section 7.1 of the integrated quantile paper):
for every `h ∈ 𝓗`, `(θ(P_{t,h}) - θ(P))/t → θ̇ h` as `t → 0`, `t ≠ 0`, with `θ̇` linear on `𝓗`
and continuous for the `L²(P)` norm. -/
def DiffAlongTilts (P : Measure ℝ) (θ : Measure ℝ → B) (θdot : (ℝ → ℝ) → B) : Prop :=
  (∀ h g, BddScore P h → BddScore P g → θdot (h + g) = θdot h + θdot g) ∧
  (∀ (c : ℝ) h, BddScore P h → θdot (c • h) = c • θdot h) ∧
  (∃ C, ∀ h, BddScore P h → ‖θdot h‖ ≤ C * √(∫ x, h x ^ 2 ∂P)) ∧
  ∀ h, BddScore P h →
    Tendsto (fun t : ℝ => t⁻¹ • (θ (tilt P h t) - θ P)) (𝓝[≠] 0) (𝓝 (θdot h))

/-- `‖θ̇* b*‖² = sup_{h ∈ 𝓗, Ph² > 0} (b* θ̇ h)² / Ph²`. -/
noncomputable def adjNormSq (P : Measure ℝ) (θdot : (ℝ → ℝ) → B) (b : StrongDual ℝ B) : ℝ :=
  ⨆ h : {h : ℝ → ℝ // BddScore P h ∧ 0 < ∫ x, h x ^ 2 ∂P},
    b (θdot h.1) ^ 2 / ∫ x, h.1 x ^ 2 ∂P

variable [MeasurableSpace B] [BorelSpace B]

/-- Regularity of an estimator sequence (Section 7.1 of the integrated quantile paper). -/
def IsRegular (P : Measure ℝ) [IsProbabilityMeasure P] (θ : Measure ℝ → B)
    (T : ∀ n, (Fin n → ℝ) → B) (L : Measure B) [IsProbabilityMeasure L] : Prop :=
  (∀ n, Measurable (T n)) ∧ ∀ h, BddScore P h →
    TendstoInDistribution (fun (n : ℕ) (x : Fin n → ℝ) => √(n : ℝ) • (T n x - θ (pathLaw P h n)))
      atTop id (fun n => sampleLaw (pathLaw P h n) n) L

/-- Efficiency (Section 7.1 of the integrated quantile paper). -/
def IsEfficient (P : Measure ℝ) [IsProbabilityMeasure P] (θ : Measure ℝ → B)
    (T : ∀ n, (Fin n → ℝ) → B) : Prop :=
  ∃ θdot : (ℝ → ℝ) → B, DiffAlongTilts P θ θdot ∧
    ∃ L : Measure B, ∃ _ : IsProbabilityMeasure L, IsRegular P θ T L ∧
      ∀ b : StrongDual ℝ B, L.map b = gaussianReal 0 (adjNormSq P θdot b).toNNReal

end Efficiency

/-- **Asymptotically normal experiments** (van der Vaart and Wellner 2023, p. 559), for the
i.i.d. bounded-tilt experiments `(Pⁿ_{n,h} : h ∈ H)` of §3.12.1 (p. 566), with
`P_{n,0} = P` and the inner product `⟨h, g⟩ = P(hg)` of `L²(P)`. The source defines
`Δ_{n,h}` by `log dP_{n,h}ⁿ/dPⁿ = Δ_{n,h} - ½‖h‖²` and asks that `Δ_{n,h} ⇝ Δ_h` marginally
under `Pⁿ`, where `Δ` is the iso-Gaussian process: for every finite family `h_1, …, h_k ∈ H`,
`(Δ_{n,h_1}, …, Δ_{n,h_k}) ⇝ N_k(0, (P h_i h_j)_{ij})`. The likelihood ratio is the
Radon–Nikodym derivative of `P_{n,h}ⁿ` with respect to `Pⁿ`, and `log 0 = 0` (in the source
`log 0 = -∞`; for bounded tilts the ratio is positive for all large `n`). The definition is used
with `H` a linear space of bounded scores (`𝓗`, or the line through one score). -/
def AsympNormalOn (P : Measure ℝ) [IsProbabilityMeasure P] (H : Set (ℝ → ℝ)) : Prop :=
  ∀ (k : ℕ) (h : Fin k → ℝ → ℝ), (∀ j, h j ∈ H) →
    TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → ℝ) => (WithLp.toLp 2 fun j =>
        Real.log ((sampleLaw (pathLaw P (h j) n) n).rnDeriv (sampleLaw P n) x).toReal +
          (∫ y, h j y ^ 2 ∂P) / 2 : EuclideanSpace ℝ (Fin k)))
      atTop id (fun n => sampleLaw P n)
      (multivariateGaussian 0 (Matrix.of fun i j => ∫ y, h i y * h j y ∂P))

/-- The bounded-tilt experiments indexed by all of `𝓗` are asymptotically normal. -/
def AsympNormalTilts (P : Measure ℝ) [IsProbabilityMeasure P] : Prop :=
  AsympNormalOn P {h | BddScore P h}

theorem AsympNormalOn.mono {P : Measure ℝ} [IsProbabilityMeasure P] {H H' : Set (ℝ → ℝ)}
    (hH : AsympNormalOn P H) (h' : H' ⊆ H) : AsympNormalOn P H' :=
  fun k h hh => hH k h fun j => h' (hh j)

/-- A bounded measurable function is integrable for a finite measure. -/
theorem integrable_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact hC x)



/-- `n^{-1/2} → 0`. -/
theorem tendsto_inv_sqrt_nat : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

/-! ### Bounded scores and tilts -/

section BoundedScore

variable {P : Measure ℝ} {h : ℝ → ℝ}

/-- A bounded score is in every `L^p(P)`. -/
theorem BddScore.memLp [IsFiniteMeasure P] (hh : BddScore P h) (p : ℝ≥0∞) : MemLp h p P := by
  obtain ⟨C, hC⟩ := hh.2.1
  exact MemLp.of_bound hh.1.aestronglyMeasurable C
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hC x)

/-- A multiple of a bounded score is a bounded score. -/
theorem BddScore.smul (hh : BddScore P h) (s : ℝ) :
    BddScore P (s • h) := by
  obtain ⟨hm, ⟨C, hC⟩, h0⟩ := hh
  refine ⟨hm.const_smul s, ⟨|s| * C, fun x => ?_⟩, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg s)
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul, h0, mul_zero]

/-- A bounded score is bounded by its sup norm. -/
theorem abs_le_supNorm (hh : BddScore P h) (x : ℝ) : |h x| ≤ supNorm h := by
  obtain ⟨C, hC⟩ := hh.2.1
  exact le_ciSup (f := fun x => |h x|) ⟨C, by rintro _ ⟨y, rfl⟩; exact hC y⟩ x

/-- The sup norm of a bounded score is nonnegative. -/
theorem supNorm_nonneg (hh : BddScore P h) : 0 ≤ supNorm h :=
  (abs_nonneg _).trans (abs_le_supNorm hh 0)

/-- The tilt density `1 + t h` is positive when `|t| sup|h| < 1`. -/
theorem tilt_density_pos (hh : BddScore P h) {t : ℝ} (ht : |t| * supNorm h < 1) (x : ℝ) :
    0 < 1 + t * h x := by
  have h1 : |t * h x| ≤ |t| * supNorm h := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le_supNorm hh x) (abs_nonneg t)
  have h2 := neg_abs_le (t * h x)
  linarith

/-- The tilt density `x ↦ 1 + t h(x)` (as an extended nonnegative real) is measurable. -/
theorem measurable_tilt_density (hh : BddScore P h) (t : ℝ) :
    Measurable fun x => ENNReal.ofReal (1 + t * h x) :=
  ENNReal.measurable_ofReal.comp (measurable_const.add (measurable_const.mul hh.1))

/-- An integrable function is integrable under a bounded tilt with `|t| sup|h| < 1`. -/
theorem integrable_tilt (hh : BddScore P h) {t : ℝ} (ht : |t| * supNorm h < 1) {g : ℝ → ℝ}
    (hg : Integrable g P) : Integrable g (tilt P h t) := by
  unfold tilt
  rw [integrable_withDensity_iff_integrable_smul' (measurable_tilt_density hh t)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine (hg.norm.const_mul 2).mono'
    (((measurable_tilt_density hh t).ennreal_toReal).aestronglyMeasurable.smul hg.1)
    (ae_of_all _ fun x => ?_)
  have hpos := tilt_density_pos hh ht x
  have h1 : |t * h x| ≤ |t| * supNorm h := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le_supNorm hh x) (abs_nonneg t)
  have h2 := le_abs_self (t * h x)
  rw [ENNReal.toReal_ofReal hpos.le, norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

end BoundedScore

/-! ### One-sided path derivatives -/

section Paths

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- `P_{-t,h} = P_{t,-h}`. -/
theorem tilt_neg_score (P : Measure ℝ) (h : ℝ → ℝ) (t : ℝ) :
    tilt P ((-1 : ℝ) • h) t = tilt P h (-t) := by
  unfold tilt
  congr 1
  funext x
  simp only [Pi.smul_apply, smul_eq_mul]
  ring_nf

/-- **One-sided path derivatives are two-sided.** If for every `h ∈ 𝓗` the quotient
`(θ(P_{t,h}) - θ(P))/t` tends to `θ̇ h` as `t ↓ 0`, and `θ̇ (-h) = -θ̇ h`, then it tends to `θ̇ h`
as `t → 0`, `t ≠ 0`: the path with score `h` at `-t` is the path with score `-h` at `t`. -/
theorem tendsto_tiltPaths_of_pos {P : Measure ℝ} {θ : Measure ℝ → B} {θdot : (ℝ → ℝ) → B}
    (hneg : ∀ h, BddScore P h → θdot ((-1 : ℝ) • h) = (-1 : ℝ) • θdot h)
    (hpos : ∀ h, BddScore P h →
      Tendsto (fun t : ℝ => t⁻¹ • (θ (tilt P h t) - θ P)) (𝓝[>] 0) (𝓝 (θdot h)))
    {h : ℝ → ℝ} (hh : BddScore P h) :
    Tendsto (fun t : ℝ => t⁻¹ • (θ (tilt P h t) - θ P)) (𝓝[≠] 0) (𝓝 (θdot h)) := by
  rw [← nhdsLT_sup_nhdsGT]
  refine Tendsto.sup ?_ (hpos h hh)
  have hm := (hpos _ (hh.smul (-1))).comp (tendsto_neg_nhdsLT_neg (a := (0 : ℝ)))
  rw [neg_zero] at hm
  have hlim := hm.neg
  have e : -θdot ((-1 : ℝ) • h) = θdot h := by
    rw [hneg h hh, neg_one_smul ℝ (θdot h), neg_neg]
  rw [e] at hlim
  refine hlim.congr fun t => ?_
  rw [Function.comp_apply, tilt_neg_score, neg_neg, inv_neg, neg_smul, neg_neg]

end Paths

end QuantileProcess.Core
