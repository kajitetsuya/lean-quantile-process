/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.Core.CLT.Multivariate
import QuantileProcess.Core.Empirical.Cdf
import QuantileProcess.Core.Empirical.Sample
import QuantileProcess.Core.Cdf.Law

/-!
# The `L¹` distance between the empirical and the true cdf (del Barrio–Giné–Matrán 1999)

E. del Barrio, E. Giné and C. Matrán (1999), *Central limit theorems for the Wasserstein
distance between the empirical and the true distributions*, Ann. Probab. 27, 1009–1071,
Theorem 2.1(b) (p. 1014; proof pp. 1015–1017) and Theorem 2.4(a) (p. 1025, display (2.33)).

Let `X₀, X₁, …` be i.i.d. on `(Ω, P)` with law `μ` (`IIDSample μ P X`), `F = cdf μ`, `F_n` the
empirical cdf of `X₀, …, X_{n−1}` (`empCdf`), `ζ_n = √n ∫ |F_n − F| ∈ [0, ∞]`,
`σ = √(F(1 − F))` and `𝔾ₙ(t) = n^{-1/2} (∑_{k < n} 1{X_k ≤ t} − n F(t)) = √n (F_n(t) − F(t))`.

## Main results

* `l1DistTightNecessity` proves `L1DistTightNecessity`: if `(ζ_n)` is
  stochastically bounded, then `∫ σ < ∞` (Theorem 2.1(b), "only if").
* `l1DistSecondMoment` proves `L1DistSecondMoment`: if `∫ σ < ∞`, then
  `E ζ_n²` converges to a finite limit (Theorem 2.4(a), `p = r = 2`). The limit is given by
  `L1Distance.tendsto_lintegral_sq` as `∬ E|G_s G_t| ds dt`, `(G_s, G_t)` centred Gaussian with
  the covariance matrix of `(1{X ≤ s}, 1{X ≤ t})`.

## General tools

The convergence of moments under convergence in distribution, the Paley–Zygmund-type
bound, the Gaussian moments and the second moment of a normalized sum are in
`Core/CLT/Moments.lean`; the multivariate central limit theorem
(`tendstoInDistribution_empiricalVec`, `tendsto_lintegral_abs_mul_empiricalVec`) is in
`Core/CLT/Multivariate.lean`.

## Deviations from the source

* **Theorem 2.1(b).** The source states the conclusion as `Λ_{2,1}(X) < ∞`, which it notes
  (p. 1014) is equivalent to its condition (2.1), `∫ √(F(1 − F)) < ∞`; the conclusion here is
  (2.1), and the equivalence is not formalized. The source reduces to `X ≥ 0` and proves
  `sup_n E ζ_n < ∞` (display (2.10)) with maximal inequalities, and then uses the binomial moment
  bounds (2.11)–(2.12). Neither step is used here. On a bounded interval `I`, Fatou's lemma in
  `t` and `n` and the central limit theorem at each `t` give
  `E|N(0, 1)| ∫_I σ ≤ liminf_n E ∫_I |𝔾ₙ|` in place of (2.11)–(2.12); Tonelli's theorem and
  Cauchy–Schwarz give `E (∫_I |𝔾ₙ|)² ≤ (∫_I σ)²`; the Paley–Zygmund bound then shows that
  `P(ζ_n > E|N(0, 1)| ∫_I σ / 4)` stays above a fixed positive level, which contradicts
  stochastic boundedness when `∫ σ = ∞`. This replaces the uniform first-moment bound (2.10),
  so no maximal inequality (the source uses Montgomery-Smith's Lévy-type inequality and
  Hoffmann-Jørgensen's inequality, pp. 1015–1016) and no moment bound of the kind in the remark
  after Lemma 2.3.9 of van der Vaart and Wellner (2023), p. 178, is needed, and no moment
  condition on `X` is assumed.
* **Theorem 2.4(a)** is formalized for `p = r = 2` only. The source derives it from its
  Theorem 2.1(a) (the central limit theorem in `L¹(ℝ)`) and de Acosta and Giné (1979),
  Theorem 5.1 (p. 1025). Neither is used here. By Tonelli's theorem
  `E ζ_n² = ∬ E|𝔾ₙ(s)| |𝔾ₙ(t)| ds dt`; each integrand converges by the bivariate central limit
  theorem together with van der Vaart and Wellner (2023), Theorem 1.11.3 (ii), p. 68, with the
  limsup bound coming from `E 𝔾ₙ(u)² ≤ F(u)(1 − F(u))`, and is bounded, by Cauchy–Schwarz, by
  `σ(s) σ(t)`, which is integrable on `ℝ²` under (2.1); dominated convergence concludes. The
  limit is not identified with `E (∫ |B(F(t))| dt)²` for a Brownian bridge `B`.
* **Conventions.** The law of the sample is the separate measure `μ` of `IIDSample`, with
  `P ∘ X₀⁻¹ = μ`; all moments are ordinary (lower) Lebesgue integrals with respect to `P`, and
  convergence in distribution is Mathlib's `TendstoInDistribution`. The empirical cdf `empCdf`
  and the sums `𝔾ₙ` both use the observations `X₀, …, X_{n−1}`.
-/

namespace QuantileProcess.Core

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### The statements -/

/-- **Stochastic boundedness of `√n ‖F_n - F‖₁` forces (2.1).**

del Barrio, Giné and Matrán (1999), *Ann. Probab.* 27, Theorem 2.1(b), p. 1014, the "only if"
direction (proof pp. 1015–1017). No moment condition is assumed. The source states the
conclusion as `Λ_{2,1}(X) < ∞`, which it notes (p. 1014) is equivalent to its condition (2.1),
`∫ √(F(t)(1 - F(t))) dt < ∞`; (2.1) is the conclusion here.

Stochastic boundedness is stated as: for each `ε > 0` there is `M` with `P(ζ_n > M) ≤ ε` for all
large `n`. This is equivalent to the form with all `n`: for `n ≥ 1` each `ζ_n` is either almost
surely finite (when `E|X| < ∞`) or identically `∞`, and `ζ_0 = 0`. The statement is for an
i.i.d. sequence on a general probability space; it depends only on the law of the sample. -/
def L1DistTightNecessity : Prop :=
  ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ), IIDSample μ P X →
    (∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ᶠ n : ℕ in atTop,
      P {ω | ENNReal.ofReal M < ENNReal.ofReal √(n : ℝ) *
        ∫⁻ t, ‖empCdf (fun i => X i ω) n t - cdf μ t‖ₑ} ≤ ENNReal.ofReal ε) →
    ∫⁻ t, ENNReal.ofReal √(cdf μ t * (1 - cdf μ t)) < ∞

/-- **Convergence of the second moment of `√n ‖F_n - F‖₁`.**

del Barrio, Giné and Matrán (1999), Theorem 2.4(a), p. 1025, display (2.33), with `p = r = 2`:
if `X ∈ L_{2,1}` and `E|X|^p < ∞` for some `p ≥ 2`, then `E ζ_n^r → E (∫ |B(F(t))| dt)^r` for
`0 < r ≤ p`, where `B` is a Brownian bridge. Under (2.1), `X ∈ L_{2,1}` (equivalence (2.1) ⇔
(2.1'), p. 1014) and `L_{2,1} ⊂ L₂` (p. 1014), so `p = 2` applies. The limit is finite: by
Minkowski's integral inequality `(E (∫ |B(F)|)²)^{1/2} ≤ ∫ (E B(F(t))²)^{1/2} dt =
∫ √(F(1-F)) < ∞`. Only the existence of a finite limit is stated here. -/
def L1DistSecondMoment : Prop :=
  ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ), IIDSample μ P X →
    ∫⁻ t, ENNReal.ofReal √(cdf μ t * (1 - cdf μ t)) < ∞ →
    ∃ C : ℝ≥0∞, C < ∞ ∧ Tendsto (fun n : ℕ => ∫⁻ ω, (ENNReal.ofReal √(n : ℝ) *
      ∫⁻ t, ‖empCdf (fun i => X i ω) n t - cdf μ t‖ₑ) ^ 2 ∂P) atTop (𝓝 C)

namespace L1Distance

/-! ### The empirical process of an i.i.d. sample at a point -/

section PointProcess

/-- The step `1{x ≤ t}`, the summand of `n F_n(t)`. -/
noncomputable def step (t x : ℝ) : ℝ := if x ≤ t then 1 else 0

theorem measurable_step (t : ℝ) : Measurable (step t) :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

/-- The standard deviation `σ(t) = √(F(t)(1 − F(t)))` of `1{X ≤ t}`, in `[0, ∞]`. -/
noncomputable def cdfSd (μ : Measure ℝ) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal √(cdf μ t * (1 - cdf μ t))

theorem measurable_cdfSd (μ : Measure ℝ) : Measurable (cdfSd μ) :=
  (Real.continuous_sqrt.measurable.comp ((monotone_cdf μ).measurable.mul
    (measurable_const.sub (monotone_cdf μ).measurable))).ennreal_ofReal

theorem cdf_mul_one_sub_nonneg (μ : Measure ℝ) (t : ℝ) : 0 ≤ cdf μ t * (1 - cdf μ t) :=
  mul_nonneg (cdf_nonneg μ t) (sub_nonneg.2 (cdf_le_one μ t))

theorem cdfSd_le_one (μ : Measure ℝ) (t : ℝ) : cdfSd μ t ≤ 1 := by
  refine ENNReal.ofReal_le_one.2 (Real.sqrt_le_one.2 ?_)
  nlinarith [cdf_nonneg μ t, cdf_le_one μ t]

variable {μ : Measure ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}

/-- The empirical process at `t`: `𝔾ₙ(t) = n^{-1/2} (∑_{k < n} 1{X_k ≤ t} − n F(t))`. -/
noncomputable def cdfProc (μ : Measure ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, step t (X k ω) - n * cdf μ t)

theorem measurable_cdfProc (hX : ∀ i, Measurable (X i)) (n : ℕ) :
    Measurable fun q : Ω × ℝ => cdfProc μ X n q.2 q.1 := by
  unfold cdfProc step
  exact measurable_const.mul ((Finset.measurable_fun_sum _ fun k _ => Measurable.ite
    (measurableSet_le ((hX k).comp measurable_fst) measurable_snd) measurable_const
    measurable_const).sub (measurable_const.mul ((monotone_cdf μ).measurable.comp measurable_snd)))

theorem measurable_abs_cdfProc (hX : ∀ i, Measurable (X i)) (n : ℕ) :
    Measurable fun q : Ω × ℝ => ENNReal.ofReal |cdfProc μ X n q.2 q.1| :=
  (continuous_abs.measurable.comp (measurable_cdfProc hX n)).ennreal_ofReal

theorem measurable_cdfProc_mul (hX : ∀ i, Measurable (X i)) (n : ℕ) :
    Measurable fun q : Ω × (ℝ × ℝ) =>
      ENNReal.ofReal |cdfProc μ X n q.2.1 q.1| * ENNReal.ofReal |cdfProc μ X n q.2.2 q.1| := by
  have h := measurable_abs_cdfProc (μ := μ) hX n
  have h1 : Measurable fun q : Ω × (ℝ × ℝ) => ENNReal.ofReal |cdfProc μ X n q.2.1 q.1| :=
    Measurable.comp (g := fun q : Ω × ℝ => ENNReal.ofReal |cdfProc μ X n q.2 q.1|)
      (f := fun q : Ω × (ℝ × ℝ) => (q.1, q.2.1)) h (measurable_fst.prodMk measurable_snd.fst)
  have h2 : Measurable fun q : Ω × (ℝ × ℝ) => ENNReal.ofReal |cdfProc μ X n q.2.2 q.1| :=
    Measurable.comp (g := fun q : Ω × ℝ => ENNReal.ofReal |cdfProc μ X n q.2 q.1|)
      (f := fun q : Ω × (ℝ × ℝ) => (q.1, q.2.2)) h (measurable_fst.prodMk measurable_snd.snd)
  exact h1.mul h2

omit [MeasurableSpace Ω] in
/-- `√n |F_n(t) − F(t)| = |𝔾ₙ(t)|`, with `F_n` the empirical cdf of `X₀, …, X_{n−1}`. -/
theorem ofReal_sqrt_mul_enorm_empCdf_sub (n : ℕ) (ω : Ω) (t : ℝ) :
    ENNReal.ofReal √(n : ℝ) * ‖empCdf (fun i => X i ω) n t - cdf μ t‖ₑ =
      ENNReal.ofReal |cdfProc μ X n t ω| := by
  have key : √(n : ℝ) * (empCdf (fun i => X i ω) n t - cdf μ t) = cdfProc μ X n t ω := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [cdfProc]
    simp only [cdfProc, empCdf, step]
    set s := √(n : ℝ)
    have hs : s ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
    have hns : s * s = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
    rw [← hns]
    field_simp
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← key, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]

omit [MeasurableSpace Ω] in
/-- `√n ∫ |F_n − F| dν = ∫ |𝔾ₙ(t)| dν(t)`. -/
theorem sqrt_mul_lintegral_eq (ν : Measure ℝ) (n : ℕ) (ω : Ω) :
    ENNReal.ofReal √(n : ℝ) * ∫⁻ t, ‖empCdf (fun i => X i ω) n t - cdf μ t‖ₑ ∂ν =
      ∫⁻ t, ENNReal.ofReal |cdfProc μ X n t ω| ∂ν := by
  have hm : Measurable fun t => ‖empCdf (fun i => X i ω) n t - cdf μ t‖ₑ :=
    ((monotone_empCdf _ n).measurable.sub (monotone_cdf μ).measurable).enorm
  rw [← lintegral_const_mul _ hm]
  exact lintegral_congr fun t => ofReal_sqrt_mul_enorm_empCdf_sub n ω t

/-- **Tonelli**: `E (∫ |𝔾ₙ| dν)² = ∬ E|𝔾ₙ(s)| |𝔾ₙ(t)| dν(s) dν(t)`. -/
theorem lintegral_sq_eq_lintegral_prod [SFinite P] (hX : ∀ i, Measurable (X i))
    (ν : Measure ℝ) [SFinite ν] (n : ℕ) :
    ∫⁻ ω, (∫⁻ t, ENNReal.ofReal |cdfProc μ X n t ω| ∂ν) ^ 2 ∂P =
      ∫⁻ z, ∫⁻ ω, ENNReal.ofReal |cdfProc μ X n z.1 ω| *
        ENNReal.ofReal |cdfProc μ X n z.2 ω| ∂P ∂(ν.prod ν) := by
  have hsq : ∀ ω, (∫⁻ t, ENNReal.ofReal |cdfProc μ X n t ω| ∂ν) ^ 2 =
      ∫⁻ z, ENNReal.ofReal |cdfProc μ X n z.1 ω| *
        ENNReal.ofReal |cdfProc μ X n z.2 ω| ∂(ν.prod ν) := fun ω => by
    have ham : AEMeasurable (fun t => ENNReal.ofReal |cdfProc μ X n t ω|) ν :=
      ((measurable_abs_cdfProc hX n).comp (measurable_const.prodMk measurable_id)).aemeasurable
    rw [sq, lintegral_prod_mul ham ham]
  simp_rw [hsq]
  exact lintegral_lintegral_swap (measurable_cdfProc_mul hX n).aemeasurable

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure P]

omit [IsProbabilityMeasure μ] in
theorem memLp_step (hX : IIDSample μ P X) (t : ℝ) : MemLp (fun ω => step t (X 0 ω)) 2 P :=
  memLp_of_bounded (a := 0) (b := 1) (Eventually.of_forall fun ω => by
    show step t (X 0 ω) ∈ Icc 0 1
    unfold step
    split_ifs <;> simp) ((measurable_step t).comp (hX.measurable 0)).aestronglyMeasurable 2

omit [IsProbabilityMeasure P] in
/-- `E 1{X₀ ≤ t} = F(t)`. -/
theorem integral_step (hX : IIDSample μ P X) (t : ℝ) : P[fun ω => step t (X 0 ω)] = cdf μ t := by
  rw [← integral_map (hX.measurable 0).aemeasurable (measurable_step t).aestronglyMeasurable,
    hX.map_eq]
  exact integral_ite_le_eq_cdf μ t

/-- `Var 1{X₀ ≤ t} = F(t)(1 − F(t))`. -/
theorem variance_step (hX : IIDSample μ P X) (t : ℝ) :
    Var[fun ω => step t (X 0 ω); P] = cdf μ t * (1 - cdf μ t) := by
  have hsq : (fun ω => step t (X 0 ω)) ^ 2 = fun ω => step t (X 0 ω) := by
    funext ω
    simp only [Pi.pow_apply, step]
    split_ifs <;> norm_num
  rw [variance_eq_sub (memLp_step hX t), hsq, integral_step hX t]
  ring

/-- `E 𝔾ₙ(u)² ≤ F(u)(1 − F(u))`. -/
theorem lintegral_sq_cdfProc_le (hX : IIDSample μ P X) (n : ℕ) (u : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (cdfProc μ X n u ω ^ 2) ∂P ≤
      ENNReal.ofReal (cdf μ u * (1 - cdf μ u)) := by
  have h := lintegral_ofReal_sq_normSum_le (ξ := fun k ω => step u (X k ω))
    (fun k => (measurable_step u).comp (hX.measurable k)) (memLp_step hX u)
    (hX.indep.comp (fun _ => step u) fun _ => measurable_step u)
    (fun k => (hX.identDistrib k).comp (measurable_step u)) n
  rw [integral_step hX u, variance_step hX u] at h
  exact h

/-- **The dominating function**: by Cauchy–Schwarz, `E|𝔾ₙ(s)| |𝔾ₙ(t)| ≤ σ(s) σ(t)` for every
`n`, with `σ = √(F(1 − F))`. -/
theorem lintegral_cdfProc_mul_le (hX : IIDSample μ P X) (n : ℕ) (s t : ℝ) :
    ∫⁻ ω, ENNReal.ofReal |cdfProc μ X n s ω| * ENNReal.ofReal |cdfProc μ X n t ω| ∂P ≤
      cdfSd μ s * cdfSd μ t := by
  have hA : ∀ u, AEMeasurable (fun ω => ENNReal.ofReal |cdfProc μ X n u ω|) P := fun u =>
    ((measurable_abs_cdfProc hX.measurable n).comp
      (measurable_id.prodMk measurable_const)).aemeasurable
  have hr : ∀ u, ∫⁻ ω, ENNReal.ofReal |cdfProc μ X n u ω| ^ (2 : ℝ) ∂P ≤
      cdfSd μ u ^ (2 : ℝ) := fun u => by
    have hl : ∀ ω, ENNReal.ofReal |cdfProc μ X n u ω| ^ (2 : ℝ) =
        ENNReal.ofReal (cdfProc μ X n u ω ^ 2) := fun ω => by
      rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two, sq_abs]
    simp_rw [hl]
    refine (lintegral_sq_cdfProc_le hX n u).trans_eq ?_
    rw [cdfSd, ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num), Real.rpow_two,
      Real.sq_sqrt (cdf_mul_one_sub_nonneg μ u)]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two (hA s)
    (hA t)).trans ?_
  refine (mul_le_mul' (ENNReal.rpow_le_rpow (hr s) (by norm_num))
    (ENNReal.rpow_le_rpow (hr t) (by norm_num))).trans_eq ?_
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  norm_num

/-- **The central limit theorem at a point bounds the first moment from below**:
`σ(t) E|N(0, 1)| ≤ liminf_n E|𝔾ₙ(t)|`. -/
theorem le_liminf_lintegral_abs_cdfProc (hX : IIDSample μ P X) (t : ℝ) :
    cdfSd μ t * ∫⁻ x, ENNReal.ofReal |x| ∂(gaussianReal 0 1) ≤
      liminf (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal |cdfProc μ X n t ω| ∂P) atTop := by
  set ξ : ℕ → Ω → ℝ := fun k ω => step t (X k ω)
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub (X := ξ) (Y := id)
    (P' := gaussianReal 0 Var[ξ 0; P].toNNReal) HasLaw.id (memLp_step hX t)
    (hX.indep.comp (fun _ => step t) fun _ => measurable_step t)
    (fun k => (hX.identDistrib k).comp (measurable_step t))
  have h := le_liminf_lintegral_of_tendstoInDistribution hclt continuous_abs
    (fun x => abs_nonneg x)
  have hξ : ∀ (n : ℕ) ω, (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, ξ k ω - n * P[ξ 0]) =
      cdfProc μ X n t ω := fun n ω => by
    simp only [ξ, cdfProc, integral_step hX t]
  simp only [id, hξ] at h
  rwa [lintegral_ofReal_abs_gaussianReal, Real.coe_toNNReal _ (variance_nonneg _ _),
    variance_step hX t] at h

/-- The pair of steps `x ↦ (1{x ≤ s}, 1{x ≤ t})`. -/
noncomputable def stepPair (s t : ℝ) : Fin 2 → ℝ → ℝ := fun j x => step (![s, t] j) x

/-- The limit `E|G_s G_t|`, `(G_s, G_t)` centred Gaussian with the covariance matrix of
`(1{X₀ ≤ s}, 1{X₀ ≤ t})`. -/
noncomputable def gaussLimit (P : Measure Ω) (X : ℕ → Ω → ℝ) (s t : ℝ) : ℝ≥0∞ :=
  ∫⁻ v, ENNReal.ofReal |v 0 * v 1| ∂(multivariateGaussian 0 (empiricalCovMatrix P X (stepPair s t)))

omit [IsProbabilityMeasure P] in
theorem empiricalVec_stepPair (hX : IIDSample μ P X) (s t : ℝ) (n : ℕ) (ω : Ω) (j : Fin 2) :
    empiricalVec P X (stepPair s t) n ω j = cdfProc μ X n (![s, t] j) ω := by
  have hm : P[stepPair s t j ∘ X 0] = cdf μ (![s, t] j) := integral_step hX _
  simp only [empiricalVec, PiLp.toLp_apply]
  rw [hm]
  rfl

/-- **Pointwise convergence**: `E|𝔾ₙ(s)| |𝔾ₙ(t)| → E|G_s G_t|`. -/
theorem tendsto_lintegral_cdfProc_mul (hX : IIDSample μ P X) (s t : ℝ) :
    Tendsto (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal |cdfProc μ X n s ω| *
      ENNReal.ofReal |cdfProc μ X n t ω| ∂P) atTop (𝓝 (gaussLimit P X s t)) := by
  have h := tendsto_lintegral_abs_mul_empiricalVec hX.measurable (f := stepPair s t)
    (fun j => measurable_step _) (fun j => memLp_step hX _) hX.indep hX.identDistrib
  refine h.congr fun n => lintegral_congr fun ω => ?_
  rw [empiricalVec_stepPair hX s t n ω 0, empiricalVec_stepPair hX s t n ω 1, abs_mul,
    ENNReal.ofReal_mul (abs_nonneg _)]
  rfl

end PointProcess

/-! ### Stochastic boundedness forces `∫ √(F(1 − F)) < ∞` -/

section Necessity

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}

/-- `∫ σ = sup_K ∫_{[-K, K]} σ`. -/
theorem lintegral_eq_iSup_Icc (g : ℝ → ℝ≥0∞) :
    ∫⁻ t, g t = ⨆ K : ℕ, ∫⁻ t in Icc (-(K : ℝ)) K, g t := by
  have hU : (⋃ K : ℕ, Icc (-(K : ℝ)) K) = univ := by
    refine eq_univ_of_forall fun t => mem_iUnion.2 ?_
    obtain ⟨K, hK⟩ := exists_nat_ge |t|
    exact ⟨K, abs_le.1 hK⟩
  have hmono : Monotone fun K : ℕ => Icc (-(K : ℝ)) K := fun a b hab =>
    Icc_subset_Icc (neg_le_neg (Nat.cast_le.2 hab)) (Nat.cast_le.2 hab)
  rw [← setLIntegral_univ, ← hU, setLIntegral_iUnion_of_directed g hmono.directed_le]

/-- **Stochastic boundedness of `√n ‖F_n − F‖₁` forces `∫ √(F(1 − F)) < ∞`.**

Let `X₀, X₁, …` be i.i.d. with law `μ` and cdf `F`, `F_n` the empirical cdf of
`X₀, …, X_{n−1}`, `ζ_n = √n ∫ |F_n − F|` and `σ = √(F(1 − F))`. Suppose `∫ σ = ∞`. For a
bounded interval `I = [-K, K]` put `A = ∫_I σ < ∞` and `Z_n = ∫_I |𝔾ₙ| ≤ ζ_n`. Fatou's lemma
and the central limit theorem at each `t` give `c A ≤ liminf_n E Z_n`, `c = E|N(0, 1)| > 0`;
Tonelli's theorem and Cauchy–Schwarz give `E Z_n² ≤ A²`. With `a = c A / 4`, the bound
`E Z_n ≤ a + (E Z_n²)^{1/2} P(Z_n > a)^{1/2}` yields `P(ζ_n > c A / 4) ≥ c² / 16` for all
large `n`. Choosing `K` with `c A / 4 ≥ M` contradicts stochastic boundedness. -/
theorem lintegral_cdfSd_lt_top_of_stochBounded (hX : IIDSample μ P X)
    (hsb : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ᶠ n : ℕ in atTop,
      P {ω | ENNReal.ofReal M < ENNReal.ofReal √(n : ℝ) *
        ∫⁻ t, ‖empCdf (fun i => X i ω) n t - cdf μ t‖ₑ} ≤ ENNReal.ofReal ε) :
    ∫⁻ t, cdfSd μ t < ⊤ := by
  set c := ∫⁻ x, ENNReal.ofReal |x| ∂(gaussianReal 0 1)
  have hc0 : c ≠ 0 := lintegral_ofReal_abs_gaussianReal_ne_zero
  have hct : c ≠ ⊤ := lintegral_ofReal_abs_gaussianReal_ne_top
  set cr := c.toReal
  have hcr : 0 < cr := ENNReal.toReal_pos hc0 hct
  set d := c / 2 / 2
  have hd : d = ENNReal.ofReal (cr / 2 / 2) := by
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_div_of_pos two_pos,
      ENNReal.ofReal_toReal hct, ENNReal.ofReal_ofNat]
  have hd0 : d ≠ 0 := by rw [hd]; simpa using hcr
  have hdt : d ≠ ⊤ := by rw [hd]; exact ENNReal.ofReal_ne_top
  have hσm := measurable_cdfSd μ
  have hA : ∀ n, Measurable fun q : Ω × ℝ => ENNReal.ofReal |cdfProc μ X n q.2 q.1| :=
    measurable_abs_cdfProc hX.measurable
  by_contra hinf
  rw [not_lt, top_le_iff, lintegral_eq_iSup_Icc] at hinf
  obtain ⟨M, hM⟩ := hsb (cr ^ 2 / 32) (by positivity)
  obtain ⟨K, hK⟩ := lt_iSup_iff.1 (hinf ▸ ENNReal.add_lt_top.2
    ⟨ENNReal.div_lt_top ENNReal.ofReal_ne_top hd0, ENNReal.one_lt_top⟩ :
      ENNReal.ofReal M / d + 1 < ⨆ K : ℕ, ∫⁻ t in Icc (-(K : ℝ)) K, cdfSd μ t)
  set I := Icc (-(K : ℝ)) K
  set A := ∫⁻ t in I, cdfSd μ t
  have hA0 : A ≠ 0 := (lt_of_le_of_lt zero_le hK).ne'
  have hAt : A ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in I, 1) ?_
      (setLIntegral_mono measurable_const fun t _ => cdfSd_le_one μ t)
    simp [I, Real.volume_Icc]
  have hMA : ENNReal.ofReal M < A * d :=
    (ENNReal.div_lt_iff (Or.inl hd0) (Or.inl hdt)).1 (lt_of_le_of_lt le_self_add hK)
  -- the truncated statistic `Z_n = ∫_I |𝔾ₙ|`
  set Z : ℕ → Ω → ℝ≥0∞ := fun n ω => ∫⁻ t in I, ENNReal.ofReal |cdfProc μ X n t ω|
  have hZm : ∀ n, Measurable (Z n) := fun n => (hA n).lintegral_prod_right'
  have hZζ : ∀ n ω, Z n ω ≤ ENNReal.ofReal √(n : ℝ) *
      ∫⁻ t, ‖empCdf (fun i => X i ω) n t - cdf μ t‖ₑ := fun n ω => by
    rw [sqrt_mul_lintegral_eq]
    exact setLIntegral_le_lintegral _ _
  have hZ2 : ∀ n, ∫⁻ ω, Z n ω ^ (2 : ℝ) ∂P ≤ A ^ (2 : ℝ) := fun n => by
    simp_rw [ENNReal.rpow_two]
    rw [lintegral_sq_eq_lintegral_prod hX.measurable (volume.restrict I) n, sq,
      ← lintegral_prod_mul hσm.aemeasurable hσm.aemeasurable]
    exact lintegral_mono fun z => lintegral_cdfProc_mul_le hX n z.1 z.2
  -- Fatou and the central limit theorem: `A c ≤ liminf E Z_n`
  have hlim : A * c ≤ liminf (fun n => ∫⁻ ω, Z n ω ∂P) atTop := by
    calc A * c = ∫⁻ t in I, cdfSd μ t * c := (lintegral_mul_const _ hσm).symm
      _ ≤ ∫⁻ t in I, liminf (fun n => ∫⁻ ω, ENNReal.ofReal |cdfProc μ X n t ω| ∂P) atTop :=
          lintegral_mono fun t => le_liminf_lintegral_abs_cdfProc hX t
      _ ≤ liminf (fun n => ∫⁻ t in I, ∫⁻ ω, ENNReal.ofReal |cdfProc μ X n t ω| ∂P) atTop :=
          lintegral_liminf_le fun n => (hA n).lintegral_prod_left'
      _ = liminf (fun n => ∫⁻ ω, Z n ω ∂P) atTop := by
          congr 1
          funext n
          exact (lintegral_lintegral_swap (hA n).aemeasurable).symm
  have hlt : A * d + A * d < A * c := by
    rw [← mul_add, ENNReal.add_halves, mul_comm A, mul_comm A]
    exact ENNReal.mul_lt_mul_left hA0 hAt (ENNReal.half_lt_self hc0 hct)
  have hev := eventually_lt_of_lt_liminf (hlt.trans_le hlim)
  obtain ⟨n, hn, hMn⟩ := (hev.and hM).exists
  -- the Paley–Zygmund-type bound
  set p := P {ω | A * d < Z n ω}
  have hPZ := lintegral_le_add_mul_measure_lt (P := P) (hZm n) (A * d)
  have hsq : (∫⁻ ω, Z n ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) ≤ A := by
    refine (ENNReal.rpow_le_rpow (hZ2 n) (by norm_num)).trans_eq ?_
    rw [← ENNReal.rpow_mul]
    norm_num
  have h1 : A * d < A * p ^ (1 / 2 : ℝ) := by
    have := hn.trans_le (hPZ.trans (add_le_add le_rfl (mul_le_mul' hsq le_rfl)))
    exact (ENNReal.add_lt_add_iff_left (ENNReal.mul_ne_top hAt hdt)).1 this
  have h2 : d < p ^ (1 / 2 : ℝ) :=
    lt_of_not_ge fun h => absurd h1 (not_lt.2 (mul_le_mul' le_rfl h))
  have h3 : d ^ (2 : ℝ) < p := by
    have := ENNReal.rpow_lt_rpow h2 (by norm_num : (0 : ℝ) < 2)
    rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at this
  have h4 : p ≤ ENNReal.ofReal (cr ^ 2 / 32) := by
    refine (measure_mono fun ω (hω : A * d < Z n ω) => ?_).trans hMn
    exact hMA.trans (hω.trans_le (hZζ n ω))
  have h5 : ENNReal.ofReal (cr ^ 2 / 32) < d ^ (2 : ℝ) := by
    rw [hd, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by nlinarith)
  exact absurd (h5.trans (h3.trans_le h4)) (lt_irrefl _)

end Necessity

/-! ### Convergence of the second moment of `√n ‖F_n − F‖₁` -/

section SecondMoment

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}

/-- **Convergence of the second moment of `√n ‖F_n − F‖₁`**, with the limit given explicitly:
if `∫ σ < ∞`, `σ = √(F(1 − F))`, then `E (√n ∫ |F_n − F|)² → ∬ E|G_s G_t| ds dt < ∞`, where
`(G_s, G_t)` is centred Gaussian with the covariance matrix of `(1{X ≤ s}, 1{X ≤ t})`.

By Tonelli's theorem `E ζ_n² = ∬ E|𝔾ₙ(s)| |𝔾ₙ(t)| ds dt` (`lintegral_sq_eq_lintegral_prod`);
each integrand converges (`tendsto_lintegral_cdfProc_mul`) and is bounded by `σ(s) σ(t)`
(`lintegral_cdfProc_mul_le`), which is integrable on `ℝ²`; dominated convergence concludes. -/
theorem tendsto_lintegral_sq (hX : IIDSample μ P X) (h21 : ∫⁻ t, cdfSd μ t < ⊤) :
    Tendsto (fun n : ℕ => ∫⁻ ω, (ENNReal.ofReal √(n : ℝ) *
        ∫⁻ t, ‖empCdf (fun i => X i ω) n t - cdf μ t‖ₑ) ^ 2 ∂P) atTop
        (𝓝 (∫⁻ z : ℝ × ℝ, gaussLimit P X z.1 z.2 ∂(volume.prod volume))) ∧
      ∫⁻ z : ℝ × ℝ, gaussLimit P X z.1 z.2 ∂(volume.prod volume) < ⊤ := by
  have hσm := measurable_cdfSd μ
  have hfin : ∫⁻ z : ℝ × ℝ, cdfSd μ z.1 * cdfSd μ z.2 ∂(volume.prod volume) ≠ ⊤ := by
    rw [lintegral_prod_mul hσm.aemeasurable hσm.aemeasurable]
    exact ENNReal.mul_ne_top h21.ne h21.ne
  have hdct := tendsto_lintegral_of_dominated_convergence _
    (fun n => (measurable_cdfProc_mul hX.measurable n).lintegral_prod_left')
    (fun n => Eventually.of_forall fun z => lintegral_cdfProc_mul_le hX n z.1 z.2)
    hfin (Eventually.of_forall fun z => tendsto_lintegral_cdfProc_mul hX z.1 z.2)
  refine ⟨?_, ?_⟩
  · simp_rw [sqrt_mul_lintegral_eq volume,
      lintegral_sq_eq_lintegral_prod hX.measurable (volume : Measure ℝ)]
    exact hdct
  · refine lt_of_le_of_lt (lintegral_mono fun z => ?_) (lt_top_iff_ne_top.2 hfin)
    exact le_of_tendsto' (tendsto_lintegral_cdfProc_mul hX z.1 z.2)
      fun n => lintegral_cdfProc_mul_le hX n z.1 z.2

end SecondMoment

end L1Distance

/-- **Stochastic boundedness of `√n ‖F_n − F‖₁` forces (2.1)**: del Barrio, Giné and Matrán
(1999), *Ann. Probab.* 27, Theorem 2.1, p. 1014, part (b), the "only if" direction (proof
pp. 1015–1017). No moment condition is assumed. The conclusion is (2.1),
`∫ √(F(1 − F)) < ∞`, which the source notes (p. 1014) is equivalent to its `Λ_{2,1}(X) < ∞`.

Proof (`L1Distance.lintegral_cdfSd_lt_top_of_stochBounded`): Fatou's lemma and the central limit
theorem at each `t` replace the source's binomial bounds (2.11)–(2.12); a second-moment bound
and the Paley–Zygmund argument on bounded intervals replace the uniform first-moment bound
(2.10), so no maximal inequality is used. -/
theorem l1DistTightNecessity : L1DistTightNecessity := by
  intro μ _ Ω _ P _ X hX hsb
  exact L1Distance.lintegral_cdfSd_lt_top_of_stochBounded hX hsb

/-- **Convergence of the second moment of `√n ‖F_n − F‖₁`**: del Barrio, Giné and Matrán
(1999), *Ann. Probab.* 27, Theorem 2.4(a), p. 1025, display (2.33), with `p = r = 2`, under
(2.1) alone. The limit is `∬ E|G_s G_t| ds dt < ∞` (`L1Distance.tendsto_lintegral_sq`).

Deviation: the source derives Theorem 2.4(a) from its Theorem 2.1(a) and de Acosta and Giné
(1979), Theorem 5.1. Here Tonelli's theorem writes `E ζ_n² = ∬ E|𝔾ₙ(s)| |𝔾ₙ(t)| ds dt`; each
integrand converges by the bivariate central limit theorem with van der Vaart and Wellner
(2023), Theorem 1.11.3 (ii), p. 68, and is dominated, by Cauchy–Schwarz, by
`√(F(s)(1 − F(s))) √(F(t)(1 − F(t)))`, integrable under (2.1); dominated convergence
concludes. -/
theorem l1DistSecondMoment : L1DistSecondMoment := by
  intro μ _ Ω _ P _ X hX h21
  obtain ⟨hlim, hfin⟩ := L1Distance.tendsto_lintegral_sq hX h21
  exact ⟨_, hfin, hlim⟩

end QuantileProcess.Core
