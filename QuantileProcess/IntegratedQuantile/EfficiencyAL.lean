/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.EfficiencyLAN
import QuantileProcess.Core.Contiguity.LeCamThird

/-!
# Asymptotically linear estimators: derivative, Gaussian limit and regularity

Let `B` be a separable Banach space, `ψ : ℝ → B` Borel with `E‖ψ(X₁)‖² < ∞` and Bochner mean `0`,
and assume (i) `√n (T_n - θ(P)) = n^{-1/2} ∑_i ψ(X_i) + o_P(1)` under `Pⁿ`,
(ii) `n^{-1/2} ∑_i ψ(X_i) ⇝ V`, (iii) `(θ(P_{t,h}) - θ(P))/t → P[hψ]` as `t → 0` for every `h ∈ 𝓗`. Then:
* `θ` is differentiable along bounded tilts with `θ̇(h) = P[hψ]` (`asympLin_diffAlongTilts`);
* `V` is centered Gaussian with `b* V ~ N(0, P(b*ψ)²)`, and `‖θ̇* b*‖² = P(b*ψ)²`
  (`asympLin_adjNormSq`);
* `T_n` is regular with limit `𝓛(V)` (`asympLin_regular`).

Together these say that `T_n` is efficient (`asympLin_regular_efficient`, `EfficiencyWAL`). Le
Cam's third lemma enters through its proof `leCamThird`.

Proof. The derivative: `‖P[hψ]‖ ≤ (E‖ψ‖²)^{1/2} ‖h‖` and `b* P[hψ] = P[h b*ψ]`.
`‖θ̇* b*‖² = sup_h P[h b*ψ]²/Ph² = P(b*ψ)²` (Cauchy–Schwarz, and truncations of `b*ψ` for the
supremum). Joint convergence of `(S_n, Δ_n)`, `Δ_n = n^{-1/2} ∑ h(X_i)`: the pair is tight (each
coordinate converges in distribution), and every limit point is the centered Gaussian pair with
the covariances of `(b*ψ, h)`, by the scalar central limit theorem for `b* S_n + c Δ_n` and the
uniqueness of laws with given characteristic functionals (mathlib's Prokhorov theorem and
`charFunDual`). Regularity: with local asymptotic normality and Slutsky's lemma, `leCamThird` gives the law
`E 1_D(V) e^{Δ - Ph²/2}` of `√n (T_n - θ(P))` under `P_{n,h}ⁿ`, which is the law of `V + P[hψ]`
(compare characteristic functionals); (iii) and Slutsky's lemma conclude. Efficiency: the limit
has the marginals `N(0, P(b*ψ)²) = N(0, ‖θ̇* b*‖²)`.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core QuantileProcess.External
open scoped ENNReal

/-! ### General probability lemmas -/

/-- Replace a limit variable by its law. -/
theorem asympLin_tendstoInDistribution_id {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {Ω' : Type*} [MeasurableSpace Ω']
    {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {X : ∀ i, Ω i → E} {l : Filter ι} {Z : Ω' → E}
    {ν : Measure E} [IsProbabilityMeasure ν] (hν : μ'.map Z = ν)
    (h : TendstoInDistribution X l Z μ μ') : TendstoInDistribution X l id μ ν := by
  refine ⟨h.forall_aemeasurable, aemeasurable_id, ?_⟩
  have e : (⟨ν.map id, inferInstance⟩ : ProbabilityMeasure E) = ⟨μ'.map Z, inferInstance⟩ :=
    Subtype.ext (by simp [hν])
  rw [e]
  exact h.tendsto

/-- Cauchy–Schwarz for real `L²` functions, via the discriminant. -/
theorem asympLin_sq_integral_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  have hfg : Integrable (fun x => f x * g x) μ := hf.integrable_mul hg
  have hf2 := hf.integrable_sq
  have hg2 := hg.integrable_sq
  have key : ∀ t : ℝ, 0 ≤ (∫ x, f x ^ 2 ∂μ) * (t * t) + (2 * ∫ x, f x * g x ∂μ) * t +
      ∫ x, g x ^ 2 ∂μ := by
    intro t
    have e : ∀ x, (t * f x + g x) ^ 2 = (t * t) * f x ^ 2 + (2 * t) * (f x * g x) + g x ^ 2 :=
      fun x => by ring
    have : ∫ x, (t * f x + g x) ^ 2 ∂μ = (∫ x, f x ^ 2 ∂μ) * (t * t) +
        (2 * ∫ x, f x * g x ∂μ) * t + ∫ x, g x ^ 2 ∂μ := by
      simp_rw [e]
      have i1 : Integrable (fun x => t * t * f x ^ 2) μ := hf2.const_mul _
      have i2 : Integrable (fun x => 2 * t * (f x * g x)) μ := hfg.const_mul _
      have i3 : Integrable (fun x => t * t * f x ^ 2 + 2 * t * (f x * g x)) μ := i1.add i2
      rw [integral_add i3 hg2, integral_add i1 i2, integral_const_mul, integral_const_mul]
      ring
    rw [← this]
    exact integral_nonneg fun x => sq_nonneg _
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith

/-- The scalar central limit theorem for samples. -/
theorem asympLin_clt_sample {P : Measure ℝ} [IsProbabilityMeasure P] (g : ℝ → ℝ) (hgm : Measurable g)
    (hg2 : MemLp g 2 P) (hg0 : ∫ x, g x ∂P = 0) :
    TendstoInDistribution (fun (n : ℕ) (x : Fin n → ℝ) => (√(n : ℝ))⁻¹ * ∑ i, g (x i)) atTop id
      (fun n => sampleLaw P n) (gaussianReal 0 (∫ x, g x ^ 2 ∂P).toNNReal) := by
  obtain ⟨hmeas, hind, hid, -⟩ := iidSample_canonP P
  set X : ℕ → (ℕ → ℝ) → ℝ := fun k ω => g (ω k) with hXdef
  have hmap0 : (canonP P).map (fun ω : ℕ → ℝ => ω 0) = P := map_coord_canonP P 0
  have hint : ∀ f : ℝ → ℝ, Measurable f → ∫ ω, f (ω 0) ∂(canonP P) = ∫ x, f x ∂P := by
    intro f hf
    have := integral_map (μ := canonP P) (hmeas 0).aemeasurable hf.aestronglyMeasurable
    rw [hmap0] at this
    exact this.symm
  have hX0 : MemLp (X 0) 2 (canonP P) := by
    have : MemLp g 2 ((canonP P).map (fun ω : ℕ → ℝ => ω 0)) := by rw [hmap0]; exact hg2
    exact this.comp_of_map (hmeas 0).aemeasurable
  have hE0 : ∫ ω, X 0 ω ∂(canonP P) = 0 := by rw [hint g hgm]; exact hg0
  have hvar : Var[X 0; canonP P] = ∫ x, g x ^ 2 ∂P := by
    rw [variance_of_integral_eq_zero (X := X 0) (hgm.comp (hmeas 0)).aemeasurable hE0]
    exact hint (fun y => g y ^ 2) (hgm.pow_const 2)
  have hindX : iIndepFun X (canonP P) := hind.comp (fun _ => g) (fun _ => hgm)
  have hidX : ∀ i, IdentDistrib (X i) (X 0) (canonP P) (canonP P) := fun i => (hid i).comp hgm
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub (P := canonP P) (Y := id)
    (P' := gaussianReal 0 (Var[X 0; canonP P]).toNNReal) HasLaw.id hX0 hindX hidX
  rw [hvar] at hclt
  have hΦ : ∀ n, Measurable (fun (x : Fin n → ℝ) => (√(n : ℝ))⁻¹ * ∑ i, g (x i)) := by
    intro n
    exact (Finset.measurable_sum _ fun i _ => hgm.comp (measurable_pi_apply i)).const_mul _
  refine (tendstoInDistribution_canon_iff P _ hΦ _).mp ?_
  convert hclt using 2 with n
  funext ω
  rw [hE0, mul_zero, sub_zero]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun k => g (ω k)) n

section Bivariate

open Complex

/-! ### The bivariate normal computation -/

theorem asympLin_integral_cexp_gauss (z : ℂ) :
    ∫ x, cexp (z * x) ∂(gaussianReal 0 1) = cexp (z ^ 2 / 2) := by
  have := complexMGF_id_gaussianReal (μ := 0) (v := 1) z
  simpa [complexMGF] using this

theorem asympLin_integral_cexp_gauss2 (z w : ℂ) :
    ∫ p : ℝ × ℝ, cexp (z * p.1 + w * p.2) ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      cexp ((z ^ 2 + w ^ 2) / 2) := by
  simp_rw [Complex.exp_add]
  rw [integral_prod_mul (fun x : ℝ => cexp (z * x)) (fun y : ℝ => cexp (w * y)),
    asympLin_integral_cexp_gauss, asympLin_integral_cexp_gauss, ← Complex.exp_add]
  ring_nf

theorem asympLin_dual_prod_real (L : StrongDual ℝ (ℝ × ℝ)) (p : ℝ × ℝ) :
    L p = L (1, 0) * p.1 + L (0, 1) * p.2 := by
  have : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [this]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- The bivariate normal computation `E e^{iX + Y}`. -/
theorem asympLin_integral_cexp_bivar (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν] (v c s : ℝ)
    (hv : 0 ≤ v) (hs : 0 ≤ s) (hcs : c ^ 2 ≤ v * s)
    (hν : ∀ u w : ℝ, ν.map (fun p => u * p.1 + w * p.2) =
      gaussianReal 0 (u ^ 2 * v + 2 * u * w * c + w ^ 2 * s).toNNReal) :
    ∫ p, cexp (p.1 * I + p.2) ∂ν = cexp (c * I - v / 2 + s / 2) := by
  set a := √v with ha
  set d := c / √v with hd
  have hd2 : d ^ 2 ≤ s := by
    rcases hv.lt_or_eq with hv' | hv'
    · rw [hd, div_pow, Real.sq_sqrt hv, div_le_iff₀ hv']
      linarith
    · simp [hd, ← hv', hs]
  set e := √(s - d ^ 2) with he
  have ha2 : a ^ 2 = v := Real.sq_sqrt hv
  have had : a * d = c := by
    rcases hv.lt_or_eq with hv' | hv'
    · rw [ha, hd]
      field_simp
    · have : c = 0 := by nlinarith
      simp [ha, hd, ← hv', this]
  have he2 : e ^ 2 = s - d ^ 2 := Real.sq_sqrt (by linarith)
  have hs' : s = d ^ 2 + e ^ 2 := by linarith
  set γ2 := (gaussianReal 0 1).prod (gaussianReal 0 1) with hγ2
  set A : ℝ × ℝ → ℝ × ℝ := fun z => (a * z.1, d * z.1 + e * z.2) with hA
  have hAm : Measurable A := by fun_prop
  have hνeq : ν = γ2.map A := by
    apply Measure.ext_of_charFunDual
    funext L
    set u := L (1, 0)
    set w := L (0, 1)
    have hσ : u ^ 2 * v + 2 * u * w * c + w ^ 2 * s = (u * a + w * d) ^ 2 + (w * e) ^ 2 := by
      rw [← ha2, ← had, hs']
      ring
    have hmapL : ν.map L = ν.map (fun p => u * p.1 + w * p.2) := by
      congr 1
      funext p
      exact asympLin_dual_prod_real L p
    rw [charFunDual_eq_charFun_map_one, hmapL, hν, charFun_gaussianReal, charFunDual_apply,
      integral_map hAm.aemeasurable (by fun_prop)]
    have hint : ∀ z : ℝ × ℝ, cexp (L (A z) * I) =
        cexp (((u * a + w * d : ℝ) * I) * z.1 + ((w * e : ℝ) * I) * z.2) := by
      intro z
      rw [asympLin_dual_prod_real L]
      congr 1
      simp only [hA]
      push_cast
      ring
    simp_rw [hint]
    rw [asympLin_integral_cexp_gauss2]
    congr 1
    rw [hσ, Real.coe_toNNReal _ (by positivity)]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hνeq, integral_map hAm.aemeasurable (by fun_prop)]
  have hint : ∀ z : ℝ × ℝ, cexp ((A z).1 * I + (A z).2) =
      cexp ((a * I + d) * z.1 + (e : ℂ) * z.2) := by
    intro z
    congr 1
    simp only [hA]
    push_cast
    ring
  simp_rw [hint]
  rw [asympLin_integral_cexp_gauss2]
  congr 1
  rw [← ha2, ← had, hs']
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

end Bivariate

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]

section Psi

variable {P : Measure ℝ} [IsProbabilityMeasure P] {ψ : ℝ → B}

/-! ### The derivative and `‖θ̇* b*‖²` -/

omit [CompleteSpace B] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B] in
theorem asympLin_integrable_smul (hψ2 : MemLp ψ 2 P) {h : ℝ → ℝ} (hh : BddScore P h) :
    Integrable (fun x => h x • ψ x) P := by
  obtain ⟨C, hC⟩ := hh.2.1
  exact (hψ2.integrable one_le_two).bdd_smul C hh.1.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hC x)

omit [CompleteSpace B] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B] in
/-- The derivative `θ̇ h = P[hψ]`. -/
theorem asympLin_diffAlongTilts (θ : Measure ℝ → B) (hψ2 : MemLp ψ 2 P)
    (hiii : ∀ h, BddScore P h → Tendsto (fun t : ℝ => t⁻¹ • (θ (tilt P h t) - θ P))
      (𝓝[≠] 0) (𝓝 (∫ x, h x • ψ x ∂P))) :
    DiffAlongTilts P θ (fun h => ∫ x, h x • ψ x ∂P) := by
  refine ⟨fun h g hh hg => ?_, fun c h hh => ?_, ⟨√(∫ x, ‖ψ x‖ ^ 2 ∂P), fun h hh => ?_⟩, hiii⟩
  · simp only [Pi.add_apply, add_smul]
    exact integral_add (asympLin_integrable_smul hψ2 hh) (asympLin_integrable_smul hψ2 hg)
  · simp only [Pi.smul_apply, smul_eq_mul, mul_smul]
    exact integral_smul c _
  · have hcs := asympLin_sq_integral_mul_le (hh.memLp 2).norm hψ2.norm
    have e1 : ∫ x, ‖h x‖ ^ 2 ∂P = ∫ x, h x ^ 2 ∂P := by
      congr 1; funext x; rw [Real.norm_eq_abs, sq_abs]
    rw [e1] at hcs
    calc ‖∫ x, h x • ψ x ∂P‖ ≤ ∫ x, ‖h x‖ * ‖ψ x‖ ∂P := by
          refine (norm_integral_le_integral_norm _).trans_eq ?_
          simp [norm_smul]
      _ ≤ |∫ x, ‖h x‖ * ‖ψ x‖ ∂P| := le_abs_self _
      _ ≤ √((∫ x, h x ^ 2 ∂P) * ∫ x, ‖ψ x‖ ^ 2 ∂P) := Real.abs_le_sqrt hcs
      _ = √(∫ x, ‖ψ x‖ ^ 2 ∂P) * √(∫ x, h x ^ 2 ∂P) := by
          rw [Real.sqrt_mul (integral_nonneg fun x => sq_nonneg _), mul_comm]

omit [CompleteSpace B] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
  [IsProbabilityMeasure P] in
/-- Small positive `t` give a tilt: `0 < t` and `|t| ‖h‖_∞ < 1` eventually as `t ↓ 0`. -/
theorem eventually_tilt_small {h : ℝ → ℝ} (hh : BddScore P h) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ |t| * supNorm h < 1 := by
  have hS0 := supNorm_nonneg hh
  have hS1 : 0 < supNorm h + 1 := by linarith
  filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hS1)] with t ht
  refine ⟨ht.1, ?_⟩
  rw [abs_of_pos ht.1]
  have h1 := mul_lt_mul_of_pos_right ht.2 hS1
  rw [inv_mul_cancel₀ hS1.ne'] at h1
  nlinarith [ht.1]

omit [CompleteSpace B] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
  [IsProbabilityMeasure P] in
/-- Small nonzero `t` give a tilt: `t ≠ 0` and `|t| ‖h‖_∞ < 1` eventually as `t → 0`. -/
theorem eventually_tilt_ne {h : ℝ → ℝ} (hh : BddScore P h) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 ∧ |t| * supNorm h < 1 := by
  have hS0 := supNorm_nonneg hh
  have hS1 : 0 < supNorm h + 1 := by linarith
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.2 (inv_pos.2 hS1))
    (inv_pos.2 hS1)), self_mem_nhdsWithin] with t ht ht0
  refine ⟨ht0, ?_⟩
  have ha : |t| < (supNorm h + 1)⁻¹ := abs_lt.2 ⟨ht.1, ht.2⟩
  have h1 := mul_lt_mul_of_pos_right ha hS1
  rw [inv_mul_cancel₀ hS1.ne'] at h1
  nlinarith [abs_nonneg t]

/-- **The quotient rule along a path**: if `(a_t - a₀)/t → c` and `(v_t - v₀)/t → D` as `t → 0`,
with `a₀ ≠ 0`, then `(v_t/a_t - v₀/a₀)/t → (D - (c/a₀) v₀)/a₀`. -/
theorem tendsto_inv_smul_quotient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ → ℝ} {v : ℝ → E} {a₀ c : ℝ} {v₀ D : E} (ha₀ : a₀ ≠ 0)
    (ha : Tendsto (fun t : ℝ => t⁻¹ * (a t - a₀)) (𝓝[≠] 0) (𝓝 c))
    (hv : Tendsto (fun t : ℝ => t⁻¹ • (v t - v₀)) (𝓝[≠] 0) (𝓝 D)) :
    Tendsto (fun t : ℝ => t⁻¹ • ((a t)⁻¹ • v t - a₀⁻¹ • v₀)) (𝓝[≠] 0)
      (𝓝 (a₀⁻¹ • (D - (c * a₀⁻¹) • v₀))) := by
  have hs : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) :=
    (tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds
  have ha' : Tendsto a (𝓝[≠] 0) (𝓝 a₀) := by
    have h1 : Tendsto (fun t : ℝ => a₀ + t * (t⁻¹ * (a t - a₀))) (𝓝[≠] 0)
        (𝓝 (a₀ + 0 * c)) := tendsto_const_nhds.add (hs.mul ha)
    rw [zero_mul, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    rw [← mul_assoc, mul_inv_cancel₀ ht, one_mul]
    ring
  have hinv := ha'.inv₀ ha₀
  have hlim : Tendsto (fun t : ℝ => (a t)⁻¹ • (t⁻¹ • (v t - v₀)) -
      ((t⁻¹ * (a t - a₀)) * (a t)⁻¹ * a₀⁻¹) • v₀) (𝓝[≠] 0)
      (𝓝 (a₀⁻¹ • D - (c * a₀⁻¹ * a₀⁻¹) • v₀)) :=
    (hinv.smul hv).sub (((ha.mul hinv).mul_const a₀⁻¹).smul_const v₀)
  have e : a₀⁻¹ • (D - (c * a₀⁻¹) • v₀) = a₀⁻¹ • D - (c * a₀⁻¹ * a₀⁻¹) • v₀ := by
    rw [smul_sub, smul_smul]
    congr 2
    ring
  rw [e]
  refine hlim.congr' ?_
  filter_upwards [ha'.eventually_ne ha₀] with t hn
  have key : -((t⁻¹ * (a t - a₀)) * (a t)⁻¹ * a₀⁻¹) = t⁻¹ * ((a t)⁻¹ - a₀⁻¹) := by
    rw [inv_sub_inv hn ha₀, div_eq_mul_inv, mul_inv]
    ring
  linear_combination (norm := module) key • v₀

omit [CompleteSpace B] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
  [IsProbabilityMeasure P] in
/-- A remainder of order `t²` gives the derivative along the tilt path as `t ↓ 0`. -/
theorem tendsto_tilt_of_sq_bound {θ : Measure ℝ → B} {h : ℝ → ℝ} (hh : BddScore P h) {D : B}
    {C : ℝ} (hb : ∀ t, 0 < t → t * supNorm h < 1 → ‖θ (tilt P h t) - θ P - t • D‖ ≤ C * t ^ 2) :
    Tendsto (fun t : ℝ => t⁻¹ • (θ (tilt P h t) - θ P)) (𝓝[>] 0) (𝓝 D) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun t : ℝ => C * t) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => C * t) (𝓝 0) (𝓝 (C * 0)) := tendsto_id.const_mul _
    rw [mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_tilt_small hh] with t ⟨ht0, ht⟩
  rw [abs_of_pos ht0] at ht
  have he : t⁻¹ • (θ (tilt P h t) - θ P) - D = t⁻¹ • (θ (tilt P h t) - θ P - t • D) := by
    rw [smul_sub t⁻¹ _ (t • D), smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0)]
  calc t⁻¹ * ‖θ (tilt P h t) - θ P - t • D‖ ≤ t⁻¹ * (C * t ^ 2) :=
        mul_le_mul_of_nonneg_left (hb t ht0 ht) (inv_nonneg.mpr ht0.le)
    _ = C * t := by field_simp

omit [CompleteSpace B] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
  [IsProbabilityMeasure P] in
/-- A derivative `P[hψ]` along the tilt paths as `t ↓ 0`, for every `h ∈ 𝓗`, is one as `t → 0`. -/
theorem tendsto_tilt_of_pos {θ : Measure ℝ → B}
    (hpos : ∀ h, BddScore P h → Tendsto (fun t : ℝ => t⁻¹ • (θ (tilt P h t) - θ P))
      (𝓝[>] 0) (𝓝 (∫ x, h x • ψ x ∂P))) {h : ℝ → ℝ} (hh : BddScore P h) :
    Tendsto (fun t : ℝ => t⁻¹ • (θ (tilt P h t) - θ P)) (𝓝[≠] 0) (𝓝 (∫ x, h x • ψ x ∂P)) :=
  tendsto_tiltPaths_of_pos (θdot := fun g => ∫ x, g x • ψ x ∂P)
    (fun g _ => by simp only [Pi.smul_apply, smul_eq_mul, neg_one_mul, neg_smul, integral_neg,
      one_smul])
    hpos hh

omit [SecondCountableTopology B] in
/-- `‖θ̇* b*‖² = P(b*ψ)²`. -/
theorem asympLin_adjNormSq (hψm : Measurable ψ) (hψ2 : MemLp ψ 2 P) (hψ0 : ∫ x, ψ x ∂P = 0)
    (b : StrongDual ℝ B) :
    adjNormSq P (fun h => ∫ x, h x • ψ x ∂P) b = ∫ x, b (ψ x) ^ 2 ∂P := by
  set g : ℝ → ℝ := fun x => b (ψ x) with hgdef
  have hgm : Measurable g := b.continuous.measurable.comp hψm
  have hg2 : MemLp g 2 P := b.comp_memLp' hψ2
  have hg0 : ∫ x, g x ∂P = 0 := by
    rw [hgdef, b.integral_comp_comm (hψ2.integrable one_le_two), hψ0, map_zero]
  have hbk : ∀ h, BddScore P h → b (∫ x, h x • ψ x ∂P) = ∫ x, h x * g x ∂P := by
    intro h hh
    rw [← b.integral_comp_comm (asympLin_integrable_smul hψ2 hh)]
    simp [g]
  change (⨆ h : {h : ℝ → ℝ // BddScore P h ∧ 0 < ∫ x, h x ^ 2 ∂P},
    b (∫ x, h.1 x • ψ x ∂P) ^ 2 / ∫ x, h.1 x ^ 2 ∂P) = ∫ x, g x ^ 2 ∂P
  have hterm_le : ∀ h : {h : ℝ → ℝ // BddScore P h ∧ 0 < ∫ x, h x ^ 2 ∂P},
      b (∫ x, h.1 x • ψ x ∂P) ^ 2 / ∫ x, h.1 x ^ 2 ∂P ≤ ∫ x, g x ^ 2 ∂P := by
    rintro ⟨h, hh, hpos⟩
    rw [hbk h hh, div_le_iff₀ hpos]
    have := asympLin_sq_integral_mul_le (hh.memLp 2) hg2
    linarith
  have hterm_nonneg : ∀ h : {h : ℝ → ℝ // BddScore P h ∧ 0 < ∫ x, h x ^ 2 ∂P},
      0 ≤ b (∫ x, h.1 x • ψ x ∂P) ^ 2 / ∫ x, h.1 x ^ 2 ∂P :=
    fun h => div_nonneg (sq_nonneg _) h.2.2.le
  have hbdd : BddAbove (range fun h : {h : ℝ → ℝ // BddScore P h ∧ 0 < ∫ x, h x ^ 2 ∂P} =>
      b (∫ x, h.1 x • ψ x ∂P) ^ 2 / ∫ x, h.1 x ^ 2 ∂P) :=
    ⟨_, by rintro _ ⟨h, rfl⟩; exact hterm_le h⟩
  apply le_antisymm
  · rcases isEmpty_or_nonempty {h : ℝ → ℝ // BddScore P h ∧ 0 < ∫ x, h x ^ 2 ∂P} with hE | hE
    · rw [Real.iSup_of_isEmpty]
      exact integral_nonneg fun x => sq_nonneg _
    · exact ciSup_le hterm_le
  · set S : ℕ → Set ℝ := fun M => {x | |g x| ≤ M} with hSdef
    have hSm : ∀ M, MeasurableSet (S M) := fun M =>
      measurableSet_le (f := fun x => |g x|) (by fun_prop) measurable_const
    have hmono : Monotone S := fun M M' hMM' x hx =>
      show |g x| ≤ (M' : ℝ) from le_trans hx (by exact_mod_cast hMM')
    have hU : ⋃ M, S M = univ :=
      eq_univ_of_forall fun x => mem_iUnion.2 ⟨⌈|g x|⌉₊, show |g x| ≤ _ from Nat.le_ceil _⟩
    have hlim : Tendsto (fun M => ∫ x in S M, g x ^ 2 ∂P) atTop (𝓝 (∫ x, g x ^ 2 ∂P)) := by
      have := tendsto_setIntegral_of_monotone hSm hmono hg2.integrable_sq.integrableOn
      rwa [hU, Measure.restrict_univ] at this
    refine le_of_tendsto' hlim fun M => ?_
    set a := ∫ x in S M, g x ^ 2 ∂P with ha
    have ha0 : 0 ≤ a := setIntegral_nonneg (hSm M) fun x _ => sq_nonneg _
    rcases ha0.lt_or_eq with hapos | ha0'
    swap
    · rw [← ha0']
      exact Real.iSup_nonneg hterm_nonneg
    set f : ℝ → ℝ := (S M).indicator g with hfdef
    have hfm : Measurable f := hgm.indicator (hSm M)
    have hfb : ∀ x, |f x| ≤ M := by
      intro x
      by_cases hx : x ∈ S M
      · rw [hfdef, indicator_of_mem hx]; exact hx
      · rw [hfdef, indicator_of_notMem hx, abs_zero]; exact Nat.cast_nonneg M
    have hf2 : MemLp f 2 P := MemLp.of_bound hfm.aestronglyMeasurable M
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hfb x)
    have hfi : Integrable f P := hf2.integrable one_le_two
    set c := ∫ x, f x ∂P with hc
    set hM : ℝ → ℝ := fun x => f x - c with hMdef
    have hMs : BddScore P hM := by
      refine ⟨hfm.sub_const _, ⟨M + |c|, fun x => ?_⟩, ?_⟩
      · exact (abs_sub _ _).trans (add_le_add (hfb x) le_rfl)
      · rw [hMdef, integral_sub hfi (integrable_const c)]
        simp [hc]
    have hfg : ∀ x, f x * g x = (S M).indicator (fun y => g y ^ 2) x := by
      intro x
      by_cases hx : x ∈ S M
      · rw [hfdef, indicator_of_mem hx, indicator_of_mem hx, sq]
      · rw [hfdef, indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
    have hff : ∀ x, f x ^ 2 = (S M).indicator (fun y => g y ^ 2) x := by
      intro x
      rw [← hfg x, hfdef]
      by_cases hx : x ∈ S M
      · rw [indicator_of_mem hx, sq]
      · rw [indicator_of_notMem hx]; ring
    have hcov : ∫ x, hM x * g x ∂P = a := by
      have e : ∀ x, hM x * g x = f x * g x - c * g x := fun x => by rw [hMdef]; ring
      simp_rw [e]
      have i1 : Integrable (fun x => f x * g x) P := hf2.integrable_mul hg2
      have i2 : Integrable (fun x => c * g x) P := (hg2.integrable one_le_two).const_mul c
      rw [integral_sub i1 i2,
        integral_const_mul, hg0, mul_zero, sub_zero]
      simp_rw [hfg]
      rw [integral_indicator (hSm M)]
    have hvar : ∫ x, hM x ^ 2 ∂P ≤ a := by
      have h1 : ∫ x, hM x ^ 2 ∂P = Var[f; P] := by
        rw [variance_eq_integral hfm.aemeasurable]
      rw [h1, variance_eq_sub hf2]
      have h2 : P[f ^ 2] = a := by
        change ∫ x, f x ^ 2 ∂P = a
        simp_rw [hff]
        rw [integral_indicator (hSm M)]
      rw [h2]
      nlinarith [sq_nonneg (P[f])]
    have hMpos : 0 < ∫ x, hM x ^ 2 ∂P := by
      have h0 : 0 ≤ ∫ x, hM x ^ 2 ∂P := integral_nonneg fun x => sq_nonneg (hM x)
      rcases h0.lt_or_eq with h | h
      · exact h
      · have := asympLin_sq_integral_mul_le (hMs.memLp 2) hg2
        rw [hcov, ← h, zero_mul] at this
        nlinarith
    refine le_trans ?_ (le_ciSup hbdd ⟨hM, hMs, hMpos⟩)
    change a ≤ b (∫ x, hM x • ψ x ∂P) ^ 2 / ∫ x, hM x ^ 2 ∂P
    rw [hbk hM hMs, hcov]
    calc a = a ^ 2 / a := by field_simp
      _ ≤ a ^ 2 / ∫ x, hM x ^ 2 ∂P := div_le_div_of_nonneg_left (sq_nonneg _) hMpos hvar


/-! ### Joint convergence and regularity -/

omit [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B] in
theorem asympLin_dual_integral_smul (hψ2 : MemLp ψ 2 P) {h : ℝ → ℝ} (hh : BddScore P h)
    (b : StrongDual ℝ B) : b (∫ x, h x • ψ x ∂P) = ∫ x, h x * b (ψ x) ∂P := by
  rw [← b.integral_comp_comm (asympLin_integrable_smul hψ2 hh)]
  simp

omit [SecondCountableTopology B] in
/-- The marginals of `V`. -/
theorem asympLin_map_dual (hψm : Measurable ψ) (hψ2 : MemLp ψ 2 P) (hψ0 : ∫ x, ψ x ∂P = 0)
    (V : Measure B) [IsProbabilityMeasure V]
    (hii : TendstoInDistribution (fun (n : ℕ) (x : Fin n → ℝ) => (√(n : ℝ))⁻¹ • ∑ i, ψ (x i))
      atTop id (fun n => sampleLaw P n) V) (b : StrongDual ℝ B) :
    V.map b = gaussianReal 0 (∫ x, b (ψ x) ^ 2 ∂P).toNNReal := by
  have h1 := hii.continuous_comp b.continuous
  have hg0 : ∫ x, b (ψ x) ∂P = 0 := by
    rw [b.integral_comp_comm (hψ2.integrable one_le_two), hψ0, map_zero]
  have h2 := asympLin_clt_sample (P := P) (fun x => b (ψ x)) (b.continuous.measurable.comp hψm)
    (b.comp_memLp' hψ2) hg0
  have h1' : TendstoInDistribution (fun (n : ℕ) (x : Fin n → ℝ) => (√(n : ℝ))⁻¹ * ∑ i, b (ψ (x i)))
      atTop (b ∘ id) (fun n => sampleLaw P n) V := by
    convert h1 using 2 with n
    funext x
    simp [map_sum]
  have := tendstoInDistribution_unique _ h1' h2
  simpa using this

/-- Joint convergence of `(S_n, Δ_n)` to a Gaussian pair. -/
theorem asympLin_joint_clt (hψm : Measurable ψ) (hψ2 : MemLp ψ 2 P) (hψ0 : ∫ x, ψ x ∂P = 0)
    (V : Measure B) [IsProbabilityMeasure V]
    (hii : TendstoInDistribution (fun (n : ℕ) (x : Fin n → ℝ) => (√(n : ℝ))⁻¹ • ∑ i, ψ (x i))
      atTop id (fun n => sampleLaw P n) V) {h : ℝ → ℝ} (hh : BddScore P h) :
    ∃ μ₀ : Measure (B × ℝ), ∃ _ : IsProbabilityMeasure μ₀,
      TendstoInDistribution (fun (n : ℕ) (x : Fin n → ℝ) =>
        (√(n : ℝ))⁻¹ • ∑ i, (ψ (x i), h (x i))) atTop id (fun n => sampleLaw P n) μ₀ ∧
      ∀ L : StrongDual ℝ (B × ℝ),
        μ₀.map L = gaussianReal 0 (∫ x, L (ψ x, h x) ^ 2 ∂P).toNNReal := by
  set W : ∀ n : ℕ, (Fin n → ℝ) → B × ℝ := fun n x => (√(n : ℝ))⁻¹ • ∑ i, (ψ (x i), h (x i))
    with hWdef
  have hWm : ∀ n, Measurable (W n) := by
    intro n
    exact (Finset.measurable_sum _ fun i _ =>
      (hψm.comp (measurable_pi_apply i)).prodMk (hh.1.comp (measurable_pi_apply i))).const_smul
      ((√(n : ℝ))⁻¹)
  set ρ : ℕ → ProbabilityMeasure (B × ℝ) := fun n => ⟨(sampleLaw P n).map (W n), inferInstance⟩
    with hρdef
  -- one-dimensional projections
  have hγ : ∀ L : StrongDual ℝ (B × ℝ), Tendsto (fun n => (ρ n).map L) atTop
      (𝓝 ⟨gaussianReal 0 (∫ x, L (ψ x, h x) ^ 2 ∂P).toNNReal, inferInstance⟩) := by
    intro L
    have hdec : ∀ y, L (ψ y, h y) = (L.comp (ContinuousLinearMap.inl ℝ B ℝ)) (ψ y) +
        (L.comp (ContinuousLinearMap.inr ℝ B ℝ)) (h y) := by
      intro y
      have : (ψ y, h y) = (ψ y, (0 : ℝ)) + ((0 : B), h y) := by simp
      rw [this, map_add]
      simp
    have hm : Measurable fun x => L (ψ x, h x) :=
      L.continuous.measurable.comp (hψm.prodMk hh.1)
    have hL2 : MemLp (fun x => L (ψ x, h x)) 2 P := by
      have := ((L.comp (ContinuousLinearMap.inl ℝ B ℝ)).comp_memLp' hψ2).add
        ((L.comp (ContinuousLinearMap.inr ℝ B ℝ)).comp_memLp' (hh.memLp 2))
      convert this using 1
      funext y
      exact hdec y
    have h0 : ∫ x, L (ψ x, h x) ∂P = 0 := by
      simp_rw [hdec]
      have i1 : Integrable (fun x => (L.comp (ContinuousLinearMap.inl ℝ B ℝ)) (ψ x)) P :=
        ((L.comp (ContinuousLinearMap.inl ℝ B ℝ)).comp_memLp' hψ2).integrable one_le_two
      have i2 : Integrable (fun x => (L.comp (ContinuousLinearMap.inr ℝ B ℝ)) (h x)) P :=
        ((L.comp (ContinuousLinearMap.inr ℝ B ℝ)).comp_memLp' (hh.memLp 2)).integrable
          one_le_two
      rw [integral_add i1 i2,
        ContinuousLinearMap.integral_comp_comm _ (hψ2.integrable one_le_two),
        ContinuousLinearMap.integral_comp_comm _ ((hh.memLp 2).integrable one_le_two), hψ0,
        hh.2.2, map_zero, map_zero, add_zero]
    have hc := asympLin_clt_sample (P := P) (fun x => L (ψ x, h x)) hm hL2 h0
    have ht := hc.tendsto
    have hfun : (fun n => (ρ n).map L) = fun n => (⟨(sampleLaw P n).map
        (fun (x : Fin n → ℝ) => (√(n : ℝ))⁻¹ * ∑ i, L (ψ (x i), h (x i))), inferInstance⟩ :
          ProbabilityMeasure ℝ) := by
      funext n
      apply ProbabilityMeasure.toMeasure_injective
      simp only [ρ]
      change ((sampleLaw P n).map (W n)).map L = _
      rw [Measure.map_map L.continuous.measurable (hWm n)]
      congr 1
      funext x
      simp [W, map_sum]
    have hlim : (⟨gaussianReal 0 (∫ x, L (ψ x, h x) ^ 2 ∂P).toNNReal, inferInstance⟩ :
        ProbabilityMeasure ℝ) = ⟨(gaussianReal 0 (∫ x, L (ψ x, h x) ^ 2 ∂P).toNNReal).map id,
          inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective (by simp)
    rw [hfun, hlim]
    exact ht
  -- tightness
  have hT : IsTightMeasureSet {((ν : ProbabilityMeasure (B × ℝ)) : Measure (B × ℝ)) |
      ν ∈ range ρ} := by
    have hS : TendstoInDistribution (fun (n : ℕ) (x : Fin n → ℝ) => (W n x).1) atTop id
        (fun n => sampleLaw P n) V := by
      convert hii using 2 with n
      funext x
      simp [W, Prod.fst_sum]
    have hD := asympLin_clt_sample (P := P) h hh.1 (hh.memLp 2) hh.2.2
    have hD' : TendstoInDistribution (fun (n : ℕ) (x : Fin n → ℝ) => (W n x).2) atTop id
        (fun n => sampleLaw P n) (gaussianReal 0 (∫ x, h x ^ 2 ∂P).toNNReal) := by
      convert hD using 2 with n
      funext x
      simp [W, Prod.snd_sum]
    have t1 := Core.isTightMeasureSet_range_of_tendsto hS.tendsto
    have t2 := Core.isTightMeasureSet_range_of_tendsto hD'.tendsto
    refine IsTightMeasureSet.prodMk (t1.subset ?_) (t2.subset ?_)
    · rintro _ ⟨_, ⟨ν, ⟨n, rfl⟩, rfl⟩, rfl⟩
      refine ⟨_, ⟨n, rfl⟩, ?_⟩
      simp only [ρ, Measure.fst]
      change (sampleLaw P n).map (fun x => (W n x).1) = ((sampleLaw P n).map (W n)).map Prod.fst
      rw [Measure.map_map measurable_fst (hWm n)]
      rfl
    · rintro _ ⟨_, ⟨ν, ⟨n, rfl⟩, rfl⟩, rfl⟩
      refine ⟨_, ⟨n, rfl⟩, ?_⟩
      simp only [ρ, Measure.snd]
      change (sampleLaw P n).map (fun x => (W n x).2) = ((sampleLaw P n).map (W n)).map Prod.snd
      rw [Measure.map_map measurable_snd (hWm n)]
      rfl
  obtain ⟨μ₀, hρ, hμ₀⟩ := Core.exists_tendsto_of_tight_of_dual ρ hT _ hγ
  refine ⟨μ₀, inferInstance, ⟨fun n => (hWm n).aemeasurable, aemeasurable_id, ?_⟩, fun L => ?_⟩
  · have e : (⟨(μ₀ : Measure (B × ℝ)).map id, inferInstance⟩ : ProbabilityMeasure (B × ℝ)) = μ₀ :=
      ProbabilityMeasure.toMeasure_injective (by simp)
    rw [e]
    exact hρ
  · have := congrArg ProbabilityMeasure.toMeasure (hμ₀ L)
    simpa using this


omit [IsProbabilityMeasure P] in
theorem asympLin_one_add_pos {h : ℝ → ℝ} (hh : BddScore P h) {n : ℕ} (hn : supNorm h ^ 2 < n)
    (y : ℝ) : 0 < 1 + (√(n : ℝ))⁻¹ * h y := by
  obtain ⟨C, hC⟩ := hh.2.1
  have hbdd : BddAbove (range fun x => |h x|) := ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩
  have hy : |h y| ≤ supNorm h := le_ciSup hbdd y
  have h0 : 0 ≤ supNorm h := (abs_nonneg _).trans hy
  have hlt : supNorm h < √(n : ℝ) := (Real.lt_sqrt h0).2 hn
  have hpos : 0 < √(n : ℝ) := h0.trans_lt hlt
  have : |(√(n : ℝ))⁻¹ * h y| < 1 := by
    rw [abs_mul, abs_inv, abs_of_pos hpos, inv_mul_lt_iff₀ hpos, mul_one]
    exact hy.trans_lt hlt
  linarith [neg_abs_le ((√(n : ℝ))⁻¹ * h y)]

/-- Regularity: `√n (T_n - θ(P_{n,h})) ⇝ V` under `P_{n,h}ⁿ`. -/
theorem asympLin_regular (θ : Measure ℝ → B) (hψm : Measurable ψ)
    (hψ2 : MemLp ψ 2 P) (hψ0 : ∫ x, ψ x ∂P = 0) (T : ∀ n, (Fin n → ℝ) → B)
    (hTm : ∀ n, Measurable (T n))
    (hi : ∀ ε > 0, Tendsto (fun n : ℕ => sampleLaw P n {x | ε ≤
      ‖√(n : ℝ) • (T n x - θ P) - (√(n : ℝ))⁻¹ • ∑ i, ψ (x i)‖}) atTop (𝓝 0))
    (V : Measure B) [IsProbabilityMeasure V]
    (hii : TendstoInDistribution (fun (n : ℕ) (x : Fin n → ℝ) => (√(n : ℝ))⁻¹ • ∑ i, ψ (x i))
      atTop id (fun n => sampleLaw P n) V)
    (hV : ∀ b : StrongDual ℝ B, V.map b = gaussianReal 0 (∫ x, b (ψ x) ^ 2 ∂P).toNNReal)
    {h : ℝ → ℝ} (hh : BddScore P h)
    (hiii : Tendsto (fun n : ℕ => √(n : ℝ) • (θ (pathLaw P h n) - θ P)) atTop
      (𝓝 (∫ x, h x • ψ x ∂P))) :
    TendstoInDistribution (fun (n : ℕ) (x : Fin n → ℝ) => √(n : ℝ) • (T n x - θ (pathLaw P h n)))
      atTop id (fun n => sampleLaw (pathLaw P h n) n) V := by
  obtain ⟨μ₀, _, hW, hμ₀⟩ := asympLin_joint_clt hψm hψ2 hψ0 V hii hh
  set s := ∫ x, h x ^ 2 ∂P with hs
  set k := ∫ x, h x • ψ x ∂P with hk
  set ℓ : ∀ n : ℕ, (Fin n → ℝ) → ℝ := fun n x =>
    if supNorm h ^ 2 < n then ∑ i, Real.log (1 + (√(n : ℝ))⁻¹ * h (x i)) else 0 with hℓ
  set Ln : ∀ n : ℕ, (Fin n → ℝ) → ℝ := fun n x => Real.exp (ℓ n x) with hLn
  set Xn : ∀ n : ℕ, (Fin n → ℝ) → B := fun n x => √(n : ℝ) • (T n x - θ P) with hXn
  have hℓpos : ∀ n : ℕ, supNorm h ^ 2 < n →
      ℓ n = fun x => ∑ i, Real.log (1 + (√(n : ℝ))⁻¹ * h (x i)) := by
    intro n hn
    funext x
    simp [hℓ, hn]
  have hℓneg : ∀ n : ℕ, ¬ supNorm h ^ 2 < n → ℓ n = fun _ => 0 := by
    intro n hn
    funext x
    simp [hℓ, hn]
  have hℓm : ∀ n, Measurable (ℓ n) := by
    intro n
    by_cases hn : supNorm h ^ 2 < n
    · rw [hℓpos n hn]
      exact Finset.measurable_sum _ fun i _ => Real.measurable_log.comp
        (measurable_const.add (measurable_const.mul (hh.1.comp (measurable_pi_apply i))))
    · rw [hℓneg n hn]
      exact measurable_const
  have hLnm : ∀ n, Measurable (Ln n) := fun n => Real.measurable_exp.comp (hℓm n)
  have hXm : ∀ n, Measurable (Xn n) := fun n => ((hTm n).sub_const _).const_smul _
  -- Slutsky: `(X_n, log L_n)` under `Pⁿ`
  have hW2 := hW.continuous_comp (g := fun p : B × ℝ => (p.1, p.2 - s / 2)) (by fun_prop)
  have hpair : TendstoInDistribution (fun n x => (Xn n x, ℓ n x)) atTop
      ((fun p : B × ℝ => (p.1, p.2 - s / 2)) ∘ id) (fun n => sampleLaw P n) μ₀ := by
    refine asympLin_tendstoInDistribution_of_sub _ _ hW2 (fun ε hε => ?_)
      (fun n => ((hXm n).prodMk (hℓm n)).aemeasurable)
    obtain ⟨N, hN⟩ := exists_nat_gt (supNorm h ^ 2)
    have h1 := hi ε hε
    have h2 := lan_expansion hh hε
    have h2' : Tendsto (fun n : ℕ => sampleLaw P n {x | ε ≤
        |ℓ n x - ((√(n : ℝ))⁻¹ * ∑ i, h (x i) - s / 2)|}) atTop (𝓝 0) := by
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn' : supNorm h ^ 2 < n := lt_of_lt_of_le hN (by exact_mod_cast hn)
      rw [hℓpos n hn']
    have h12 := h1.add h2'
    rw [add_zero] at h12
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h12
      (fun _ => zero_le) (fun n => ?_)
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro x hx
    simp only [mem_ofPred_eq, mem_union, Function.comp_apply, Prod.mk_sub_mk, Prod.norm_def,
      le_max_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_sum, Prod.snd_sum, smul_eq_mul,
      Real.norm_eq_abs] at hx ⊢
    exact hx
  -- the density `L_n = dP_{n,h}ⁿ / dPⁿ`
  have hpair2 := hpair.continuous_comp (g := fun p : B × ℝ => (p.1, Real.exp p.2)) (by fun_prop)
  set ν : Measure (B × ℝ) := μ₀.map (fun p => (p.1, Real.exp (p.2 - s / 2))) with hν
  have hconv : TendstoInDistribution (fun n x => (Xn n x, Ln n x)) atTop id
      (fun n => sampleLaw P n) ν := asympLin_tendstoInDistribution_id (by rw [hν]; rfl) hpair2
  have hdens : ∀ n, sampleLaw (pathLaw P h n) n =
      (sampleLaw P n).withDensity (fun x => ENNReal.ofReal (Ln n x)) := by
    intro n
    by_cases hn : supNorm h ^ 2 < n
    · rw [sampleLaw_pathLaw hh hn]
      congr 1
      funext x
      congr 1
      simp only [hLn, hℓpos n hn]
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun i _ => (Real.exp_log (asympLin_one_add_pos hh hn _)).symm
    · have hP : pathLaw P h n = P := by simp [pathLaw, hn]
      rw [hP]
      simp only [hLn, hℓneg n hn, Real.exp_zero, ENNReal.ofReal_one]
      exact (withDensity_one).symm
  obtain ⟨L, hLp, hLs, hLconv⟩ := leCamThird (fun n => sampleLaw P n)
    (fun n => sampleLaw (pathLaw P h n) n) Ln hLnm (fun n x => (Real.exp_pos _).le) hdens
    (fun A hA h0 => (contiguous hh A hA).mp h0) Xn hXm ν hconv
  -- identify the limit
  have hLrep : L = (μ₀.withDensity (fun p => ENNReal.ofReal (Real.exp (p.2 - s / 2)))).map
      Prod.fst := by
    ext A hA
    have hfm : Measurable fun p : B × ℝ => A.indicator 1 p.1 * ENNReal.ofReal p.2 :=
      ((measurable_one.indicator hA).comp measurable_fst).mul
        (ENNReal.measurable_ofReal.comp measurable_snd)
    rw [hLs A hA, Measure.map_apply measurable_fst hA, withDensity_apply _ (measurable_fst hA), hν,
      lintegral_map hfm (by fun_prop), ← lintegral_indicator (measurable_fst hA)]
    congr 1
    funext p
    by_cases hp : p.1 ∈ A
    · simp [hp, indicator_of_mem, show p ∈ Prod.fst ⁻¹' A from hp]
    · simp [hp, indicator_of_notMem, show p ∉ Prod.fst ⁻¹' A from hp]
  have hLeq : L = V.map (· + k) := by
    apply Measure.ext_of_charFunDual
    funext b
    set v := ∫ x, b (ψ x) ^ 2 ∂P with hv
    set c := ∫ x, h x * b (ψ x) ∂P with hc
    have hg2 : MemLp (fun x => b (ψ x)) 2 P := b.comp_memLp' hψ2
    have hv0 : 0 ≤ v := integral_nonneg fun x => sq_nonneg _
    have hs0 : 0 ≤ s := integral_nonneg fun x => sq_nonneg _
    have hcs : c ^ 2 ≤ v * s := by
      have := asympLin_sq_integral_mul_le (hh.memLp 2) hg2
      linarith
    set ν2 : Measure (ℝ × ℝ) := μ₀.map (fun p => (b p.1, p.2)) with hν2
    have hbiv : ∀ u w : ℝ, ν2.map (fun q => u * q.1 + w * q.2) =
        gaussianReal 0 (u ^ 2 * v + 2 * u * w * c + w ^ 2 * s).toNNReal := by
      intro u w
      rw [hν2, Measure.map_map (by fun_prop) (by fun_prop)]
      set Lc : StrongDual ℝ (B × ℝ) :=
        u • b.comp (ContinuousLinearMap.fst ℝ B ℝ) + w • ContinuousLinearMap.snd ℝ B ℝ
      have hfun : (fun q : ℝ × ℝ => u * q.1 + w * q.2) ∘ (fun p : B × ℝ => (b p.1, p.2)) =
          ⇑Lc := by
        funext p
        simp [Lc]
      have hvar : ∫ x, Lc (ψ x, h x) ^ 2 ∂P = u ^ 2 * v + 2 * u * w * c + w ^ 2 * s := by
        have e2 : ∀ x, Lc (ψ x, h x) ^ 2 = u ^ 2 * b (ψ x) ^ 2 + 2 * u * w * (h x * b (ψ x)) +
            w ^ 2 * h x ^ 2 := by
          intro x
          simp [Lc]
          ring
        simp_rw [e2]
        have i1 : Integrable (fun x => u ^ 2 * b (ψ x) ^ 2) P := hg2.integrable_sq.const_mul _
        have i2 : Integrable (fun x => 2 * u * w * (h x * b (ψ x))) P :=
          ((hh.memLp 2).integrable_mul hg2).const_mul _
        have i3 : Integrable (fun x => w ^ 2 * h x ^ 2) P :=
          (hh.memLp 2).integrable_sq.const_mul _
        have i12 : Integrable (fun x => u ^ 2 * b (ψ x) ^ 2 + 2 * u * w * (h x * b (ψ x))) P :=
          i1.add i2
        rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul,
          integral_const_mul, integral_const_mul]
      rw [hfun, hμ₀ Lc, hvar]
    have hbk : b k = c := asympLin_dual_integral_smul hψ2 hh b
    have hint := integral_map (μ := μ₀) (φ := fun p : B × ℝ => (b p.1, p.2))
      (f := fun q : ℝ × ℝ => Complex.exp (q.1 * Complex.I + q.2)) (by fun_prop)
      (by fun_prop)
    dsimp only at hint
    rw [hLrep, charFunDual_apply, charFunDual_map_add_const, charFunDual_eq_charFun_map_one,
      hV b, charFun_gaussianReal,
      integral_map measurable_fst.aemeasurable (by fun_prop),
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have e : ∀ p : B × ℝ, (ENNReal.ofReal (Real.exp (p.2 - s / 2))).toReal •
        Complex.exp (b p.1 * Complex.I) =
        Complex.exp (-(s / 2 : ℝ)) * Complex.exp (b p.1 * Complex.I + p.2) := by
      intro p
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul, Complex.ofReal_exp,
        ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [e]
    rw [integral_const_mul, ← hint, asympLin_integral_cexp_bivar ν2 v c s hv0 hs0 hcs hbiv, hbk,
      Real.coe_toNNReal _ hv0, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  -- recentre at `θ(P_{n,h})`
  subst hLeq
  have h3 := hLconv.continuous_comp (g := fun y : B => y - k) (by fun_prop)
  have h4 : TendstoInDistribution (fun n x => Xn n x - k) atTop id
      (fun n => sampleLaw (pathLaw P h n) n) V := by
    refine asympLin_tendstoInDistribution_id ?_ h3
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    convert Measure.map_id (μ := V)
    funext y
    simp
  refine asympLin_tendstoInDistribution_of_sub _ _ h4 (fun ε hε => ?_)
    (fun n => (((hTm n).sub_const _).const_smul _).aemeasurable)
  have hev := hiii.eventually (Metric.ball_mem_nhds k hε)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev] with n hn
  have hempty : {x | ε ≤ ‖√(n : ℝ) • (T n x - θ (pathLaw P h n)) - (Xn n x - k)‖} = ∅ := by
    ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    have e : √(n : ℝ) • (T n x - θ (pathLaw P h n)) - (Xn n x - k) =
        -(√(n : ℝ) • (θ (pathLaw P h n) - θ P) - k) := by
      simp only [hXn, smul_sub]
      abel
    rw [e, norm_neg, ← dist_eq_norm]
    exact hn
  rw [hempty, measure_empty]

end Psi

end QuantileProcess.IntegratedQuantile
