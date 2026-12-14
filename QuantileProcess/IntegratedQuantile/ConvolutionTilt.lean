/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.EfficiencyAL
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# The convolution theorem for bounded tilts

* `convolutionTilt1 : ConvolutionTilt1`: the convolution theorem (van der Vaart and Wellner 2023,
  Thm 3.12.2, p. 561) for a real parameter on the one-dimensional submodel
  `{P_{n,sh} : s ∈ ℝ}`. The statement `ConvolutionTilt1` is proved.
* `convolution_banach`: the convolution representation of regular limits. In a separable Banach space `B`,
  if `n^{-1/2} ∑ ψ(x_i) ⇝ V` (`ψ` Borel, `E‖ψ(X₁)‖² < ∞`, mean `0`) and
  `√n (θ(P_{n,h}) - θ(P)) → P[hψ]` for every `h ∈ 𝓗`, then every regular limit law `L` is
  `V ∗ W` for a Borel probability measure `W`, i.e. the law of `V + Ξ` with `Ξ ~ W` independent
  of `V`.

Le Cam's third lemma enters through its proof `leCamThird`, and the local asymptotic normality
through `lan_expansion`, `contiguous` and `lan_score_clt`.

## One direction (`convolutionTilt1`)

Write `σ² = Ph²`, `Z_n = √n (T_n - θ(P))` and `S_n = n^{-1/2} ∑ h(x_i)`.

* Joint limit. Under `Pⁿ`, `Z_n ⇝ L` (regularity at `s = 0`) and `S_n ⇝ N(0, σ²)`, so the laws of
  `(Z_n, S_n)` are tight, and by Prokhorov's theorem a subsequence converges to some `μ₀`.
* Le Cam's third lemma (`conv_tilt_step`). For each real `s`, the log likelihood ratio of
  `P_{n,sh}ⁿ` is `s S_n - s²σ²/2 + o_P(1)`, the experiments are contiguous (also along the
  subsequence, `conv_contiguous_subseq`), and `leCamThird` identifies the limit law of `Z_n` under
  `P_{n,sh}ⁿ` along the subsequence as the first marginal of `e^{sδ - s²σ²/2} μ₀(dz, dδ)`.
  Regularity and `√n (θ(P_{n,sh}) - θ(P)) → sc` identify it as the law of `Z + sc`, `Z ~ L`.
* Hence, for real `s` and `t`, `∫ e^{itz} e^{sδ} dμ₀ = e^{s²σ²/2 + itsc} L̂(t)`, and `e^{sδ}` is
  `μ₀`-integrable for every real `s` (`conv_integral_of_map_eq`).
* Analytic continuation (`conv_extend`). Both sides are entire in `s` (the left one is a
  combination of complex moment-generating functions of `δ` under the finite measures `μ₀`,
  `(1 + cos tz) μ₀` and `(1 + sin tz) μ₀`), so the identity holds for complex `s`.
* At `s = -i t c/σ²` (`conv_charFun_of_identity`), the characteristic function of
  `W = 𝓛(z - (c/σ²) δ)` under `μ₀` is `e^{t² c²/(2σ²)} L̂(t)`, so `L̂ = N(0, c²/σ²)^ · Ŵ` and
  `L = N(0, c²/σ²) ∗ W`.

## Banach space (`convolution_banach`)

Take a joint subsequential limit `μ₀` of `(√n (U_n - θ(P)), n^{-1/2} ∑ ψ(x_i))` in `B × B`
(Prokhorov), and `W = 𝓛(z - v)` under `μ₀`. Fix `b* ∈ B*` and `g = b* ψ ∈ L²₀(P)`; it suffices
that `Ŵ_{b*}(1) = e^{Pg²/2} L̂_{b*}(1)`. For a bounded score `h`, a further subsequence makes
`(b* z, b* v, δ_h)` converge; the one-direction argument applied to `(b* z, δ_h)` gives the
characteristic function of `b* z - a δ_h`, `a = P[hg]/Ph²`, and `b* v - a δ_h` has the law
`N(0, P(g - ah)²)` (central limit theorem), so `|Ŵ_{b*}(t) - e^{t² a P[hg]/2} L̂_{b*}(t)| ≤
|t| ‖ah - g‖_{L²(P)}` (`conv_banach_step`). Bounded scores are dense in `L²₀(P)`
(`conv_exists_bddScore_close`); letting `h → g` concludes (`conv_banach_limit`). If `Pg² = 0`,
`b* v = 0` almost surely and the identity is immediate.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory Complex QuantileProcess.Core QuantileProcess.External
open scoped ENNReal NNReal

/-! ### Analytic continuation -/

section Analytic

variable {μ₀ : Measure (ℝ × ℝ)}

lemma conv_norm_cexp (z : ℂ) (x : ℝ) : ‖cexp (z * x)‖ = Real.exp (z.re * x) := by
  rw [Complex.norm_exp]
  simp

lemma conv_integrable_cexp (hint : ∀ r : ℝ, Integrable (fun p : ℝ × ℝ => Real.exp (r * p.2)) μ₀)
    (z : ℂ) : Integrable (fun p : ℝ × ℝ => cexp (z * p.2)) μ₀ :=
  (hint z.re).mono' (by fun_prop) (ae_of_all _ fun p => (conv_norm_cexp z p.2).le)

/-- A weight `w ≤ 2` keeps every exponential moment of the second coordinate finite. -/
lemma conv_integrableExpSet_withDensity
    (hint : ∀ r : ℝ, Integrable (fun p : ℝ × ℝ => Real.exp (r * p.2)) μ₀)
    (w : ℝ × ℝ → ℝ≥0) (hw : Measurable w) (hw2 : ∀ p, w p ≤ 2) :
    integrableExpSet Prod.snd (μ₀.withDensity fun p => (w p : ℝ≥0∞)) = univ := by
  refine eq_univ_of_forall fun r => ?_
  change Integrable (fun p : ℝ × ℝ => Real.exp (r * p.2)) (μ₀.withDensity fun p => (w p : ℝ≥0∞))
  rw [integrable_withDensity_iff_integrable_smul hw]
  refine ((hint r).const_mul 2).mono' (by fun_prop) (ae_of_all _ fun p => ?_)
  rw [NNReal.smul_def, smul_eq_mul, Real.norm_eq_abs, abs_mul, NNReal.abs_eq,
    abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw2 p) (Real.exp_pos _).le

lemma conv_complexMGF_withDensity (w : ℝ × ℝ → ℝ≥0) (hw : Measurable w) (z : ℂ) :
    complexMGF Prod.snd (μ₀.withDensity fun p => (w p : ℝ≥0∞)) z =
      ∫ p, ((w p : ℝ) : ℂ) * cexp (z * p.2) ∂μ₀ := by
  rw [complexMGF, integral_withDensity_eq_integral_smul hw]
  rfl

lemma conv_analyticOnNhd_complexMGF {ν : Measure (ℝ × ℝ)}
    (hν : integrableExpSet Prod.snd ν = univ) : AnalyticOnNhd ℂ (complexMGF Prod.snd ν) univ :=
  analyticOnNhd_complexMGF.mono fun z _ => by simp [hν]

/-- `z ↦ ∫ e^{itx} e^{zδ} dμ₀` is entire. -/
lemma conv_analyticOnNhd (hint : ∀ r : ℝ, Integrable (fun p : ℝ × ℝ => Real.exp (r * p.2)) μ₀)
    (t : ℝ) :
    AnalyticOnNhd ℂ (fun z : ℂ => ∫ p, cexp (t * p.1 * I) * cexp (z * p.2) ∂μ₀) univ := by
  set wa : ℝ × ℝ → ℝ≥0 := fun p => Real.toNNReal (1 + Real.cos (t * p.1)) with hwa
  set wb : ℝ × ℝ → ℝ≥0 := fun p => Real.toNNReal (1 + Real.sin (t * p.1)) with hwb
  have hwam : Measurable wa := by fun_prop
  have hwbm : Measurable wb := by fun_prop
  have hwa2 : ∀ p, wa p ≤ 2 := fun p => by
    rw [hwa, Real.toNNReal_le_iff_le_coe]
    push_cast
    linarith [Real.cos_le_one (t * p.1)]
  have hwb2 : ∀ p, wb p ≤ 2 := fun p => by
    rw [hwb, Real.toNNReal_le_iff_le_coe]
    push_cast
    linarith [Real.sin_le_one (t * p.1)]
  have hwa' : ∀ p, (wa p : ℝ) = 1 + Real.cos (t * p.1) := fun p =>
    Real.coe_toNNReal _ (by linarith [Real.neg_one_le_cos (t * p.1)])
  have hwb' : ∀ p, (wb p : ℝ) = 1 + Real.sin (t * p.1) := fun p =>
    Real.coe_toNNReal _ (by linarith [Real.neg_one_le_sin (t * p.1)])
  have h0 : integrableExpSet Prod.snd μ₀ = univ := eq_univ_of_forall fun r => hint r
  have ha := conv_analyticOnNhd_complexMGF (conv_integrableExpSet_withDensity hint wa hwam hwa2)
  have hb := conv_analyticOnNhd_complexMGF (conv_integrableExpSet_withDensity hint wb hwbm hwb2)
  have hm := conv_analyticOnNhd_complexMGF h0
  have hF : (fun z : ℂ => ∫ p, cexp (t * p.1 * I) * cexp (z * p.2) ∂μ₀) =
      fun z => (complexMGF Prod.snd (μ₀.withDensity fun p => (wa p : ℝ≥0∞)) z -
          complexMGF Prod.snd μ₀ z) +
        I * (complexMGF Prod.snd (μ₀.withDensity fun p => (wb p : ℝ≥0∞)) z -
          complexMGF Prod.snd μ₀ z) := by
    funext z
    have hi := conv_integrable_cexp hint z
    have hia : Integrable (fun p : ℝ × ℝ => ((wa p : ℝ) : ℂ) * cexp (z * p.2)) μ₀ :=
      hi.bdd_mul (c := 2) (by fun_prop) (ae_of_all _ fun p => by
        rw [Complex.norm_real, Real.norm_eq_abs, NNReal.abs_eq]; exact_mod_cast hwa2 p)
    have hib : Integrable (fun p : ℝ × ℝ => ((wb p : ℝ) : ℂ) * cexp (z * p.2)) μ₀ :=
      hi.bdd_mul (c := 2) (by fun_prop) (ae_of_all _ fun p => by
        rw [Complex.norm_real, Real.norm_eq_abs, NNReal.abs_eq]; exact_mod_cast hwb2 p)
    have e : ∀ p : ℝ × ℝ, cexp (t * p.1 * I) * cexp (z * p.2) =
        (((wa p : ℝ) : ℂ) * cexp (z * p.2) - cexp (z * p.2)) +
          I * (((wb p : ℝ) : ℂ) * cexp (z * p.2) - cexp (z * p.2)) := fun p => by
      rw [hwa', hwb', Complex.exp_mul_I]
      push_cast
      ring
    simp_rw [e]
    have i1 : Integrable (fun p : ℝ × ℝ => ((wa p : ℝ) : ℂ) * cexp (z * p.2) - cexp (z * p.2))
        μ₀ := hia.sub hi
    have i2 : Integrable (fun p : ℝ × ℝ =>
        I * (((wb p : ℝ) : ℂ) * cexp (z * p.2) - cexp (z * p.2))) μ₀ := (hib.sub hi).const_mul I
    rw [integral_add i1 i2, integral_sub hia hi,
      integral_const_mul, integral_sub hib hi, conv_complexMGF_withDensity wa hwam,
      conv_complexMGF_withDensity wb hwbm, complexMGF]
  rw [hF]
  exact (ha.sub hm).add (analyticOnNhd_const.mul (hb.sub hm))
/-- The identity theorem: an identity for real `s` extends to complex `s`. -/
lemma conv_extend (hint : ∀ r : ℝ, Integrable (fun p : ℝ × ℝ => Real.exp (r * p.2)) μ₀)
    (t : ℝ) (G : ℂ → ℂ) (hG : AnalyticOnNhd ℂ G univ)
    (heq : ∀ s : ℝ, ∫ p, cexp (t * p.1 * I) * cexp (s * p.2) ∂μ₀ = G s) (z : ℂ) :
    ∫ p, cexp (t * p.1 * I) * cexp (z * p.2) ∂μ₀ = G z := by
  have ht : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      simpa using hr
  have := AnalyticOnNhd.eq_of_frequently_eq (conv_analyticOnNhd hint t) hG
    (ht.frequently (Frequently.of_forall fun r => heq r))
  exact congrFun this z

end Analytic
/-! ### Le Cam's third lemma along a sequence of experiments -/

/-- The limit law of `Z_n` under `Q_n` is the first marginal of `e^{sδ - q} μ₀(dz, dδ)`, when
`(Z_n, D_n) ⇝ μ₀` under `P_n` and `log dQ_n/dP_n = s D_n - q + o_P(1)`. -/
lemma conv_lecam {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] (Pn Qn : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (Pn n)] [∀ n, IsProbabilityMeasure (Qn n)]
    (Z D ℓ : ∀ n, Ω n → ℝ) (hZm : ∀ n, Measurable (Z n)) (hℓm : ∀ n, Measurable (ℓ n))
    (μ₀ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ₀]
    (hjoint : TendstoInDistribution (fun n ω => (Z n ω, D n ω)) atTop id Pn μ₀) (s q : ℝ)
    (hℓ : ∀ ε > 0, Tendsto (fun n => Pn n {ω | ε ≤ |ℓ n ω - (s * D n ω - q)|}) atTop (𝓝 0))
    (hQ : ∀ n, Qn n = (Pn n).withDensity fun ω => ENNReal.ofReal (Real.exp (ℓ n ω)))
    (hcont : ∀ A : ∀ n, Set (Ω n), (∀ n, MeasurableSet (A n)) →
      Tendsto (fun n => Pn n (A n)) atTop (𝓝 0) → Tendsto (fun n => Qn n (A n)) atTop (𝓝 0))
    (L' : Measure ℝ) [IsProbabilityMeasure L']
    (hreg : TendstoInDistribution Z atTop id Qn L') :
    (μ₀.withDensity fun p => ENNReal.ofReal (Real.exp (s * p.2 - q))).map Prod.fst = L' := by
  have hW2 := hjoint.continuous_comp (g := fun p : ℝ × ℝ => (p.1, s * p.2 - q)) (by fun_prop)
  have hpair : TendstoInDistribution (fun n ω => (Z n ω, ℓ n ω)) atTop
      ((fun p : ℝ × ℝ => (p.1, s * p.2 - q)) ∘ id) Pn μ₀ := by
    refine asympLin_tendstoInDistribution_of_sub _ _ hW2 (fun ε hε => ?_)
      (fun n => ((hZm n).prodMk (hℓm n)).aemeasurable)
    refine (hℓ ε hε).congr fun n => ?_
    congr 1
    ext ω
    simp only [mem_ofPred_eq, Function.comp_apply, Prod.mk_sub_mk, sub_self, Prod.norm_def,
      norm_zero, Real.norm_eq_abs]
    rw [max_eq_right (abs_nonneg _)]
  have hpair2 := hpair.continuous_comp (g := fun p : ℝ × ℝ => (p.1, Real.exp p.2)) (by fun_prop)
  set ν : Measure (ℝ × ℝ) := μ₀.map (fun p => (p.1, Real.exp (s * p.2 - q))) with hν
  have hconv : TendstoInDistribution (fun n ω => (Z n ω, Real.exp (ℓ n ω))) atTop id Pn ν :=
    asympLin_tendstoInDistribution_id (by rw [hν]; rfl) hpair2
  obtain ⟨L, hLp, hLs, hLconv⟩ := leCamThird Pn Qn (fun n ω => Real.exp (ℓ n ω))
    (fun n => Real.measurable_exp.comp (hℓm n)) (fun n ω => (Real.exp_pos _).le) hQ hcont Z hZm
    ν hconv
  have huniq := tendstoInDistribution_unique Z hLconv hreg
  have hLrep : L = (μ₀.withDensity
      (fun p => ENNReal.ofReal (Real.exp (s * p.2 - q)))).map Prod.fst := by
    ext A hA
    have hfm : Measurable fun p : ℝ × ℝ => A.indicator 1 p.1 * ENNReal.ofReal p.2 :=
      ((measurable_one.indicator hA).comp measurable_fst).mul
        (ENNReal.measurable_ofReal.comp measurable_snd)
    rw [hLs A hA, Measure.map_apply measurable_fst hA, withDensity_apply _ (measurable_fst hA), hν,
      lintegral_map hfm (by fun_prop), ← lintegral_indicator (measurable_fst hA)]
    congr 1
    funext p
    by_cases hp : p.1 ∈ A
    · simp [hp, indicator_of_mem, show p ∈ Prod.fst ⁻¹' A from hp]
    · simp [hp, indicator_of_notMem, show p ∉ Prod.fst ⁻¹' A from hp]
  rw [← hLrep]
  simpa using huniq

/-- Integrability of `e^{sδ}` and the integral identity from the identification of the tilted
first marginal. -/
lemma conv_integral_of_map_eq (μ₀ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ₀] (s q : ℝ)
    (L' : Measure ℝ) [IsProbabilityMeasure L']
    (h : (μ₀.withDensity fun p => ENNReal.ofReal (Real.exp (s * p.2 - q))).map Prod.fst = L') :
    Integrable (fun p : ℝ × ℝ => Real.exp (s * p.2)) μ₀ ∧
      ∀ t : ℝ, ∫ p, cexp (t * p.1 * I) * cexp (s * p.2) ∂μ₀ = cexp q * charFun L' t := by
  have hfm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (s * p.2 - q)) := by fun_prop
  have h1 : ∫⁻ p, ENNReal.ofReal (Real.exp (s * p.2 - q)) ∂μ₀ = 1 := by
    have := congrArg (fun m : Measure ℝ => m univ) h
    simp only [measure_univ] at this
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
    exact this
  have hi0 : Integrable (fun p : ℝ × ℝ => Real.exp (s * p.2 - q)) μ₀ := by
    have := integrable_toReal_of_lintegral_ne_top hfm.aemeasurable (by rw [h1]; simp)
    refine this.congr (ae_of_all _ fun p => ?_)
    simp [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  refine ⟨?_, fun t => ?_⟩
  · refine (hi0.const_mul (Real.exp q)).congr (ae_of_all _ fun p => ?_)
    simp only
    rw [← Real.exp_add]
    ring_nf
  · rw [← h, charFun_apply_real, integral_map measurable_fst.aemeasurable (by fun_prop),
      integral_withDensity_eq_integral_toReal_smul hfm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      ← integral_const_mul]
    congr 1
    funext p
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul, Complex.ofReal_exp,
      ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring

lemma conv_charFun_map_add (L : Measure ℝ) (a t : ℝ) :
    charFun (L.map (· + a)) t = cexp (t * a * I) * charFun L t := by
  rw [charFun_apply_real, charFun_apply_real, integral_map (by fun_prop) (by fun_prop),
    ← integral_const_mul]
  congr 1
  funext x
  rw [← Complex.exp_add]
  push_cast
  ring_nf

/-! ### Subsequences -/

lemma conv_tendstoInDistribution_subseq {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {Ω' : Type*} [MeasurableSpace Ω']
    {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {X : ∀ n, Ω n → E} {Z : Ω' → E}
    (h : TendstoInDistribution X atTop Z μ μ') {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    TendstoInDistribution (fun k => X (φ k)) atTop Z (fun k => μ (φ k)) μ' :=
  ⟨fun k => h.forall_aemeasurable (φ k), h.aemeasurable_limit, h.tendsto.comp hφ⟩

/-- Contiguity passes to subsequences of the sample sizes. -/
lemma conv_contiguous_subseq (μ ν : ∀ n : ℕ, Measure (Fin n → ℝ))
    (hc : ∀ A : ∀ n, Set (Fin n → ℝ), (∀ n, MeasurableSet (A n)) →
      Tendsto (fun n => μ n (A n)) atTop (𝓝 0) → Tendsto (fun n => ν n (A n)) atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (A : ∀ k, Set (Fin (φ k) → ℝ))
    (hA : ∀ k, MeasurableSet (A k)) (h0 : Tendsto (fun k => μ (φ k) (A k)) atTop (𝓝 0)) :
    Tendsto (fun k => ν (φ k) (A k)) atTop (𝓝 0) := by
  set B : ∀ n, Set (Fin n → ℝ) :=
    fun n => {x | ∃ k, ∃ hk : φ k = n, (fun i => x (Fin.cast hk i)) ∈ A k} with hBdef
  have hB : ∀ k, B (φ k) = A k := by
    intro k
    ext x
    constructor
    · rintro ⟨k', hk', hx⟩
      obtain rfl := hφ.injective hk'
      simpa using hx
    · intro hx
      exact ⟨k, rfl, by simpa using hx⟩
  have hBm : ∀ n, MeasurableSet (B n) := by
    intro n
    have : B n = ⋃ k, ⋃ hk : φ k = n,
        (fun x : Fin n → ℝ => fun i => x (Fin.cast hk i)) ⁻¹' A k := by
      ext x
      simp [hBdef]
    rw [this]
    exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk =>
      (by fun_prop : Measurable fun x : Fin n → ℝ => fun i => x (Fin.cast hk i)) (hA k)
  have hBn : ∀ n, (∀ k, φ k ≠ n) → B n = ∅ := by
    intro n hn
    ext x
    simp only [hBdef, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists]
    intro k hk
    exact absurd hk (hn k)
  have hμB : Tendsto (fun n => μ n (B n)) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero] at h0 ⊢
    intro ε hε
    obtain ⟨K, hK⟩ := eventually_atTop.1 (h0 ε hε)
    refine eventually_atTop.2 ⟨φ K, fun n hn => ?_⟩
    by_cases hr : ∃ k, φ k = n
    · obtain ⟨k, rfl⟩ := hr
      rw [hB k]
      exact hK k (hφ.le_iff_le.1 hn)
    · simp only [not_exists] at hr
      rw [hBn n hr, measure_empty]
      exact zero_le
  have := (hc B hBm hμB).comp hφ.tendsto_atTop
  refine this.congr fun k => ?_
  simp only [Function.comp_apply]
  rw [hB k]

/-! ### One tilt direction -/

lemma conv_pathLaw_zero (P : Measure ℝ) [IsProbabilityMeasure P] (n : ℕ) :
    pathLaw P 0 n = P := by
  unfold pathLaw
  split_ifs
  · simp [tilt]
  · rfl

lemma conv_bddScore_zero (P : Measure ℝ) : BddScore P 0 :=
  ⟨measurable_const, ⟨0, fun x => by simp⟩, by simp⟩

/-- Recentring by a convergent deterministic sequence. -/
lemma conv_recentre {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] (X Y : ∀ n, Ω n → ℝ) (hYm : ∀ n, Measurable (Y n))
    (r : ℕ → ℝ) {d : ℝ} (hr : Tendsto r atTop (𝓝 d)) (hYX : ∀ n ω, Y n ω = X n ω + r n)
    (L : Measure ℝ) [IsProbabilityMeasure L] (hX : TendstoInDistribution X atTop id μ L) :
    TendstoInDistribution Y atTop id μ (L.map (· + d)) := by
  have h3 := hX.continuous_comp (g := fun y : ℝ => y + d) (by fun_prop)
  have h4 := asympLin_tendstoInDistribution_id (ν := L.map (· + d)) rfl h3
  refine asympLin_tendstoInDistribution_of_sub _ _ h4 (fun ε hε => ?_) (fun n => (hYm n).aemeasurable)
  have hev := hr.eventually (Metric.ball_mem_nhds d hε)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev] with n hn
  symm
  convert (measure_empty : μ n ∅ = 0) using 2
  ext ω
  simp only [Function.comp_apply, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le,
    Real.norm_eq_abs]
  rw [hYX n ω, show X n ω + r n - (X n ω + d) = r n - d by ring, ← Real.dist_eq]
  exact hn

/-- Le Cam's third lemma along the tilts `P_{n,sh}`, on a subsequence where
`(Z_n, n^{-1/2} ∑ h(x_i)) ⇝ μ₀` under `Pⁿ`. -/
lemma conv_tilt_step {P : Measure ℝ} [IsProbabilityMeasure P] {h : ℝ → ℝ} (hh : BddScore P h)
    (Zf : ∀ n, (Fin n → ℝ) → ℝ) (hZm : ∀ n, Measurable (Zf n)) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (μ₀ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ₀]
    (hjoint : TendstoInDistribution (fun k (x : Fin (φ k) → ℝ) =>
      (Zf (φ k) x, (√(φ k : ℝ))⁻¹ * ∑ i, h (x i))) atTop id (fun k => sampleLaw P (φ k)) μ₀)
    (s : ℝ) (L' : Measure ℝ) [IsProbabilityMeasure L']
    (hregs : TendstoInDistribution Zf atTop id (fun n => sampleLaw (pathLaw P (s • h) n) n) L') :
    (μ₀.withDensity fun p => ENNReal.ofReal
      (Real.exp (s * p.2 - s ^ 2 * (∫ x, h x ^ 2 ∂P) / 2))).map Prod.fst = L' := by
  set σ2 := ∫ x, h x ^ 2 ∂P with hσ2
  set S : ∀ n : ℕ, (Fin n → ℝ) → ℝ := fun n x => (√(n : ℝ))⁻¹ * ∑ i, h (x i) with hSdef
  have hsh := hh.smul s
  set ℓ : ∀ n : ℕ, (Fin n → ℝ) → ℝ := fun n x =>
    if supNorm (s • h) ^ 2 < n then ∑ i, Real.log (1 + (√(n : ℝ))⁻¹ * (s • h) (x i)) else 0
    with hℓ
  have hℓpos : ∀ n : ℕ, supNorm (s • h) ^ 2 < n →
      ℓ n = fun x => ∑ i, Real.log (1 + (√(n : ℝ))⁻¹ * (s • h) (x i)) := by
    intro n hn
    funext x
    simp [hℓ, hn]
  have hℓneg : ∀ n : ℕ, ¬ supNorm (s • h) ^ 2 < n → ℓ n = fun _ => 0 := by
    intro n hn
    funext x
    simp [hℓ, hn]
  have hℓm : ∀ n, Measurable (ℓ n) := by
    intro n
    by_cases hn : supNorm (s • h) ^ 2 < n
    · rw [hℓpos n hn]
      exact Finset.measurable_sum _ fun i _ => Real.measurable_log.comp
        (measurable_const.add (measurable_const.mul (hsh.1.comp (measurable_pi_apply i))))
    · rw [hℓneg n hn]
      exact measurable_const
  have hdens : ∀ n, sampleLaw (pathLaw P (s • h) n) n =
      (sampleLaw P n).withDensity (fun x => ENNReal.ofReal (Real.exp (ℓ n x))) := by
    intro n
    by_cases hn : supNorm (s • h) ^ 2 < n
    · rw [sampleLaw_pathLaw hsh hn]
      congr 1
      funext x
      congr 1
      simp only [hℓpos n hn]
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun i _ => (Real.exp_log (asympLin_one_add_pos hsh hn _)).symm
    · have hP : pathLaw P (s • h) n = P := by simp [pathLaw, hn]
      rw [hP]
      simp only [hℓneg n hn, Real.exp_zero, ENNReal.ofReal_one]
      exact (withDensity_one).symm
  have hlan : ∀ ε > 0, Tendsto (fun n => sampleLaw P n
      {x | ε ≤ |ℓ n x - (s * S n x - s ^ 2 * σ2 / 2)|}) atTop (𝓝 0) := by
    intro ε hε
    have h2 := lan_expansion hsh hε
    have hint2 : ∫ y, (s • h) y ^ 2 ∂P = s ^ 2 * σ2 := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
      exact integral_const_mul _ _
    obtain ⟨N, hN⟩ := exists_nat_gt (supNorm (s • h) ^ 2)
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : supNorm (s • h) ^ 2 < n := lt_of_lt_of_le hN (by exact_mod_cast hn)
    rw [hℓpos n hn', hint2]
    congr 1
    ext x
    simp only [mem_ofPred_eq, hSdef, Pi.smul_apply, smul_eq_mul]
    rw [show (√(n : ℝ))⁻¹ * ∑ i, s * h (x i) = s * ((√(n : ℝ))⁻¹ * ∑ i, h (x i)) by
      rw [← Finset.mul_sum]
      ring]
  exact conv_lecam (Ω := fun k => Fin (φ k) → ℝ) (fun k => sampleLaw P (φ k))
    (fun k => sampleLaw (pathLaw P (s • h) (φ k)) (φ k)) (fun k => Zf (φ k))
    (fun k => S (φ k)) (fun k => ℓ (φ k)) (fun k => hZm _) (fun k => hℓm _) μ₀ hjoint s
    (s ^ 2 * σ2 / 2) (fun ε hε => (hlan ε hε).comp hφ.tendsto_atTop) (fun k => hdens _)
    (conv_contiguous_subseq _ _ (fun A hA h0 => (contiguous hsh A hA).mp h0) hφ)
    _ (conv_tendstoInDistribution_subseq hregs hφ.tendsto_atTop)

/-- The characteristic function of `𝓛(z - (c/σ²) δ)` under `μ₀`, from the identity for real
`s`, `t`. -/
lemma conv_charFun_of_identity {μ₀ : Measure (ℝ × ℝ)}
    (hint : ∀ r : ℝ, Integrable (fun p : ℝ × ℝ => Real.exp (r * p.2)) μ₀)
    {σ2 : ℝ} (c : ℝ) (L : Measure ℝ)
    (hid : ∀ t s : ℝ, ∫ p, cexp (t * p.1 * I) * cexp (s * p.2) ∂μ₀ =
      cexp (s ^ 2 * σ2 / 2 + t * s * c * I) * charFun L t) (t : ℝ) :
    charFun (μ₀.map fun p : ℝ × ℝ => p.1 - c / σ2 * p.2) t =
      cexp (t ^ 2 * (c ^ 2 / σ2) / 2) * charFun L t := by
  set a := c / σ2 with ha
  have hwm : Measurable fun p : ℝ × ℝ => p.1 - a * p.2 := by fun_prop
  have hGd : Differentiable ℂ (fun z : ℂ => cexp (z ^ 2 * σ2 / 2 + t * z * c * I) * charFun L t) := by
    fun_prop
  have hext := conv_extend hint t _ (fun z _ => hGd.analyticAt z) (fun s => hid t s)
    (-(t * a) * I)
  rw [charFun_apply_real, integral_map hwm.aemeasurable (by fun_prop)]
  have e : ∀ p : ℝ × ℝ, cexp (↑t * ↑(p.1 - a * p.2) * I) =
      cexp (t * p.1 * I) * cexp ((-(t * a) * I) * p.2) := by
    intro p
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  simp_rw [e]
  rw [hext]
  congr 2
  rw [ha]
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- For a bounded score `h` with `Ph² > 0`: if `(Z_n, n^{-1/2} ∑ h(x_i)) ⇝ μ₀` along a
subsequence and `Z_n ⇝ L ∗ δ_{sc}` under `P_{n,sh}ⁿ` for every real `s`, then the characteristic
function of `𝓛(z - (c/Ph²) δ)` under `μ₀` is `e^{t² c²/(2Ph²)} L̂(t)`. -/
lemma conv_charFun_step {P : Measure ℝ} [IsProbabilityMeasure P] {h : ℝ → ℝ} (hh : BddScore P h)
    (Zf : ∀ n, (Fin n → ℝ) → ℝ) (hZm : ∀ n, Measurable (Zf n))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (μ₀ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ₀]
    (hjoint : TendstoInDistribution (fun k (x : Fin (φ k) → ℝ) =>
      (Zf (φ k) x, (√(φ k : ℝ))⁻¹ * ∑ i, h (x i))) atTop id (fun k => sampleLaw P (φ k)) μ₀)
    (c : ℝ) (L : Measure ℝ) [IsProbabilityMeasure L]
    (hregs : ∀ s : ℝ, TendstoInDistribution Zf atTop id
      (fun n => sampleLaw (pathLaw P (s • h) n) n) (L.map (· + s * c))) (t : ℝ) :
    charFun (μ₀.map fun p : ℝ × ℝ => p.1 - c / (∫ x, h x ^ 2 ∂P) * p.2) t =
      cexp (t ^ 2 * (c ^ 2 / ∫ x, h x ^ 2 ∂P) / 2) * charFun L t := by
  set σ2 := ∫ x, h x ^ 2 ∂P with hσ2
  have hfin := fun s : ℝ => conv_integral_of_map_eq μ₀ s (s ^ 2 * σ2 / 2) _
    (conv_tilt_step hh Zf hZm hφ μ₀ hjoint s _ (hregs s))
  refine conv_charFun_of_identity (fun r => (hfin r).1) c L (fun t s => ?_) t
  rw [(hfin s).2 t, conv_charFun_map_add, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-! ### The convolution theorem on a one-dimensional submodel -/

/-- **The convolution theorem** (van der Vaart and Wellner 2023, Thm 3.12.2, p. 561), for a real
parameter on the one-dimensional bounded-tilt submodel `{P_{t, sh} : s ∈ ℝ}`, `h ∈ 𝓗` with
`Ph² > 0`. Here `H = ℝh` with `‖sh‖² = s² Ph²`, and the experiments `(Pⁿ_{n,sh} : s ∈ ℝ)` are
asymptotically normal (`AsympNormalOn P (range (· • h))`, the premise of the theorem). If
`√n (θ(P_{n,sh}) - θ(P)) → s c` for every `s`, then `θ̇(sh) = sc` and `‖θ̇* 1‖² = c²/Ph²`. If
`T_n` is regular on the submodel with limit `L`, then `L` is the law of `G + W` with
`G ~ N(0, c²/Ph²)` independent of `W`.

Proved below as `convolutionTilt1`, so it is a hypothesis of no theorem; the proof does not use the
premise `AsympNormalOn`. -/
def ConvolutionTilt1 : Prop :=
  ∀ (P : Measure ℝ) [IsProbabilityMeasure P] (h : ℝ → ℝ), BddScore P h →
    0 < ∫ x, h x ^ 2 ∂P → AsympNormalOn P (range fun s : ℝ => s • h) →
    ∀ (θ : Measure ℝ → ℝ) (c : ℝ),
      (∀ s : ℝ, Tendsto (fun n : ℕ => √(n : ℝ) * (θ (pathLaw P (s • h) n) - θ P)) atTop
        (𝓝 (s * c))) →
    ∀ (T : ∀ n, (Fin n → ℝ) → ℝ), (∀ n, Measurable (T n)) →
    ∀ (L : Measure ℝ) [IsProbabilityMeasure L],
      (∀ s : ℝ, TendstoInDistribution
        (fun (n : ℕ) (x : Fin n → ℝ) => √(n : ℝ) * (T n x - θ (pathLaw P (s • h) n))) atTop id
        (fun n => sampleLaw (pathLaw P (s • h) n) n) L) →
      ∃ W : Measure ℝ, IsProbabilityMeasure W ∧
        L = (gaussianReal 0 (c ^ 2 / ∫ x, h x ^ 2 ∂P).toNNReal) ∗ W

/-- **The convolution theorem** (van der Vaart and Wellner 2023, Thm 3.12.2, p. 561) for a real
parameter on a one-dimensional bounded-tilt submodel: `ConvolutionTilt1` holds. -/
theorem convolutionTilt1 : ConvolutionTilt1 := by
  intro P _ h hh hσ _ θ c hθ T hTm L _ hreg
  set σ2 := ∫ x, h x ^ 2 ∂P with hσ2
  set Z : ∀ n : ℕ, (Fin n → ℝ) → ℝ := fun n x => √(n : ℝ) * (T n x - θ P) with hZdef
  set S : ∀ n : ℕ, (Fin n → ℝ) → ℝ := fun n x => (√(n : ℝ))⁻¹ * ∑ i, h (x i) with hSdef
  have hZm : ∀ n, Measurable (Z n) := fun n => ((hTm n).sub_const _).const_mul _
  have hSm : ∀ n, Measurable (S n) := fun n =>
    (Finset.measurable_sum _ fun i _ => hh.1.comp (measurable_pi_apply i)).const_mul _
  have hZ : TendstoInDistribution Z atTop id (fun n => sampleLaw P n) L := by
    simpa only [zero_smul, conv_pathLaw_zero] using hreg 0
  have hS : TendstoInDistribution S atTop id (fun n => sampleLaw P n)
      (gaussianReal 0 σ2.toNNReal) := lan_score_clt hh
  -- tightness, and a convergent subsequence of the joint laws (Prokhorov)
  set ρ : ℕ → ProbabilityMeasure (ℝ × ℝ) :=
    fun n => ⟨(sampleLaw P n).map (fun x => (Z n x, S n x)), inferInstance⟩ with hρdef
  have hT : IsTightMeasureSet {((ν : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)) |
      ν ∈ range ρ} := by
    have t1 := Core.isTightMeasureSet_range_of_tendsto hZ.tendsto
    have t2 := Core.isTightMeasureSet_range_of_tendsto hS.tendsto
    refine IsTightMeasureSet.prodMk (t1.subset ?_) (t2.subset ?_)
    · rintro _ ⟨_, ⟨ν, ⟨n, rfl⟩, rfl⟩, rfl⟩
      refine ⟨_, ⟨n, rfl⟩, ?_⟩
      simp only [ρ, Measure.fst]
      change (sampleLaw P n).map (Z n) =
        ((sampleLaw P n).map (fun x => (Z n x, S n x))).map Prod.fst
      rw [Measure.map_map measurable_fst ((hZm n).prodMk (hSm n))]
      rfl
    · rintro _ ⟨_, ⟨ν, ⟨n, rfl⟩, rfl⟩, rfl⟩
      refine ⟨_, ⟨n, rfl⟩, ?_⟩
      simp only [ρ, Measure.snd]
      change (sampleLaw P n).map (S n) =
        ((sampleLaw P n).map (fun x => (Z n x, S n x))).map Prod.snd
      rw [Measure.map_map measurable_snd ((hZm n).prodMk (hSm n))]
      rfl
  obtain ⟨μ₀, -, φ, hφ, hφlim⟩ := (isCompact_closure_of_isTightMeasureSet hT).tendsto_subseq
    (x := ρ) (fun n => subset_closure (mem_range_self n))
  have hjoint : TendstoInDistribution (fun k (x : Fin (φ k) → ℝ) => (Z (φ k) x, S (φ k) x))
      atTop id (fun k => sampleLaw P (φ k)) (μ₀ : Measure (ℝ × ℝ)) := by
    refine ⟨fun k => ((hZm _).prodMk (hSm _)).aemeasurable, aemeasurable_id, ?_⟩
    have e : (⟨(μ₀ : Measure (ℝ × ℝ)).map id, inferInstance⟩ : ProbabilityMeasure (ℝ × ℝ)) =
        μ₀ := ProbabilityMeasure.toMeasure_injective (by simp)
    rw [e]
    exact hφlim
  -- regularity at every `s`, recentred at `θ(P)`
  have hregs : ∀ s : ℝ, TendstoInDistribution Z atTop id
      (fun n => sampleLaw (pathLaw P (s • h) n) n) (L.map (· + s * c)) := fun s =>
    conv_recentre _ Z hZm (fun n => √(n : ℝ) * (θ (pathLaw P (s • h) n) - θ P)) (hθ s)
      (fun n x => by simp only [hZdef]; ring) L (hreg s)
  have hchar := conv_charFun_step hh Z hZm hφ μ₀ hjoint c L hregs
  refine ⟨(μ₀ : Measure (ℝ × ℝ)).map fun p : ℝ × ℝ => p.1 - c / σ2 * p.2, inferInstance, ?_⟩
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_conv, charFun_gaussianReal, hchar t, ← mul_assoc, ← Complex.exp_add]
  have hv0 : 0 ≤ c ^ 2 / σ2 := by positivity
  rw [Real.coe_toNNReal _ hv0]
  symm
  convert one_mul (charFun L t) using 2
  rw [← Complex.exp_zero]
  congr 1
  push_cast
  ring


/-! ### The convolution theorem in a separable Banach space -/

section Banach

variable {P : Measure ℝ} [IsProbabilityMeasure P]

/-- Bounded scores are dense in `L²₀(P)`. -/
lemma conv_exists_bddScore_close {g : ℝ → ℝ} (hgm : Measurable g) (hg2 : MemLp g 2 P)
    (hg0 : ∫ x, g x ∂P = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ h, BddScore P h ∧ ∫ x, (g x - h x) ^ 2 ∂P < ε := by
  set S : ℕ → Set ℝ := fun M => {x | |g x| ≤ M} with hSdef
  have hSm : ∀ M, MeasurableSet (S M) := fun M =>
    measurableSet_le (f := fun x => |g x|) (by fun_prop) measurable_const
  have hmono : Monotone S := fun M M' hMM' x hx =>
    show |g x| ≤ (M' : ℝ) from le_trans hx (by exact_mod_cast hMM')
  have hU : ⋃ M, S M = univ :=
    eq_univ_of_forall fun x => mem_iUnion.2 ⟨⌈|g x|⌉₊, show |g x| ≤ _ from Nat.le_ceil _⟩
  have hlim : Tendsto (fun M => ∫ x in S M, g x ^ 2 ∂P) atTop (𝓝 (∫ x, g x ^ 2 ∂P)) := by
    have := tendsto_setIntegral_of_monotone hSm hmono hg2.integrable_sq.integrableOn
    rwa [hU, Measure.restrict_univ] at this
  obtain ⟨M, hM⟩ := (hlim.eventually (Ioi_mem_nhds (sub_lt_self _ hε))).exists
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
  refine ⟨fun x => f x - c, ⟨hfm.sub_const _, ⟨M + |c|, fun x => ?_⟩, ?_⟩, ?_⟩
  · exact (abs_sub _ _).trans (add_le_add (hfb x) le_rfl)
  · rw [integral_sub hfi (integrable_const c)]
    simp [hc]
  set u : ℝ → ℝ := fun x => g x - f x with hudef
  have hu2 : MemLp u 2 P := hg2.sub hf2
  have hEu : ∫ x, u x ∂P = -c := by
    rw [hudef, integral_sub (hg2.integrable one_le_two) hfi, hg0]
    ring
  have e1 : ∫ x, (g x - (f x - c)) ^ 2 ∂P = Var[u; P] := by
    rw [variance_eq_integral hu2.aemeasurable]
    congr 1
    funext x
    change (g x - (f x - c)) ^ 2 = (u x - ∫ x, u x ∂P) ^ 2
    rw [hEu, hudef]
    ring
  have e2 : ∫ x, u x ^ 2 ∂P = ∫ x, g x ^ 2 ∂P - ∫ x in S M, g x ^ 2 ∂P := by
    have : ∀ x, u x ^ 2 = g x ^ 2 - (S M).indicator (fun y => g y ^ 2) x := by
      intro x
      by_cases hx : x ∈ S M
      · simp [hudef, hfdef, indicator_of_mem hx]
      · simp [hudef, hfdef, indicator_of_notMem hx]
    simp_rw [this]
    rw [integral_sub hg2.integrable_sq (hg2.integrable_sq.indicator (hSm M)),
      integral_indicator (hSm M)]
  rw [e1]
  calc Var[u; P] ≤ P[u ^ 2] := variance_le_expectation_sq hu2.aestronglyMeasurable
    _ = ∫ x, u x ^ 2 ∂P := rfl
    _ < ε := by
      rw [e2]
      linarith

omit [IsProbabilityMeasure P] in
lemma conv_integral_sq_comb {u w : ℝ → ℝ} (hu : MemLp u 2 P) (hw : MemLp w 2 P) (α β : ℝ) :
    ∫ x, (α * u x + β * w x) ^ 2 ∂P =
      α ^ 2 * ∫ x, u x ^ 2 ∂P + 2 * α * β * ∫ x, u x * w x ∂P + β ^ 2 * ∫ x, w x ^ 2 ∂P := by
  have e : ∀ x, (α * u x + β * w x) ^ 2 =
      α ^ 2 * u x ^ 2 + 2 * α * β * (u x * w x) + β ^ 2 * w x ^ 2 := fun x => by ring
  simp_rw [e]
  have i1 : Integrable (fun x => α ^ 2 * u x ^ 2) P := hu.integrable_sq.const_mul _
  have i2 : Integrable (fun x => 2 * α * β * (u x * w x)) P := (hu.integrable_mul hw).const_mul _
  have i3 : Integrable (fun x => β ^ 2 * w x ^ 2) P := hw.integrable_sq.const_mul _
  have i12 : Integrable (fun x => α ^ 2 * u x ^ 2 + 2 * α * β * (u x * w x)) P := i1.add i2
  rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_const_mul]

/-- `∫ |e^{itu} - 1| dN(0, v)(u) ≤ |t| √v`. -/
lemma conv_integral_norm_cexp_sub_one_le (v : ℝ≥0) (t : ℝ) :
    ∫ u, ‖cexp (t * u * I) - 1‖ ∂(gaussianReal 0 v) ≤ |t| * √(v : ℝ) := by
  have hb : ∀ u : ℝ, ‖cexp (t * u * I) - 1‖ ≤ |t| * |u| := fun u => by
    have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t * u)
    rw [Real.norm_eq_abs, abs_mul] at this
    convert this using 3
    push_cast
    ring_nf
  have hi2 : MemLp id 2 (gaussianReal 0 v) := memLp_id_gaussianReal' 2 (by simp)
  have h1 : Integrable (fun u : ℝ => |u|) (gaussianReal 0 v) := (hi2.integrable one_le_two).abs
  have hsq : ∫ u, u ^ 2 ∂(gaussianReal 0 v) = v := by
    have := variance_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_sub hi2] at this
    have h0 : ∫ x, id x ∂(gaussianReal 0 v) = 0 := integral_id_gaussianReal
    rw [h0] at this
    simpa using this
  have hcs : (∫ u, |u| ∂(gaussianReal 0 v)) ^ 2 ≤ v := by
    have := asympLin_sq_integral_mul_le (f := fun u : ℝ => |u|) (g := fun _ => (1 : ℝ)) hi2.abs
      (memLp_const 1)
    simp only [mul_one, sq_abs, one_pow, integral_const, smul_eq_mul] at this
    simpa [hsq] using this
  have habs : ∫ u, |u| ∂(gaussianReal 0 v) ≤ √(v : ℝ) :=
    Real.le_sqrt_of_sq_le hcs
  calc ∫ u, ‖cexp (t * u * I) - 1‖ ∂(gaussianReal 0 v)
      ≤ ∫ u, |t| * |u| ∂(gaussianReal 0 v) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (h1.const_mul _)
          (ae_of_all _ hb)
    _ = |t| * ∫ u, |u| ∂(gaussianReal 0 v) := integral_const_mul _ _
    _ ≤ |t| * √(v : ℝ) := mul_le_mul_of_nonneg_left habs (abs_nonneg t)

lemma conv_norm_cexp_mul_I (x y : ℝ) : ‖cexp (x * y * I)‖ = 1 := by
  rw [← Complex.ofReal_mul]
  exact Complex.norm_exp_ofReal_mul_I _

/-- One bounded direction `h` approximating `g`: with `a = c/Ph²`,
`|Ŵ_b(t) - e^{t²c²/(2Ph²)} L̂(t)| ≤ |t| ‖a h - g‖_{L²(P)}`, where `Ŵ_b` is the characteristic
function of `z - v` under the joint limit `μb` of `(Z_n, n^{-1/2} ∑ g(x_i))`. -/
lemma conv_banach_step {h : ℝ → ℝ} (hh : BddScore P h)
    {g : ℝ → ℝ} (hgm : Measurable g) (hg2 : MemLp g 2 P) (hg0 : ∫ x, g x ∂P = 0)
    (Zf : ∀ n, (Fin n → ℝ) → ℝ) (hZm : ∀ n, Measurable (Zf n)) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (μb : Measure (ℝ × ℝ)) [IsProbabilityMeasure μb]
    (hjb : TendstoInDistribution (fun k (x : Fin (φ k) → ℝ) =>
      (Zf (φ k) x, (√(φ k : ℝ))⁻¹ * ∑ i, g (x i))) atTop id (fun k => sampleLaw P (φ k)) μb)
    (c : ℝ) (L : Measure ℝ) [IsProbabilityMeasure L]
    (hregs : ∀ s : ℝ, TendstoInDistribution Zf atTop id
      (fun n => sampleLaw (pathLaw P (s • h) n) n) (L.map (· + s * c))) (t : ℝ) :
    ‖charFun (μb.map fun p : ℝ × ℝ => p.1 - p.2) t -
      cexp (t ^ 2 * (c ^ 2 / ∫ x, h x ^ 2 ∂P) / 2) * charFun L t‖ ≤
      |t| * √(∫ x, (c / (∫ y, h y ^ 2 ∂P) * h x - g x) ^ 2 ∂P) := by
  set σ2 := ∫ x, h x ^ 2 ∂P with hσ2
  set a := c / σ2 with ha
  set Sg : ∀ n : ℕ, (Fin n → ℝ) → ℝ := fun n x => (√(n : ℝ))⁻¹ * ∑ i, g (x i) with hSg
  set D : ∀ n : ℕ, (Fin n → ℝ) → ℝ := fun n x => (√(n : ℝ))⁻¹ * ∑ i, h (x i) with hD
  have hSgm : ∀ n, Measurable (Sg n) := fun n =>
    (Finset.measurable_sum _ fun i _ => hgm.comp (measurable_pi_apply i)).const_mul _
  have hDm : ∀ n, Measurable (D n) := fun n =>
    (Finset.measurable_sum _ fun i _ => hh.1.comp (measurable_pi_apply i)).const_mul _
  set Y : ∀ k, (Fin (φ k) → ℝ) → (ℝ × ℝ) × ℝ :=
    fun k x => ((Zf (φ k) x, Sg (φ k) x), D (φ k) x) with hY
  have hYm : ∀ k, Measurable (Y k) := fun k => ((hZm _).prodMk (hSgm _)).prodMk (hDm _)
  have hDc : TendstoInDistribution (fun k => D (φ k)) atTop id (fun k => sampleLaw P (φ k))
      (gaussianReal 0 σ2.toNNReal) :=
    conv_tendstoInDistribution_subseq (lan_score_clt hh) hφ.tendsto_atTop
  set ρ : ℕ → ProbabilityMeasure ((ℝ × ℝ) × ℝ) :=
    fun k => ⟨(sampleLaw P (φ k)).map (Y k), inferInstance⟩ with hρ
  have hT : IsTightMeasureSet {((ν : ProbabilityMeasure ((ℝ × ℝ) × ℝ)) :
      Measure ((ℝ × ℝ) × ℝ)) | ν ∈ range ρ} := by
    have t1 := Core.isTightMeasureSet_range_of_tendsto hjb.tendsto
    have t2 := Core.isTightMeasureSet_range_of_tendsto hDc.tendsto
    refine IsTightMeasureSet.prodMk (t1.subset ?_) (t2.subset ?_)
    · rintro _ ⟨_, ⟨ν, ⟨k, rfl⟩, rfl⟩, rfl⟩
      refine ⟨_, ⟨k, rfl⟩, ?_⟩
      simp only [ρ, Measure.fst]
      change (sampleLaw P (φ k)).map (fun x => (Zf (φ k) x, Sg (φ k) x)) =
        ((sampleLaw P (φ k)).map (Y k)).map Prod.fst
      rw [Measure.map_map measurable_fst (hYm k)]
      rfl
    · rintro _ ⟨_, ⟨ν, ⟨k, rfl⟩, rfl⟩, rfl⟩
      refine ⟨_, ⟨k, rfl⟩, ?_⟩
      simp only [ρ, Measure.snd]
      change (sampleLaw P (φ k)).map (D (φ k)) = ((sampleLaw P (φ k)).map (Y k)).map Prod.snd
      rw [Measure.map_map measurable_snd (hYm k)]
      rfl
  obtain ⟨ν, -, ψ, hψ, hψlim⟩ := (isCompact_closure_of_isTightMeasureSet hT).tendsto_subseq
    (x := ρ) (fun n => subset_closure (mem_range_self n))
  have hYc : TendstoInDistribution (fun j => Y (ψ j)) atTop id
      (fun j => sampleLaw P (φ (ψ j))) (ν : Measure ((ℝ × ℝ) × ℝ)) := by
    refine ⟨fun j => (hYm _).aemeasurable, aemeasurable_id, ?_⟩
    have e : (⟨(ν : Measure ((ℝ × ℝ) × ℝ)).map id, inferInstance⟩ :
        ProbabilityMeasure ((ℝ × ℝ) × ℝ)) = ν := ProbabilityMeasure.toMeasure_injective (by simp)
    rw [e]
    exact hψlim
  have hφψ : StrictMono (fun j => φ (ψ j)) := hφ.comp hψ
  -- the pair `(z, δ)` and Le Cam's third lemma
  set νp : Measure (ℝ × ℝ) := (ν : Measure ((ℝ × ℝ) × ℝ)).map fun q => (q.1.1, q.2) with hνp
  have hpair : TendstoInDistribution (fun j (x : Fin (φ (ψ j)) → ℝ) =>
      (Zf (φ (ψ j)) x, (√(φ (ψ j) : ℝ))⁻¹ * ∑ i, h (x i))) atTop id
      (fun j => sampleLaw P (φ (ψ j))) νp :=
    asympLin_tendstoInDistribution_id rfl
      (hYc.continuous_comp (g := fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2)) (by fun_prop))
  have hchar := conv_charFun_step hh Zf hZm hφψ νp hpair c L hregs t
  -- the first marginal is `μb`
  have hfst : (ν : Measure ((ℝ × ℝ) × ℝ)).map Prod.fst = μb := by
    have h1 := hYc.continuous_comp (g := Prod.fst) continuous_fst
    have h2 := conv_tendstoInDistribution_subseq hjb hψ.tendsto_atTop
    have := tendstoInDistribution_unique (fun j => Prod.fst ∘ Y (ψ j)) h1 h2
    simpa using this
  -- the law of `a δ - v`
  have hgh2 : MemLp (fun x => a * h x - g x) 2 P := ((hh.memLp 2).const_mul a).sub hg2
  have hgh0 : ∫ x, (a * h x - g x) ∂P = 0 := by
    rw [integral_sub ((hh.memLp 2).integrable one_le_two |>.const_mul a)
      (hg2.integrable one_le_two), integral_const_mul, hh.2.2, hg0]
    simp
  have hlaw : (ν : Measure ((ℝ × ℝ) × ℝ)).map (fun q => a * q.2 - q.1.2) =
      gaussianReal 0 (∫ x, (a * h x - g x) ^ 2 ∂P).toNNReal := by
    have h1 := hYc.continuous_comp (g := fun q : (ℝ × ℝ) × ℝ => a * q.2 - q.1.2) (by fun_prop)
    have h2 := conv_tendstoInDistribution_subseq (asympLin_clt_sample (P := P)
      (fun x => a * h x - g x) ((hh.1.const_mul a).sub hgm) hgh2 hgh0) hφψ.tendsto_atTop
    have h2' : TendstoInDistribution (fun j => (fun q : (ℝ × ℝ) × ℝ => a * q.2 - q.1.2) ∘ Y (ψ j))
        atTop id (fun j => sampleLaw P (φ (ψ j)))
        (gaussianReal 0 (∫ x, (a * h x - g x) ^ 2 ∂P).toNNReal) := by
      refine h2.congr (fun j => ae_of_all _ fun x => ?_) (ae_of_all _ fun _ => rfl)
      simp only [Function.comp_apply, hY, hSg, hD]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    have := tendstoInDistribution_unique _ h1 h2'
    simpa using this
  -- compare the two characteristic functions
  have hμb : μb.map (fun p : ℝ × ℝ => p.1 - p.2) =
      (ν : Measure ((ℝ × ℝ) × ℝ)).map (fun q => q.1.1 - q.1.2) := by
    rw [← hfst, Measure.map_map (by fun_prop) measurable_fst]
    rfl
  have hνp' : νp.map (fun p : ℝ × ℝ => p.1 - a * p.2) =
      (ν : Measure ((ℝ × ℝ) × ℝ)).map (fun q => q.1.1 - a * q.2) := by
    rw [hνp, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [← hchar, hμb, hνp', charFun_apply_real, charFun_apply_real,
    integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  have hi : ∀ f : (ℝ × ℝ) × ℝ → ℝ, Measurable f →
      Integrable (fun q => cexp (t * f q * I)) (ν : Measure ((ℝ × ℝ) × ℝ)) := fun f hf =>
    (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (ae_of_all _ fun q => (conv_norm_cexp_mul_I t (f q)).le)
  rw [← integral_sub (hi _ (by fun_prop)) (hi _ (by fun_prop))]
  have hpt : ∀ q : (ℝ × ℝ) × ℝ, ‖cexp (t * ↑(q.1.1 - q.1.2) * I) - cexp (t * ↑(q.1.1 - a * q.2) * I)‖
      = ‖cexp (t * ↑(a * q.2 - q.1.2) * I) - 1‖ := by
    intro q
    have e : cexp (t * ↑(q.1.1 - q.1.2) * I) =
        cexp (t * ↑(q.1.1 - a * q.2) * I) * cexp (t * ↑(a * q.2 - q.1.2) * I) := by
      rw [← Complex.exp_add]
      push_cast
      ring_nf
    rw [e, ← mul_sub_one, norm_mul, conv_norm_cexp_mul_I, one_mul]
  have hv0 : 0 ≤ ∫ x, (a * h x - g x) ^ 2 ∂P := integral_nonneg fun x => sq_nonneg _
  calc ‖∫ q, (cexp (t * ↑(q.1.1 - q.1.2) * I) - cexp (t * ↑(q.1.1 - a * q.2) * I))
        ∂(ν : Measure ((ℝ × ℝ) × ℝ))‖
      ≤ ∫ q, ‖cexp (t * ↑(a * q.2 - q.1.2) * I) - 1‖ ∂(ν : Measure ((ℝ × ℝ) × ℝ)) := by
        refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
        exact integral_congr_ae (ae_of_all _ hpt)
    _ = ∫ u, ‖cexp (t * u * I) - 1‖ ∂((ν : Measure ((ℝ × ℝ) × ℝ)).map
          (fun q => a * q.2 - q.1.2)) :=
        (integral_map (φ := fun q : (ℝ × ℝ) × ℝ => a * q.2 - q.1.2)
          (f := fun u : ℝ => ‖cexp (t * u * I) - 1‖) (by fun_prop) (by fun_prop)).symm
    _ ≤ |t| * √(∫ x, (a * h x - g x) ^ 2 ∂P) := by
        rw [hlaw]
        refine (conv_integral_norm_cexp_sub_one_le _ t).trans (le_of_eq ?_)
        rw [Real.coe_toNNReal _ hv0]



/-- Letting the bounded direction `h` tend to `g` in `L²(P)`. -/
lemma conv_banach_limit {g : ℝ → ℝ} (hgm : Measurable g) (hg2 : MemLp g 2 P)
    (hg0 : ∫ x, g x ∂P = 0) (hG : 0 < ∫ x, g x ^ 2 ∂P) (A φL : ℂ) (t : ℝ)
    (hstep : ∀ h, BddScore P h → 0 < ∫ x, h x ^ 2 ∂P →
      ‖A - cexp (t ^ 2 * ((∫ x, h x * g x ∂P) ^ 2 / ∫ x, h x ^ 2 ∂P) / 2) * φL‖ ≤
        |t| * √(∫ x, ((∫ y, h y * g y ∂P) / (∫ y, h y ^ 2 ∂P) * h x - g x) ^ 2 ∂P)) :
    A = cexp (t ^ 2 * (∫ x, g x ^ 2 ∂P) / 2) * φL := by
  set G := ∫ x, g x ^ 2 ∂P with hGdef
  have hex : ∀ m : ℕ, ∃ h, BddScore P h ∧ ∫ x, (g x - h x) ^ 2 ∂P < 1 / ((m : ℝ) + 1) :=
    fun m => conv_exists_bddScore_close hgm hg2 hg0 (by positivity)
  choose H hH hHe using hex
  set X : ℕ → ℝ := fun m => ∫ x, H m x * g x ∂P with hX
  set Y : ℕ → ℝ := fun m => ∫ x, H m x ^ 2 ∂P with hY
  set e : ℕ → ℝ := fun m => ∫ x, (g x - H m x) ^ 2 ∂P with he
  have hH2 : ∀ m, MemLp (H m) 2 P := fun m => (hH m).memLp 2
  have hcomb : ∀ m (α β : ℝ), ∫ x, (α * H m x + β * g x) ^ 2 ∂P =
      α ^ 2 * Y m + 2 * α * β * X m + β ^ 2 * G :=
    fun m α β => conv_integral_sq_comb (hH2 m) hg2 α β
  have he_eq : ∀ m, e m = Y m - 2 * X m + G := by
    intro m
    have h1 : ∫ x, (g x - H m x) ^ 2 ∂P = ∫ x, (-1 * H m x + 1 * g x) ^ 2 ∂P := by
      congr 1
      funext x
      ring
    rw [show e m = ∫ x, (g x - H m x) ^ 2 ∂P from rfl, h1, hcomb]
    ring
  have he0 : Tendsto e atTop (𝓝 0) :=
    squeeze_zero (fun m => integral_nonneg fun x => sq_nonneg _) (fun m => (hHe m).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hXG : Tendsto X atTop (𝓝 G) := by
    have hb : ∀ m, |X m - G| ≤ √(e m * G) := by
      intro m
      apply Real.abs_le_sqrt
      have hcs := asympLin_sq_integral_mul_le (f := fun x => H m x - g x) ((hH2 m).sub hg2) hg2
      have h1 : ∫ x, (H m x - g x) * g x ∂P = X m - G := by
        have i1 : Integrable (fun x => H m x * g x) P := (hH2 m).integrable_mul hg2
        rw [show (fun x => (H m x - g x) * g x) = fun x => H m x * g x - g x ^ 2 from
          funext fun x => by ring, integral_sub i1 hg2.integrable_sq]
      have h2 : ∫ x, (H m x - g x) ^ 2 ∂P = e m := by
        rw [show e m = ∫ x, (g x - H m x) ^ 2 ∂P from rfl]
        congr 1
        funext x
        ring
      rw [h1, h2] at hcs
      exact hcs
    have hs : Tendsto (fun m => √(e m * G)) atTop (𝓝 0) := by
      have := (he0.mul_const G).sqrt
      simpa using this
    have h0 : Tendsto (fun m => X m - G) atTop (𝓝 0) :=
      squeeze_zero_norm (fun m => by rw [Real.norm_eq_abs]; exact hb m) hs
    simpa using h0.add_const G
  have hYG : Tendsto Y atTop (𝓝 G) := by
    have hYe : Y = fun m => e m + 2 * X m - G := by
      funext m
      rw [he_eq]
      ring
    rw [hYe]
    have := (he0.add (hXG.const_mul 2)).sub_const G
    convert this using 2
    ring
  have hYpos : ∀ᶠ m in atTop, 0 < Y m := hYG.eventually (lt_mem_nhds hG)
  have hq : Tendsto (fun m => X m ^ 2 / Y m) atTop (𝓝 G) := by
    have := (hXG.pow 2).div hYG hG.ne'
    convert this using 2
    field_simp
  have ha : Tendsto (fun m => X m / Y m) atTop (𝓝 1) := by
    have := hXG.div hYG hG.ne'
    rwa [div_self hG.ne'] at this
  have hr : Tendsto (fun m => |t| * √(∫ x, (X m / Y m * H m x - g x) ^ 2 ∂P)) atTop (𝓝 0) := by
    have heq : ∀ m, ∫ x, (X m / Y m * H m x - g x) ^ 2 ∂P =
        (X m / Y m) ^ 2 * Y m - 2 * (X m / Y m) * X m + G := by
      intro m
      have h1 : ∫ x, (X m / Y m * H m x - g x) ^ 2 ∂P =
          ∫ x, (X m / Y m * H m x + (-1) * g x) ^ 2 ∂P := by
        congr 1
        funext x
        ring
      rw [h1, hcomb]
      ring
    simp_rw [heq]
    have h1 := (((ha.pow 2).mul hYG).sub ((ha.const_mul 2).mul hXG)).add_const G
    have h2 := h1.sqrt.const_mul |t|
    convert h2 using 2
    rw [show (1 : ℝ) ^ 2 * G - 2 * 1 * G + G = 0 by ring]
    simp
  have hbound : ∀ᶠ m in atTop, ‖cexp (((t ^ 2 * (X m ^ 2 / Y m) / 2 : ℝ) : ℂ)) * φL - A‖ ≤
      |t| * √(∫ x, (X m / Y m * H m x - g x) ^ 2 ∂P) := by
    filter_upwards [hYpos] with m hm
    have := hstep (H m) (hH m) hm
    rw [norm_sub_rev]
    push_cast
    exact this
  have hconv : Tendsto (fun m => cexp (((t ^ 2 * (X m ^ 2 / Y m) / 2 : ℝ) : ℂ)) * φL) atTop
      (𝓝 A) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun m => norm_nonneg _) hbound hr
  have hlim2 : Tendsto (fun m => cexp (((t ^ 2 * (X m ^ 2 / Y m) / 2 : ℝ) : ℂ)) * φL) atTop
      (𝓝 (cexp (((t ^ 2 * G / 2 : ℝ) : ℂ)) * φL)) := by
    have h1 := (hq.const_mul (t ^ 2)).div_const 2
    exact (((Complex.continuous_exp.comp Complex.continuous_ofReal).tendsto _).comp
      h1).mul_const φL
  rw [tendsto_nhds_unique hconv hlim2]
  push_cast
  ring_nf

end Banach

/-- **The convolution theorem in a separable Banach space** (
van der Vaart and Wellner 2023, Thm 3.12.2, p. 561, with the bounded tilts of §3.12.1, p. 566).
Let `ψ : ℝ → B` be Borel with `E‖ψ(X₁)‖² < ∞` and mean `0`, `n^{-1/2} ∑ ψ(x_i) ⇝ V` under `Pⁿ`,
and `√n (θ(P_{n,h}) - θ(P)) → P[hψ]` for every `h ∈ 𝓗`. Then every regular limit law `L` of an
estimator sequence (`IsRegular P θ U L`) is `V ∗ W` for a Borel probability measure `W` on `B`: the
law of `V + Ξ` with `Ξ ~ W` independent of `V`. Here `W` is the law of `z - v` under a joint
subsequential limit of `(√n (U_n - θ(P)), n^{-1/2} ∑ ψ(x_i))`. -/
theorem convolution_banach {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
    (P : Measure ℝ) [IsProbabilityMeasure P] (θ : Measure ℝ → B) (ψ : ℝ → B)
    (hψm : Measurable ψ) (hψ2 : MemLp ψ 2 P) (hψ0 : ∫ x, ψ x ∂P = 0)
    (V : Measure B) [IsProbabilityMeasure V]
    (hii : TendstoInDistribution (fun (n : ℕ) (x : Fin n → ℝ) => (√(n : ℝ))⁻¹ • ∑ i, ψ (x i))
      atTop id (fun n => sampleLaw P n) V)
    (hiii : ∀ h, BddScore P h → Tendsto (fun n : ℕ => √(n : ℝ) • (θ (pathLaw P h n) - θ P))
      atTop (𝓝 (∫ x, h x • ψ x ∂P)))
    (U : ∀ n, (Fin n → ℝ) → B) (L : Measure B) [IsProbabilityMeasure L]
    (hreg : IsRegular P θ U L) :
    ∃ W : Measure B, IsProbabilityMeasure W ∧ L = V ∗ W := by
  set Z : ∀ n : ℕ, (Fin n → ℝ) → B := fun n x => √(n : ℝ) • (U n x - θ P) with hZdef
  set S : ∀ n : ℕ, (Fin n → ℝ) → B := fun n x => (√(n : ℝ))⁻¹ • ∑ i, ψ (x i) with hSdef
  have hZm : ∀ n, Measurable (Z n) := fun n => ((hreg.1 n).sub_const _).const_smul _
  have hSm : ∀ n, Measurable (S n) := fun n =>
    (Finset.measurable_sum _ fun i _ => hψm.comp (measurable_pi_apply i)).const_smul _
  have hZ : TendstoInDistribution Z atTop id (fun n => sampleLaw P n) L := by
    simpa only [conv_pathLaw_zero] using hreg.2 0 (conv_bddScore_zero P)
  -- a joint subsequential limit of `(Z_n, S_n)` (Prokhorov)
  set ρ : ℕ → ProbabilityMeasure (B × B) :=
    fun n => ⟨(sampleLaw P n).map (fun x => (Z n x, S n x)), inferInstance⟩ with hρdef
  have hT : IsTightMeasureSet {((ν : ProbabilityMeasure (B × B)) : Measure (B × B)) |
      ν ∈ range ρ} := by
    have t1 := Core.isTightMeasureSet_range_of_tendsto hZ.tendsto
    have t2 := Core.isTightMeasureSet_range_of_tendsto hii.tendsto
    refine IsTightMeasureSet.prodMk (t1.subset ?_) (t2.subset ?_)
    · rintro _ ⟨_, ⟨ν, ⟨n, rfl⟩, rfl⟩, rfl⟩
      refine ⟨_, ⟨n, rfl⟩, ?_⟩
      simp only [ρ, Measure.fst]
      change (sampleLaw P n).map (Z n) =
        ((sampleLaw P n).map (fun x => (Z n x, S n x))).map Prod.fst
      rw [Measure.map_map measurable_fst ((hZm n).prodMk (hSm n))]
      rfl
    · rintro _ ⟨_, ⟨ν, ⟨n, rfl⟩, rfl⟩, rfl⟩
      refine ⟨_, ⟨n, rfl⟩, ?_⟩
      simp only [ρ, Measure.snd]
      change (sampleLaw P n).map (S n) =
        ((sampleLaw P n).map (fun x => (Z n x, S n x))).map Prod.snd
      rw [Measure.map_map measurable_snd ((hZm n).prodMk (hSm n))]
      rfl
  obtain ⟨μ₀, -, φ, hφ, hφlim⟩ := (isCompact_closure_of_isTightMeasureSet hT).tendsto_subseq
    (x := ρ) (fun n => subset_closure (mem_range_self n))
  have hjoint : TendstoInDistribution (fun k (x : Fin (φ k) → ℝ) => (Z (φ k) x, S (φ k) x))
      atTop id (fun k => sampleLaw P (φ k)) (μ₀ : Measure (B × B)) := by
    refine ⟨fun k => ((hZm _).prodMk (hSm _)).aemeasurable, aemeasurable_id, ?_⟩
    have e : (⟨(μ₀ : Measure (B × B)).map id, inferInstance⟩ : ProbabilityMeasure (B × B)) =
        μ₀ := ProbabilityMeasure.toMeasure_injective (by simp)
    rw [e]
    exact hφlim
  have hfst : (μ₀ : Measure (B × B)).map Prod.fst = L := by
    have h1 := hjoint.continuous_comp (g := Prod.fst) continuous_fst
    have h2 := conv_tendstoInDistribution_subseq hZ hφ.tendsto_atTop
    have := tendstoInDistribution_unique
      (fun k => Prod.fst ∘ fun x : Fin (φ k) → ℝ => (Z (φ k) x, S (φ k) x)) h1 h2
    simpa using this
  have hsnd : (μ₀ : Measure (B × B)).map Prod.snd = V := by
    have h1 := hjoint.continuous_comp (g := Prod.snd) continuous_snd
    have h2 := conv_tendstoInDistribution_subseq hii hφ.tendsto_atTop
    have := tendstoInDistribution_unique
      (fun k => Prod.snd ∘ fun x : Fin (φ k) → ℝ => (Z (φ k) x, S (φ k) x)) h1 h2
    simpa using this
  refine ⟨(μ₀ : Measure (B × B)).map fun p => p.1 - p.2, inferInstance, ?_⟩
  apply Measure.ext_of_charFunDual
  funext b
  rw [charFunDual_conv, charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    charFunDual_eq_charFun_map_one, asympLin_map_dual hψm hψ2 hψ0 V hii b, charFun_gaussianReal]
  set g : ℝ → ℝ := fun x => b (ψ x) with hgdef
  have hgm : Measurable g := b.continuous.measurable.comp hψm
  have hg2 : MemLp g 2 P := b.comp_memLp' hψ2
  have hg0 : ∫ x, g x ∂P = 0 := by
    rw [hgdef, b.integral_comp_comm (hψ2.integrable one_le_two), hψ0, map_zero]
  set μb : Measure (ℝ × ℝ) := (μ₀ : Measure (B × B)).map fun p => (b p.1, b p.2) with hμb
  have hWb : ((μ₀ : Measure (B × B)).map fun p => p.1 - p.2).map b =
      μb.map fun p : ℝ × ℝ => p.1 - p.2 := by
    rw [hμb, Measure.map_map b.continuous.measurable (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext p
    simp [map_sub]
  have hLb : L.map b = μb.map Prod.fst := by
    rw [← hfst, hμb, Measure.map_map b.continuous.measurable measurable_fst,
      Measure.map_map measurable_fst (by fun_prop)]
    rfl
  have hVb : μb.map Prod.snd = gaussianReal 0 (∫ x, g x ^ 2 ∂P).toNNReal := by
    rw [← asympLin_map_dual hψm hψ2 hψ0 V hii b, ← hsnd, hμb,
      Measure.map_map b.continuous.measurable measurable_snd,
      Measure.map_map measurable_snd (by fun_prop)]
    rfl
  rw [hWb]
  rcases (integral_nonneg fun x => sq_nonneg (g x) : (0 : ℝ) ≤ ∫ x, g x ^ 2 ∂P).lt_or_eq
    with hG | hG
  · have hjb : TendstoInDistribution (fun k (x : Fin (φ k) → ℝ) =>
        (b (Z (φ k) x), (√(φ k : ℝ))⁻¹ * ∑ i, g (x i))) atTop id
        (fun k => sampleLaw P (φ k)) μb := by
      have h1 := hjoint.continuous_comp (g := fun p : B × B => (b p.1, b p.2)) (by fun_prop)
      have h2 := asympLin_tendstoInDistribution_id (ν := μb) rfl h1
      refine h2.congr (fun k => ae_of_all _ fun x => ?_) (ae_of_all _ fun _ => rfl)
      simp only [Function.comp_apply, hSdef, map_smul, map_sum, smul_eq_mul, hgdef]
    have key := conv_banach_limit hgm hg2 hg0 hG _ (charFun (L.map b) 1) 1
      (fun h hh _ => by
        set c := ∫ x, h x * g x ∂P with hc
        have hregs : ∀ s : ℝ, TendstoInDistribution (fun n x => b (Z n x)) atTop id
            (fun n => sampleLaw (pathLaw P (s • h) n) n) ((L.map b).map (· + s * c)) := by
          intro s
          have hr := hreg.2 _ (hh.smul s)
          have h1 := asympLin_tendstoInDistribution_id (ν := L.map b) rfl
            (hr.continuous_comp b.continuous)
          have hlim : b (∫ x, (s • h) x • ψ x ∂P) = s * c := by
            rw [asympLin_dual_integral_smul hψ2 (hh.smul s) b, hc, ← integral_const_mul]
            congr 1
            funext x
            simp only [Pi.smul_apply, smul_eq_mul, hgdef]
            ring
          refine conv_recentre _ _ (fun n => b.continuous.measurable.comp (hZm n))
            (fun n => b (√(n : ℝ) • (θ (pathLaw P (s • h) n) - θ P))) ?_ (fun n x => ?_) _ h1
          · rw [← hlim]
            exact (b.continuous.tendsto _).comp (hiii _ (hh.smul s))
          · simp only [Function.comp_apply, hZdef, ← map_add, ← smul_add]
            congr 2
            abel
        exact conv_banach_step hh hgm hg2 hg0 (fun n x => b (Z n x))
          (fun n => b.continuous.measurable.comp (hZm n)) hφ μb hjb c (L.map b) hregs 1)
    rw [key, ← mul_assoc, ← Complex.exp_add, Real.coe_toNNReal _ hG.le]
    symm
    convert one_mul (charFun (L.map b) 1) using 2
    rw [← Complex.exp_zero]
    congr 1
    push_cast
    ring
  · have hG' : gaussianReal 0 (∫ x, g x ^ 2 ∂P).toNNReal = Measure.dirac 0 := by
      rw [← hG]
      simp [gaussianReal_zero_var]
    have hae : ∀ᵐ p ∂μb, p.2 = 0 := by
      have h0 : ∀ᵐ y ∂(μb.map Prod.snd), y = 0 := by
        rw [hVb, hG']
        exact (ae_dirac_iff (measurableSet_singleton 0)).2 rfl
      exact ae_of_ae_map measurable_snd.aemeasurable h0
    have hmap : μb.map (fun p : ℝ × ℝ => p.1 - p.2) = μb.map Prod.fst :=
      Measure.map_congr (hae.mono fun p hp => by simp [hp])
    rw [hmap, ← hLb, ← hG]
    simp

end QuantileProcess.IntegratedQuantile
