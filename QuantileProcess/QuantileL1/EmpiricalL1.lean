/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.QuantileL1.QuantileMap
import QuantileProcess.Core.CLT.L1Pregaussian
import QuantileProcess.Core.Empirical.Sample
import QuantileProcess.Core.Empirical.Cdf
import QuantileProcess.Core.Spaces.Separable

/-!
# The empirical process in `L¹(ℝ)` (Lemma 3.2, first part)

Let `F` be a cdf with `∫ √(F(1 - F)) < ∞`; by Lemma A.2 this integral equals
`∫_0^1 √(u(1 - u)) dQ(u)`, the integral in Property Q (`lintegral_sqrt_lsMeasure`).

* `indKer F x = 1(x ≤ ·) - F`, an element of `L¹(ℝ)` (`memLp_indKer`), and its class
  `embKer hF hPQ x`; `x ↦ embKer x` is `1`-Lipschitz (`edist_embKer`).
* `empProcL1 hF hPQ x n = n^{-1/2} ∑_{i<n} embKer (x i)`, the class of `√n (F_n - F)` for
  `n ≥ 1` (`coeFn_empProcL1`).
* `exists_tendstoInDistribution_empProcL1`: for an i.i.d. sample from a law with cdf `F`, the
  empirical process converges in distribution in `L¹(ℝ)` to a centred Gaussian measure. This is
  the central limit theorem in `L¹` for the pregaussian kernel `1(X ≤ ·) - F`
  (`l1PregaussianCLT`), with `E (1(X ≤ s) - F(s))² = F(s)(1 - F(s))`. The identification of the
  limit with the law of `B ∘ F` for a Brownian bridge `B` is a separate step.
-/

namespace QuantileProcess.QuantileL1

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

variable {F : ℝ → ℝ}

/-! ### Indicator differences -/

theorem enorm_ite_sub_ite_eq (a b s : ℝ) :
    ‖(if a ≤ s then (1 : ℝ) else 0) - (if b ≤ s then 1 else 0)‖ₑ =
      (Ico (min a b) (max a b)).indicator 1 s := by
  by_cases h1 : a ≤ s <;> by_cases h2 : b ≤ s
  · have : s ∉ Ico (min a b) (max a b) := fun h => absurd h.2 (not_lt.mpr (max_le h1 h2))
    simp [h1, h2, this]
  · have : s ∈ Ico (min a b) (max a b) :=
      ⟨(min_le_left _ _).trans h1, lt_max_of_lt_right (not_le.mp h2)⟩
    simp [h1, h2, this]
  · have : s ∈ Ico (min a b) (max a b) :=
      ⟨(min_le_right _ _).trans h2, lt_max_of_lt_left (not_le.mp h1)⟩
    simp [h1, h2, this]
  · have : s ∉ Ico (min a b) (max a b) := fun h =>
      absurd h.1 (not_le.mpr (lt_min (not_le.mp h1) (not_le.mp h2)))
    simp [h1, h2, this]

theorem lintegral_enorm_ite_sub_ite (a b : ℝ) :
    ∫⁻ s, ‖(if a ≤ s then (1 : ℝ) else 0) - (if b ≤ s then 1 else 0)‖ₑ = ENNReal.ofReal |a - b| := by
  rw [lintegral_congr (enorm_ite_sub_ite_eq a b), lintegral_indicator_one measurableSet_Ico,
    Real.volume_Ico, max_sub_min_eq_abs, abs_sub_comm]

theorem measurable_ite_le (a : ℝ) : Measurable fun s : ℝ => if a ≤ s then (1 : ℝ) else 0 :=
  Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
    measurable_const

theorem integrable_ite_sub_ite (a b : ℝ) :
    Integrable fun s : ℝ => (if a ≤ s then (1 : ℝ) else 0) - (if b ≤ s then 1 else 0) :=
  ⟨((measurable_ite_le a).sub (measurable_ite_le b)).aestronglyMeasurable, by
    rw [HasFiniteIntegral, lintegral_enorm_ite_sub_ite]; exact ENNReal.ofReal_lt_top⟩

/-! ### Property Q in terms of `F` -/

/-- `∫_0^1 √(u(1 - u)) dQ(u) = ∫ √(F(1 - F))` (Lemma A.2). -/
theorem lintegral_sqrt_lsMeasure (hF : IsCDF F) :
    ∫⁻ u, ENNReal.ofReal √(u * (1 - u)) ∂(lsMeasure F) =
      ∫⁻ x, ENNReal.ofReal √(F x * (1 - F x)) := by
  have hm : Measurable fun u : ℝ => ENNReal.ofReal √(u * (1 - u)) :=
    (Real.continuous_sqrt.comp (continuous_id.mul (continuous_const.sub continuous_id))).measurable.ennreal_ofReal
  rw [hF.lintegral_lsMeasure hm]
  refine setLIntegral_eq_of_support_subset fun x hx => ?_
  by_contra hxs
  apply hx
  have h01 : F x = 0 ∨ F x = 1 := by
    rcases (hF.nonneg x).eq_or_lt with h | h
    · exact Or.inl h.symm
    rcases (hF.le_one x).eq_or_lt with h' | h'
    · exact Or.inr h'
    exact absurd ⟨h, h'⟩ hxs
  rcases h01 with h | h <;> simp [h]

/-- With `c = Q(1/2)`, `|1(c ≤ s) - F(s)| ≤ 2 √(F(s)(1 - F(s)))`. -/
theorem abs_ite_sub_le (hF : IsCDF F) (s : ℝ) :
    |(if quantileFn F (1 / 2) ≤ s then (1 : ℝ) else 0) - F s| ≤ 2 * √(F s * (1 - F s)) := by
  have hu : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have h0 := hF.nonneg s
  have h1 := hF.le_one s
  have hy0 : 0 ≤ F s * (1 - F s) := mul_nonneg h0 (by linarith)
  have hy1 : F s * (1 - F s) ≤ 1 := by nlinarith [sq_nonneg (F s - 1 / 2)]
  have hy : F s * (1 - F s) ≤ √(F s * (1 - F s)) := by
    rw [Real.le_sqrt hy0 hy0]
    nlinarith [mul_nonneg hy0 (sub_nonneg.mpr hy1)]
  by_cases h : quantileFn F (1 / 2) ≤ s
  · have hs : 1 / 2 ≤ F s := (hF.le_apply_iff_quantileFn_le hu).mpr h
    rw [ite_eq_left h, abs_of_nonneg (by linarith)]
    nlinarith
  · have hs : F s < 1 / 2 := by
      by_contra hh
      exact h ((hF.le_apply_iff_quantileFn_le hu).mp (not_lt.mp hh))
    rw [ite_eq_right h, zero_sub, abs_neg, abs_of_nonneg h0]
    nlinarith

theorem integrable_sqrt_of_lintegral (hF : IsCDF F)
    (hPQ : ∫⁻ x, ENNReal.ofReal √(F x * (1 - F x)) < ∞) :
    Integrable fun x => 2 * √(F x * (1 - F x)) := by
  have hm : Measurable fun x => 2 * √(F x * (1 - F x)) :=
    measurable_const.mul (Real.continuous_sqrt.measurable.comp
      (hF.measurable.mul (measurable_const.sub hF.measurable)))
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  calc ∫⁻ x, ‖2 * √(F x * (1 - F x))‖ₑ = ∫⁻ x, 2 * ENNReal.ofReal √(F x * (1 - F x)) := by
        refine lintegral_congr fun x => ?_
        rw [Real.enorm_of_nonneg (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_ofNat]
    _ = 2 * ∫⁻ x, ENNReal.ofReal √(F x * (1 - F x)) :=
        lintegral_const_mul _ (Real.continuous_sqrt.measurable.comp
          (hF.measurable.mul (measurable_const.sub hF.measurable))).ennreal_ofReal
    _ < ∞ := ENNReal.mul_lt_top (by norm_num) hPQ

/-! ### The kernel `1(x ≤ ·) - F` -/

/-- `1(x ≤ s) - F(s)`. -/
noncomputable def indKer (F : ℝ → ℝ) (x s : ℝ) : ℝ := (if x ≤ s then 1 else 0) - F s

theorem memLp_indKer (hF : IsCDF F) (hPQ : ∫⁻ x, ENNReal.ofReal √(F x * (1 - F x)) < ∞)
    (x : ℝ) : MemLp (indKer F x) 1 volume := by
  rw [memLp_one_iff_integrable]
  have h2 : Integrable fun s => (if quantileFn F (1 / 2) ≤ s then (1 : ℝ) else 0) - F s :=
    (integrable_sqrt_of_lintegral hF hPQ).mono'
      ((measurable_ite_le _).sub hF.measurable).aestronglyMeasurable
      (ae_of_all _ fun s => by rw [Real.norm_eq_abs]; exact abs_ite_sub_le hF s)
  refine ((integrable_ite_sub_ite x (quantileFn F (1 / 2))).add h2).congr
    (ae_of_all _ fun s => ?_)
  simp only [indKer, Pi.add_apply]
  ring

/-- The class of `1(x ≤ ·) - F` in `L¹(ℝ)`. -/
noncomputable def embKer (hF : IsCDF F) (hPQ : ∫⁻ x, ENNReal.ofReal √(F x * (1 - F x)) < ∞)
    (x : ℝ) : L1Real :=
  (memLp_indKer hF hPQ x).toLp _

variable (hF : IsCDF F) (hPQ : ∫⁻ x, ENNReal.ofReal √(F x * (1 - F x)) < ∞)

include hF hPQ in
theorem edist_embKer (x y : ℝ) : edist (embKer hF hPQ x) (embKer hF hPQ y) = edist x y := by
  rw [embKer, embKer, Lp.edist_toLp_toLp, eLpNorm_one_eq_lintegral_enorm
    ((memLp_indKer hF hPQ x).aestronglyMeasurable.sub (memLp_indKer hF hPQ y).aestronglyMeasurable), edist_dist,
    Real.dist_eq, ← lintegral_enorm_ite_sub_ite]
  refine lintegral_congr fun s => ?_
  simp only [Pi.sub_apply, indKer]
  congr 1
  ring

include hF hPQ in
theorem continuous_embKer : Continuous (embKer hF hPQ) :=
  (LipschitzWith.of_edist_le fun x y => (edist_embKer hF hPQ x y).le).continuous

/-- The empirical process in `L¹(ℝ)`: `n^{-1/2} ∑_{i<n} [1(x_i ≤ ·) - F]`. -/
noncomputable def empProcL1 (x : ℕ → ℝ) (n : ℕ) : L1Real :=
  (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, embKer hF hPQ (x i)

include hF hPQ in
/-- `empProcL1 x n` is the class of `√n (F_n - F)` for `n ≥ 1`. -/
theorem coeFn_empProcL1 (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    (empProcL1 hF hPQ x n : ℝ → ℝ) =ᵐ[volume] fun s => √(n : ℝ) * (empCdf x n s - F s) := by
  have hsum := Lp.coeFn_finsetSum (μ := volume) (p := 1) (Finset.range n)
    (fun i => embKer hF hPQ (x i))
  have hall : ∀ᵐ s ∂volume, ∀ i ∈ Finset.range n, (embKer hF hPQ (x i) : ℝ → ℝ) s =
      indKer F (x i) s := by
    exact (Filter.eventually_all_finset _).mpr fun i _ => MemLp.coeFn_toLp _
  filter_upwards [Lp.coeFn_smul (√(n : ℝ))⁻¹ (∑ i ∈ Finset.range n, embKer hF hPQ (x i)), hsum,
    hall] with s h1 h2 h3
  rw [empProcL1, h1, Pi.smul_apply, h2, Finset.sum_apply, Finset.sum_congr rfl h3]
  simp only [indKer, empCdf, smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn'.le
  have hs0 : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn'
  obtain ⟨r, hr, hrn⟩ : ∃ r : ℝ, 0 < r ∧ (n : ℝ) = r ^ 2 := ⟨√(n : ℝ), hs0, hs.symm⟩
  rw [hrn, Real.sqrt_sq hr.le]
  field_simp

include hF hPQ in
theorem measurable_empProcL1 {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (n : ℕ) :
    Measurable fun ω => empProcL1 hF hPQ (fun i => X i ω) n := by
  unfold empProcL1
  exact (Finset.measurable_sum (Finset.range n) fun i _ =>
    (continuous_embKer hF hPQ).measurable.comp (hX i)).const_smul (√(n : ℝ))⁻¹

/-! ### The central limit theorem -/

/-- `E (1(X ≤ s) - F(s))² = F(s)(1 - F(s))`. -/
theorem lintegral_indKer_sq (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) :
    ∫⁻ y, ENNReal.ofReal (indKer (cdf μ) y s ^ 2) ∂μ =
      ENNReal.ofReal (cdf μ s * (1 - cdf μ s)) := by
  set p := cdf μ s with hp
  have h0 : 0 ≤ p := (isCDF_cdf μ).nonneg s
  have h1 : p ≤ 1 := (isCDF_cdf μ).le_one s
  have hfun : (fun y => ENNReal.ofReal (indKer (cdf μ) y s ^ 2)) =
      fun y => (Iic s).indicator (fun _ => ENNReal.ofReal ((1 - p) ^ 2)) y +
        (Ioi s).indicator (fun _ => ENNReal.ofReal (p ^ 2)) y := by
    funext y
    by_cases hy : y ≤ s
    · have h1 : y ∈ Iic s := hy
      have h2 : y ∉ Ioi s := fun h => absurd hy (not_le.mpr h)
      rw [indicator_of_mem h1, indicator_of_notMem h2, add_zero]
      simp [indKer, hy, ← hp]
    · have h1 : y ∉ Iic s := hy
      have h2 : y ∈ Ioi s := not_le.mp hy
      rw [indicator_of_notMem h1, indicator_of_mem h2, zero_add]
      simp [indKer, hy, ← hp]
  have hIoi : μ (Ioi s) = ENNReal.ofReal (1 - p) := by
    rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, ← ofReal_cdf, ← hp,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ h0]
  rw [hfun, lintegral_add_left (measurable_const.indicator measurableSet_Iic),
    lintegral_indicator_const measurableSet_Iic, lintegral_indicator_const measurableSet_Ioi,
    hIoi, ← ofReal_cdf, ← hp, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- **Lemma 3.2**, first part, with an unidentified limit: under `∫ √(F(1 - F)) < ∞`, the
empirical process `√n (F_n - F)` converges in distribution in `L¹(ℝ)` to a centred Gaussian
measure. -/
theorem exists_tendstoInDistribution_empProcL1 {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hPQ : ∫⁻ x, ENNReal.ofReal √(cdf μ x * (1 - cdf μ x)) < ∞)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : IIDSample μ P X) :
    ∃ ν : Measure L1Real, ∃ _ : IsGaussian ν, (∀ L : StrongDual ℝ L1Real, ∫ f, L f ∂ν = 0) ∧
      TendstoInDistribution (fun n ω => empProcL1 (isCDF_cdf μ) hPQ (fun i => X i ω) n) atTop id
        (fun _ => P) ν := by
  have hF := isCDF_cdf μ
  set F := cdf μ with hFdef
  set g : ℕ → Ω → ℝ → ℝ := fun i ω s => indKer F (X i ω) s with hgdef
  have hk : Measurable fun x : ℝ => indKer F x := by
    refine measurable_pi_iff.mpr fun s => ?_
    exact (Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
      measurable_const).sub_const _
  have hgm : ∀ i, Measurable (Function.uncurry (g i)) := fun i =>
    (Measurable.ite (measurableSet_le ((hX.measurable i).comp measurable_fst) measurable_snd)
      measurable_const measurable_const).sub (hF.measurable.comp measurable_snd)
  have hind : iIndepFun g P := hX.indep.comp (fun _ x => indKer F x) fun _ => hk
  have hid : ∀ i, IdentDistrib (g i) (g 0) P P := fun i => (hX.identDistrib i).comp hk
  have hX0 := hX.measurable 0
  have hmean : ∀ᵐ s ∂(volume : Measure ℝ),
      Integrable (fun ω => g 0 ω s) P ∧ ∫ ω, g 0 ω s ∂P = 0 := by
    refine ae_of_all _ fun s => ?_
    have hms : Measurable fun y : ℝ => indKer F y s :=
      (Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
        measurable_const).sub_const _
    have hint : Integrable (fun y => indKer F y s) μ := by
      refine Integrable.of_bound hms.aestronglyMeasurable 1 (ae_of_all _ fun y => ?_)
      have := hF.nonneg s
      have := hF.le_one s
      rw [Real.norm_eq_abs, abs_le]
      simp only [indKer]
      split_ifs <;> constructor <;> linarith
    have hmap : P.map (X 0) = μ := hX.map_eq
    refine ⟨?_, ?_⟩
    · have hint' : Integrable (fun y => indKer F y s) (P.map (X 0)) := by rw [hmap]; exact hint
      exact (integrable_map_measure hms.aestronglyMeasurable hX0.aemeasurable).mp hint'
    · have : ∫ ω, g 0 ω s ∂P = ∫ y, indKer F y s ∂μ := by
        rw [← hmap, integral_map hX0.aemeasurable hms.aestronglyMeasurable]
      rw [this]
      have e : (fun y => indKer F y s) = fun y => (Iic s).indicator (fun _ => (1 : ℝ)) y - F s := by
        funext y
        by_cases hy : y ≤ s
        · simp [indKer, hy]
        · simp [indKer, hy]
      rw [e, integral_sub ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
        (integrable_const _), integral_indicator_const _ measurableSet_Iic, integral_const,
        probReal_univ, one_smul, smul_eq_mul, mul_one, ← cdf_eq_real, sub_self]
  have hpg : ∫⁻ s, (∫⁻ ω, ENNReal.ofReal (g 0 ω s ^ 2) ∂P) ^ ((1 : ℝ) / 2) < ∞ := by
    refine lt_of_eq_of_lt ?_ hPQ
    refine lintegral_congr fun s => ?_
    have hms : Measurable fun y : ℝ => ENNReal.ofReal (indKer F y s ^ 2) :=
      (((Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
        measurable_const).sub_const _).pow_const 2).ennreal_ofReal
    have : ∫⁻ ω, ENNReal.ofReal (g 0 ω s ^ 2) ∂P = ENNReal.ofReal (F s * (1 - F s)) := by
      have e2 : ∫⁻ y, ENNReal.ofReal (indKer F y s ^ 2) ∂(P.map (X 0)) =
          ∫⁻ y, ENNReal.ofReal (indKer F y s ^ 2) ∂μ := by rw [hX.map_eq]
      rw [← lintegral_indKer_sq μ s, ← e2, lintegral_map hms hX0]
    rw [this, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (hF.nonneg s)
      (by linarith [hF.le_one s])) (by norm_num), ← Real.sqrt_eq_rpow]
  obtain ⟨ν, hν, hν0, hconv⟩ := l1PregaussianCLT P volume g hgm hind hid hmean hpg
    (fun i ω => memLp_indKer hF hPQ (X i ω))
  exact ⟨ν, hν, hν0, hconv⟩

end QuantileProcess.QuantileL1
