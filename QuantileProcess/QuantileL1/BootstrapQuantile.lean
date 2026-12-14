/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.QuantileL1.BootstrapL1
import QuantileProcess.QuantileL1.LowerBound
import QuantileProcess.Core.Delta.MixtureRemainder

/-!
# The bootstrap quantile process in `L¹(0, 1)` (Theorem 3.1, final assertion)

For Efron's bootstrap with index maps `I : Fin n → Fin n`, let `F_n^*` be the empirical cdf of the
resample `X_{I_1}, …, X_{I_n}` and `Q_n^* = (F_n^*)⁻¹`. The bootstrap quantile process is
`√n (Q_n^* - Q_n)` (`quantBootL1`, the class in `L¹(0, 1)`).

`tendstoInMeasure_dBL_quantBootL1` (**Theorem 3.1**, final assertion): under Property Q,
`√n (Q_n^* - Q_n) → -q B` in `L¹(0, 1)` conditionally on the data in probability, that is,
`d_BL(𝓛*(√n (Q_n^* - Q_n)), 𝓛(φ'(B ∘ F))) → 0` in probability, where `𝓛*` is the conditional law
given the data (the uniform law over the `n^n` index maps) and `φ'(B ∘ F)` is the class of `-qB`
(`coeFn_derivMap_bridgeL1`).

The proof is the conditional delta method in probability (van der Vaart 1998, Thm 23.9),
carried out for this map. Per sample,
`d_BL(𝓛*(√n (Q_n^* - Q_n)), ν ∘ φ'⁻¹) ≤ E*[2 ∧ e_n] + r_n + (‖φ'‖ + 1) d_BL(𝓛*(√n (F_n^* - F_n)), ν)`
(`dBL_quantBootL1_le`), where `e_n` is the delta-method remainder at the bootstrap cdf `F_n^*` and
`r_n` the one at `F_n`:

* the last term tends to `0` almost surely (Lemma 3.2, bootstrap part);
* `r_n → 0` in probability (Theorem 3.1, second assertion);
* `E E*[2 ∧ e_n] → 0` (`tendsto_integral_avg_min_two`), because the mixtures of the conditional
  laws of `√n (F_n^* - F) = √n (F_n - F) + √n (F_n^* - F_n)` converge to the law of
  `B₁ ∘ F + B₂ ∘ F` (independent copies), which lies in `T_F`, where Theorem 2.1 applies.
-/

namespace QuantileProcess.QuantileL1

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal BoundedContinuousFunction

section Deterministic

variable {F q : ℝ → ℝ} (hF : IsCDF F) (hPQ : ∫⁻ x, ENNReal.ofReal √(F x * (1 - F x)) < ∞)

theorem goodSample_resample {x : ℕ → ℝ} {n : ℕ} (h : GoodSample F x n) (I : Fin n → Fin n) :
    GoodSample F (resample x n I) n :=
  ⟨h.1, fun i hi => by simp only [resample, dite_eq_left hi]; exact h.2 _ (I ⟨i, hi⟩).2⟩

/-- The bootstrap cdf `F_n^*` as a point of the domain of the quantile map. -/
noncomputable def bootT (x : ℕ → ℝ) (n : ℕ) (I : Fin n → Fin n) : pertDom F :=
  empT hF hPQ (resample x n I) n

/-- The bootstrap quantile process `√n [Q_n^* - Q_n] ∈ L¹(0, 1)`. -/
noncomputable def quantBootL1 (x : ℕ → ℝ) (n : ℕ) (I : Fin n → Fin n) : L1Unit :=
  √(n : ℝ) • (quantMap F (bootT hF hPQ x n I) - quantMap F (empT hF hPQ x n))

/-- The bootstrap empirical process `√n (F_n^* - F_n) = n^{-1/2} ∑_j (1(x_{I_j} ≤ ·) - 1(x_j ≤ ·))`
of Lemma 3.2. -/
noncomputable def bootEmpL1 (x : ℕ → ℝ) (n : ℕ) (I : Fin n → Fin n) : L1Real :=
  (√(n : ℝ))⁻¹ • ∑ j : Fin n, (embKer hF hPQ (x (I j)) - embKer hF hPQ (x j))

theorem empProcL1_eq_sum (x : ℕ → ℝ) (n : ℕ) :
    empProcL1 hF hPQ x n = (√(n : ℝ))⁻¹ • ∑ j : Fin n, embKer hF hPQ (x j) := by
  rw [empProcL1, ← Fin.sum_univ_eq_sum_range]

theorem smul_pertEmb_empT {x : ℕ → ℝ} {n : ℕ} (h : GoodSample F x n) :
    √(n : ℝ) • pertEmb F (empT hF hPQ x n) = empProcL1 hF hPQ x n := by
  rw [pertEmb_empT_of_good hF hPQ x h,
    smul_inv_smul₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr h.1)).ne']

/-- `√n (F_n^* - F) = √n (F_n - F) + √n (F_n^* - F_n)`. -/
theorem smul_pertEmb_bootT {x : ℕ → ℝ} {n : ℕ} (h : GoodSample F x n) (I : Fin n → Fin n) :
    √(n : ℝ) • pertEmb F (bootT hF hPQ x n I) =
      empProcL1 hF hPQ x n + bootEmpL1 hF hPQ x n I := by
  rw [bootT, smul_pertEmb_empT hF hPQ (goodSample_resample h I), empProcL1_eq_sum,
    empProcL1_eq_sum, bootEmpL1, ← smul_add, Finset.sum_sub_distrib, add_sub_cancel]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [resample]

end Deterministic

section Bound

variable {F q : ℝ → ℝ} (hF : IsCDF F) (hPQ : ∫⁻ x, ENNReal.ofReal √(F x * (1 - F x)) < ∞)
  (hQ : LocallyAbsCont (quantileFn F)) (hq : IsQuantileDensity (quantileFn F) q)

/-- The delta-method remainder `‖√n (φ(F_n^*) - φ(F)) - φ'(√n (F_n^* - F))‖` at the bootstrap
cdf. -/
noncomputable def bootRem (x : ℕ → ℝ) (n : ℕ) (I : Fin n → Fin n) : ℝ :=
  dist (√(n : ℝ) • quantMap F (bootT hF hPQ x n I))
    (derivMap hF hQ hq (√(n : ℝ) • pertEmb F (bootT hF hPQ x n I)))

theorem bootRem_nonneg (x : ℕ → ℝ) (n : ℕ) (I : Fin n → Fin n) :
    0 ≤ bootRem hF hPQ hQ hq x n I :=
  dist_nonneg

theorem min_two_add_le {a r : ℝ} (hr : 0 ≤ r) : min 2 (a + r) ≤ min 2 a + r := by
  rcases le_total a 2 with h | h
  · rw [min_eq_right h]; exact min_le_right _ _
  · rw [min_eq_left h]; linarith [min_le_left 2 (a + r)]

/-- The per-sample bound for the conditional law of the bootstrap quantile process. -/
theorem dBL_quantBootL1_le (x : ℕ → ℝ) {n : ℕ} (h : GoodSample F x n) (ν : Measure L1Real)
    [IsProbabilityMeasure ν] :
    dBL (bootLaw n (quantBootL1 hF hPQ x n)) (ν.map (derivMap hF hQ hq)) ≤
      (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ * ∑ I, min 2 (bootRem hF hPQ hQ hq x n I) +
      ‖quantProcL1 hF hPQ x n - derivMap hF hQ hq (empProcL1 hF hPQ x n)‖ +
      (‖derivMap hF hQ hq‖ + 1) * dBL (bootLaw n (bootEmpL1 hF hPQ x n)) ν := by
  set φ' := derivMap hF hQ hq with hφ'
  set r := ‖quantProcL1 hF hPQ x n - φ' (empProcL1 hF hPQ x n)‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hpt : ∀ I, min 2 (dist (quantBootL1 hF hPQ x n I) (φ' (bootEmpL1 hF hPQ x n I))) ≤
      min 2 (bootRem hF hPQ hQ hq x n I) + r := by
    intro I
    have e1 : φ' (bootEmpL1 hF hPQ x n I) =
        φ' (√(n : ℝ) • pertEmb F (bootT hF hPQ x n I)) - φ' (empProcL1 hF hPQ x n) := by
      rw [smul_pertEmb_bootT hF hPQ h I, map_add, add_sub_cancel_left]
    have e2 : quantBootL1 hF hPQ x n I =
        √(n : ℝ) • quantMap F (bootT hF hPQ x n I) - quantProcL1 hF hPQ x n := by
      rw [quantBootL1, smul_sub]; rfl
    have hd : dist (quantBootL1 hF hPQ x n I) (φ' (bootEmpL1 hF hPQ x n I)) ≤
        bootRem hF hPQ hQ hq x n I + r := by
      rw [e1, e2, dist_eq_norm, bootRem, dist_eq_norm, hr]
      calc ‖√(n : ℝ) • quantMap F (bootT hF hPQ x n I) - quantProcL1 hF hPQ x n -
            (φ' (√(n : ℝ) • pertEmb F (bootT hF hPQ x n I)) - φ' (empProcL1 hF hPQ x n))‖
          = ‖(√(n : ℝ) • quantMap F (bootT hF hPQ x n I) -
              φ' (√(n : ℝ) • pertEmb F (bootT hF hPQ x n I))) -
            (quantProcL1 hF hPQ x n - φ' (empProcL1 hF hPQ x n))‖ := by
            congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    exact (min_le_min_left _ hd).trans (min_two_add_le hr0)
  have hc : (0 : ℝ) < Fintype.card (Fin n → Fin n) := Nat.cast_pos.mpr Fintype.card_pos
  calc dBL (bootLaw n (quantBootL1 hF hPQ x n)) (ν.map φ')
      ≤ dBL (unifLaw (quantBootL1 hF hPQ x n)) (unifLaw fun I => φ' (bootEmpL1 hF hPQ x n I)) +
          dBL (unifLaw fun I => φ' (bootEmpL1 hF hPQ x n I)) (ν.map φ') := dBL_triangle _ _ _
    _ ≤ (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ *
          ∑ I, min 2 (dist (quantBootL1 hF hPQ x n I) (φ' (bootEmpL1 hF hPQ x n I))) +
          (‖φ'‖ + 1) * dBL (unifLaw (bootEmpL1 hF hPQ x n)) ν :=
        add_le_add (dBL_unifLaw_le _ _) (dBL_unifLaw_clm_le φ' _ ν)
    _ ≤ ((Fintype.card (Fin n → Fin n) : ℝ)⁻¹ *
          ∑ I, (min 2 (bootRem hF hPQ hQ hq x n I) + r)) +
          (‖φ'‖ + 1) * dBL (unifLaw (bootEmpL1 hF hPQ x n)) ν := by
        gcongr with I
        exact hpt I
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add,
          inv_mul_cancel_left₀ hc.ne']

end Bound

/-! ### Convergence in probability: elementary facts -/

section InMeasure

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Nonnegative functions with integrals tending to `0` tend to `0` in probability. -/
theorem tendstoInMeasure_of_tendsto_integral [IsFiniteMeasure P] {f : ℕ → Ω → ℝ}
    (hf0 : ∀ n ω, 0 ≤ f n ω) (hint : ∀ n, Integrable (f n) P)
    (h : Tendsto (fun n => ∫ ω, f n ω ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P f atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hb : ∀ n, P {ω | ε ≤ dist (f n ω) 0} ≤ ENNReal.ofReal ((∫ ω, f n ω ∂P) / ε) := by
    intro n
    have e : {ω | ε ≤ dist (f n ω) 0} = {ω | ε ≤ f n ω} := by
      ext ω; simp [abs_of_nonneg (hf0 n ω)]
    rw [e, ← ofReal_measureReal (measure_ne_top P _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ hε, mul_comm]
    exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (hf0 n)) (hint n) ε
  have ht : Tendsto (fun n => ENNReal.ofReal ((∫ ω, f n ω ∂P) / ε)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (h.div_const ε)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le) hb

/-- If `|f_n| ≤ a_n + K b_n` eventually almost surely, with `a_n, b_n → 0` in probability, then
`f_n → 0` in probability. -/
theorem TendstoInMeasure.of_abs_le_add {f a b : ℕ → Ω → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (ha : TendstoInMeasure P a atTop (fun _ => 0)) (hb : TendstoInMeasure P b atTop (fun _ => 0))
    (hf : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, |f n ω| ≤ a n ω + K * b n ω) :
    TendstoInMeasure P f atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_dist] at ha hb ⊢
  intro ε hε
  have hK1 : 0 < 2 * (K + 1) := by positivity
  have h1 := ha (ε / 2) (by positivity)
  have h2 := hb (ε / (2 * (K + 1))) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using h1.add h2) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hf] with n hn
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [hn] with ω hω hmem
  simp only [Real.dist_eq, sub_zero] at hmem ⊢
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hcon
  obtain ⟨c1, c2⟩ := hcon
  have : K * b n ω < ε / 2 := by
    calc K * b n ω ≤ K * |b n ω| := mul_le_mul_of_nonneg_left (le_abs_self _) hK
      _ ≤ K * (ε / (2 * (K + 1))) := mul_le_mul_of_nonneg_left c2.le hK
      _ < ε / 2 := by
          rw [mul_div_assoc', div_lt_div_iff₀ hK1 two_pos]
          nlinarith
  linarith [le_abs_self (a n ω)]

end InMeasure

/-! ### The bootstrap quantile process -/

/-- The classes of `T_F` are closed under addition. -/
theorem add_mem_tangentL1 {F : ℝ → ℝ} {x y : L1Real} (hx : x ∈ tangentL1 F)
    (hy : y ∈ tangentL1 F) : x + y ∈ tangentL1 F := by
  obtain ⟨h₁, ⟨i₁, g₁, c₁, z₁, o₁, rfl⟩, rfl⟩ := hx
  obtain ⟨h₂, ⟨i₂, g₂, c₂, z₂, o₂, rfl⟩, rfl⟩ := hy
  refine ⟨(g₁ + g₂) ∘ F, ⟨i₁.add i₂, g₁ + g₂, c₁.add c₂, by simp [z₁, z₂], by simp [o₁, o₂], rfl⟩,
    ?_⟩
  exact (Integrable.toL1_add _ _ i₁ i₂).symm

section Theorem31Boot

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (hPQ : PropertyQ μ)
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
  (hX : IIDSample μ P X) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
  [IsProbabilityMeasure P'] {B : ℝ → Ω' → ℝ} (hB : IsBrownianBridge B P')
  {q : ℝ → ℝ} (hq : IsQuantileDensity (quantile μ) q)

include hX in
theorem measurable_resample (n : ℕ) (I : Fin n → Fin n) (i : ℕ) :
    Measurable fun ω => resample (fun j => X j ω) n I i := by
  unfold resample
  by_cases hi : i < n
  · simp only [dite_eq_left hi]; exact hX.measurable _
  · simp only [dite_eq_right hi]; exact measurable_const

include hX in
theorem measurable_smul_pertEmb_bootT (n : ℕ) (I : Fin n → Fin n) :
    Measurable fun ω => √(n : ℝ) • pertEmb (cdf μ)
      (bootT (isCDF_cdf μ) hPQ.lintegral_lt_top (fun i => X i ω) n I) := by
  have h := (measurable_pertEmb_empT (isCDF_cdf μ) hPQ.lintegral_lt_top
    (measurable_resample hX n I) n).const_smul (√(n : ℝ))
  exact h

include hX in
theorem measurable_bootRem (n : ℕ) (I : Fin n → Fin n) :
    Measurable fun ω => bootRem (isCDF_cdf μ) hPQ.lintegral_lt_top hPQ.1 hq
      (fun i => X i ω) n I := by
  have h1 := (measurable_quantMap_empT (isCDF_cdf μ) hPQ.lintegral_lt_top
    (measurable_resample hX n I) n).const_smul (√(n : ℝ))
  have h2 := (derivMap (isCDF_cdf μ) hPQ.1 hq).continuous.measurable.comp
    (measurable_smul_pertEmb_bootT hPQ hX n I)
  unfold bootRem
  exact h1.dist h2

include hX in
theorem measurable_bootEmpL1 (n : ℕ) (I : Fin n → Fin n) :
    Measurable fun ω => bootEmpL1 (isCDF_cdf μ) hPQ.lintegral_lt_top (fun i => X i ω) n I := by
  have hk := (continuous_embKer (isCDF_cdf μ) hPQ.lintegral_lt_top).measurable
  unfold bootEmpL1
  exact (Finset.measurable_sum _ fun j _ =>
    (hk.comp (hX.measurable _)).sub (hk.comp (hX.measurable _))).const_smul (√(n : ℝ))⁻¹

include hX hB in
/-- The mixtures of the conditional laws of `√n (F_n^* - F)` converge to the law of
`B₁ ∘ F + B₂ ∘ F` for independent Brownian bridges `B₁`, `B₂`. -/
theorem tendsto_integral_avg_bootT (f : L1Real → ℝ) (hf : f ∈ BL1 L1Real) :
    Tendsto (fun n => ∫ ω, (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ * ∑ I, f (√(n : ℝ) •
      pertEmb (cdf μ) (bootT (isCDF_cdf μ) hPQ.lintegral_lt_top (fun i => X i ω) n I)) ∂P)
      atTop (𝓝 (∫ x, f x ∂(((P'.map (bridgeL1 B (cdf μ))).prod
        (P'.map (bridgeL1 B (cdf μ)))).map fun p => p.1 + p.2))) := by
  have hF := isCDF_cdf μ
  have hPQ' := hPQ.lintegral_lt_top
  set ν := P'.map (bridgeL1 B (cdf μ)) with hνdef
  have hfc : Continuous f := hf.2.continuous
  have hfb : ∀ x, |f x| ≤ 1 := hf.1
  -- `ψ(c) = ∫ f(c + z) dν(z)`
  set ψ : L1Real → ℝ := fun c => ∫ z, f (c + z) ∂ν with hψdef
  have hfint : ∀ c, Integrable (fun z => f (c + z)) ν := fun c =>
    Integrable.of_bound (hfc.comp (continuous_const.add continuous_id)).aestronglyMeasurable 1
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hfb _)
  have hfc_BL : ∀ c, (fun z => f (c + z)) ∈ BL1 L1Real := fun c =>
    ⟨fun z => hfb _, LipschitzWith.of_dist_le_mul fun z z' => by
      have := hf.2.dist_le_mul (c + z) (c + z')
      rwa [dist_add_left] at this⟩
  have hψL : LipschitzWith 1 ψ := LipschitzWith.of_dist_le_mul fun c c' => by
    rw [Real.dist_eq, hψdef, ← integral_sub (hfint c) (hfint c'), NNReal.coe_one, one_mul]
    calc |∫ z, (f (c + z) - f (c' + z)) ∂ν| ≤ ∫ z, |f (c + z) - f (c' + z)| ∂ν :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _z, dist c c' ∂ν := by
          refine integral_mono ((hfint c).sub (hfint c')).abs (integrable_const _) fun z => ?_
          have := hf.2.dist_le_mul (c + z) (c' + z)
          rw [dist_add_right, Real.dist_eq, NNReal.coe_one, one_mul] at this
          exact this
      _ = dist c c' := by simp
  have hψc : Continuous ψ := hψL.continuous
  have hψb : ∀ c, |ψ c| ≤ 1 := fun c => by
    calc |ψ c| ≤ ∫ z, |f (c + z)| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ _z, (1 : ℝ) ∂ν := integral_mono (hfint c).abs (integrable_const _) fun z => hfb _
      _ = 1 := by simp
  -- the average as a function of `ω`
  set A : ℕ → Ω → ℝ := fun n ω => (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ * ∑ I, f (√(n : ℝ) •
      pertEmb (cdf μ) (bootT hF hPQ' (fun i => X i ω) n I)) with hAdef
  have hAm : ∀ n, Measurable (A n) := fun n =>
    measurable_const.mul (Finset.measurable_sum _ fun I _ =>
      hfc.measurable.comp (measurable_smul_pertEmb_bootT hPQ hX n I))
  have hcard : ∀ n, (0 : ℝ) < Fintype.card (Fin n → Fin n) := fun n =>
    Nat.cast_pos.mpr Fintype.card_pos
  have hAb : ∀ n ω, |A n ω| ≤ 1 := by
    intro n ω
    rw [hAdef, abs_mul, abs_of_pos (inv_pos.mpr (hcard n))]
    calc (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ * |∑ I, f (√(n : ℝ) •
          pertEmb (cdf μ) (bootT hF hPQ' (fun i => X i ω) n I))|
        ≤ (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ * ∑ _I : Fin n → Fin n, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun I _ => hfb _)) (inv_nonneg.mpr (hcard n).le)
      _ = 1 := by simp [(hcard n).ne']
  have hHm : ∀ n, Measurable fun ω => empProcL1 hF hPQ' (fun i => X i ω) n :=
    measurable_empProcL1 hF hPQ' hX.measurable
  -- step 1: `E[A_n - ψ(H_n)] → 0`
  have hstep1 : Tendsto (fun n => ∫ ω, (A n ω - ψ (empProcL1 hF hPQ' (fun i => X i ω) n)) ∂P)
      atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := P) (fun _ => (2 : ℝ))
      (F := fun n ω => A n ω - ψ (empProcL1 hF hPQ' (fun i => X i ω) n)) (f := fun _ => 0)
      (fun n => ((hAm n).sub (hψc.measurable.comp (hHm n))).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]
        calc |A n ω - ψ _| ≤ |A n ω| + |ψ (empProcL1 hF hPQ' (fun i => X i ω) n)| :=
              abs_sub _ _
          _ ≤ 2 := by linarith [hAb n ω, hψb (empProcL1 hF hPQ' (fun i => X i ω) n)])
      ?_
    · simpa using this
    filter_upwards [ae_goodSample hX, ae_tendsto_dBL_bootstrap_bridge hPQ hX hB] with ω hgood hd
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hd
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply]
    set c := empProcL1 hF hPQ' (fun i => X i ω) n
    have hA : A n ω = ∫ z, f (c + z) ∂(bootLaw n (bootEmpL1 hF hPQ' (fun i => X i ω) n)) := by
      rw [integral_unifLaw (g := fun z => f (c + z)) _ (hfc.comp (continuous_const.add continuous_id)), hAdef]
      simp only
      congr 1
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [smul_pertEmb_bootT hF hPQ' (hgood n hn) I]
    rw [hA]
    exact abs_integral_sub_le_dBL (hfc_BL c)
  -- step 2: `E ψ(H_n) → ∫ ψ dν`
  have hstep2 : Tendsto (fun n => ∫ ω, ψ (empProcL1 hF hPQ' (fun i => X i ω) n) ∂P) atTop
      (𝓝 (∫ c, ψ c ∂ν)) := by
    have hclt := tendstoInDistribution_empProcL1_bridge hPQ hX hB
    set g : L1Real →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨ψ, hψc⟩ 2 fun x y => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      linarith [abs_sub (ψ x) (ψ y), hψb x, hψb y]
    have h := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      hclt.forall_aemeasurable hclt.aemeasurable_limit).mp hclt g
    rw [hνdef, integral_map hclt.aemeasurable_limit hψc.aestronglyMeasurable]
    exact h
  -- step 3: identify the limit
  have hstep3 : ∫ c, ψ c ∂ν = ∫ x, f x ∂((ν.prod ν).map fun p => p.1 + p.2) := by
    rw [integral_map (continuous_add.measurable.aemeasurable) hfc.aestronglyMeasurable,
      integral_prod]
    · exact Integrable.of_bound (hfc.comp continuous_add).aestronglyMeasurable 1
        (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hfb _)
  rw [← hstep3]
  have hint1 : ∀ n, Integrable (A n) P := fun n =>
    Integrable.of_bound (hAm n).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hAb n ω)
  have hint2 : ∀ n, Integrable (fun ω => ψ (empProcL1 hF hPQ' (fun i => X i ω) n)) P := fun n =>
    Integrable.of_bound (hψc.measurable.comp (hHm n)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hψb _)
  have hsum := hstep1.add hstep2
  rw [zero_add] at hsum
  refine hsum.congr fun n => ?_
  rw [integral_sub (hint1 n) (hint2 n)]
  ring

include hPQ hB in
/-- The law of `B₁ ∘ F + B₂ ∘ F` puts no mass on measurable sets disjoint from `T_F`. -/
theorem map_add_prod_bridgeL1_eq_zero {M : Set L1Real} (hM : MeasurableSet M)
    (hMD : ∀ x ∈ M, x ∉ tangentL1 (cdf μ)) :
    (((P'.map (bridgeL1 B (cdf μ))).prod (P'.map (bridgeL1 B (cdf μ)))).map
      fun p => p.1 + p.2) M = 0 := by
  have hZ := aemeasurable_bridgeL1 hB (isCDF_cdf μ) hPQ.lintegral_lt_top
  have hZD := ae_bridgeL1_mem_tangentL1 hB hPQ.lintegral_lt_top (μ := μ)
  rw [Measure.map_apply continuous_add.measurable hM,
    Measure.map_prod_map_of_aemeasurable _ _ hZ hZ,
    Measure.map_apply_of_aemeasurable (hZ.prodMap hZ) (continuous_add.measurable hM)]
  have h1 : ∀ᵐ p ∂(P'.prod P'), bridgeL1 B (cdf μ) p.1 ∈ tangentL1 (cdf μ) :=
    Measure.quasiMeasurePreserving_fst.ae hZD
  have h2 : ∀ᵐ p ∂(P'.prod P'), bridgeL1 B (cdf μ) p.2 ∈ tangentL1 (cdf μ) :=
    Measure.quasiMeasurePreserving_snd.ae hZD
  refine measure_mono_null (fun p hp => ?_) (measure_union_null (ae_iff.mp h1) (ae_iff.mp h2))
  simp only [mem_preimage] at hp
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hcon
  exact hMD _ hp (add_mem_tangentL1 hcon.1 hcon.2)

include hPQ hX hB in
/-- `E E*[2 ∧ e_n] → 0` for the bootstrap delta-method remainder. -/
theorem tendsto_integral_avg_bootRem :
    Tendsto (fun n => ∫ ω, (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ * ∑ I,
      min 2 (bootRem (isCDF_cdf μ) hPQ.lintegral_lt_top hPQ.1 hq (fun i => X i ω) n I) ∂P)
      atTop (𝓝 0) := by
  have hF := isCDF_cdf μ
  refine tendsto_integral_avg_min_two (W := fun n => Fin n → Fin n)
    (fun n ω I => √(n : ℝ) • pertEmb (cdf μ) (bootT hF hPQ.lintegral_lt_top (fun i => X i ω) n I))
    (fun n ω I => bootRem hF hPQ.lintegral_lt_top hPQ.1 hq (fun i => X i ω) n I)
    (fun n I => measurable_smul_pertEmb_bootT hPQ hX n I) (fun n I => measurable_bootRem hPQ hX hq n I)
    (fun n ω I => dist_nonneg) _ (tangentL1 (cdf μ))
    (fun M hM hMD => map_add_prod_bridgeL1_eq_zero hPQ hB hM hMD)
    (fun f hf => tendsto_integral_avg_bootT hPQ hX hB f hf) ?_
  intro m ω I x hx hm0 hm hlim
  have hsqrt : ∀ k, 0 < √(m k : ℝ) := fun k => Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hm0 k))
  have ht : Tendsto (fun k => (√(m k : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm))
  have hd := hadamardDiffAtTangent_quantMap hF hPQ.1 hq (fun k => (√(m k : ℝ))⁻¹)
    (fun k => √(m k : ℝ) • pertEmb (cdf μ)
      (bootT hF hPQ.lintegral_lt_top (fun i => X i (ω k)) (m k) (I k))) x
    (fun k => bootT hF hPQ.lintegral_lt_top (fun i => X i (ω k)) (m k) (I k))
    (fun k => inv_pos.mpr (hsqrt k)) ht hlim hx (fun k => by
      rw [pertEmb_self hF, zero_add, inv_smul_smul₀ (hsqrt k).ne'])
  simp only [inv_inv, quantMap_self hF, sub_zero] at hd
  have h2 := ((derivMap hF hPQ.1 hq).continuous.tendsto x).comp hlim
  simpa [bootRem] using hd.dist h2

include hPQ hX hB in
theorem tendstoInMeasure_avg_bootRem :
    TendstoInMeasure P (fun n ω => (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ * ∑ I,
      min 2 (bootRem (isCDF_cdf μ) hPQ.lintegral_lt_top hPQ.1 hq (fun i => X i ω) n I))
      atTop (fun _ => 0) := by
  have hcard : ∀ n, (0 : ℝ) < Fintype.card (Fin n → Fin n) := fun n =>
    Nat.cast_pos.mpr Fintype.card_pos
  refine tendstoInMeasure_of_tendsto_integral (fun n ω => mul_nonneg
    (inv_nonneg.mpr (hcard n).le) (Finset.sum_nonneg fun I _ => le_min zero_le_two (bootRem_nonneg _ _ _ _ _ _ _)))
    (fun n => integrable_avg (W := fun n => Fin n → Fin n)
      (fun ω I => min 2 (bootRem (isCDF_cdf μ) hPQ.lintegral_lt_top hPQ.1 hq (fun i => X i ω) n I))
      (fun I => measurable_const.min (measurable_bootRem hPQ hX hq n I))
      (C := 2) fun ω I => (abs_of_nonneg (le_min zero_le_two
        (bootRem_nonneg _ _ _ _ _ _ _))).trans_le (min_le_left _ _))
    (tendsto_integral_avg_bootRem hPQ hX hB hq)

include hPQ hX hB in
theorem tendstoInMeasure_norm_quantProcL1_sub :
    TendstoInMeasure P (fun n ω => ‖quantProcL1 (isCDF_cdf μ) hPQ.lintegral_lt_top
      (fun i => X i ω) n - derivMap (isCDF_cdf μ) hPQ.1 hq
        (empProcL1 (isCDF_cdf μ) hPQ.lintegral_lt_top (fun i => X i ω) n)‖)
      atTop (fun _ => 0) := by
  have h := tendstoInMeasure_quantProcL1_sub_bridge hPQ hX hB hq
  rw [tendstoInMeasure_iff_norm] at h ⊢
  intro ε hε
  simpa only [sub_zero, norm_norm] using h ε hε

include hPQ hX hB in
theorem tendstoInMeasure_dBL_bootEmpL1 :
    TendstoInMeasure P (fun n ω => dBL (bootLaw n
      (bootEmpL1 (isCDF_cdf μ) hPQ.lintegral_lt_top (fun i => X i ω) n))
      (P'.map (bridgeL1 B (cdf μ)))) atTop (fun _ => 0) :=
  tendstoInMeasure_of_tendsto_ae (fun n => (measurable_dBL_unifLaw
    (fun I => measurable_bootEmpL1 hPQ hX n I) _).aestronglyMeasurable)
    (ae_tendsto_dBL_bootstrap_bridge hPQ hX hB)

include hPQ hX hB in
/-- **Theorem 3.1**, final assertion: `√n (Q_n^* - Q_n) → -q B` in `L¹(0, 1)` conditionally on
the data in probability. The limit law is that of `φ'(B ∘ F)`, the class of `-q B`
(`coeFn_derivMap_bridgeL1`). -/
theorem tendstoInMeasure_dBL_quantBootL1 :
    TendstoInMeasure P (fun n ω => dBL (bootLaw n
      (quantBootL1 (isCDF_cdf μ) hPQ.lintegral_lt_top (fun i => X i ω) n))
      (P'.map fun ω' => derivMap (isCDF_cdf μ) hPQ.1 hq (bridgeL1 B (cdf μ) ω')))
      atTop (fun _ => 0) := by
  have hZ := aemeasurable_bridgeL1 hB (isCDF_cdf μ) hPQ.lintegral_lt_top
  have hmap : (P'.map fun ω' => derivMap (isCDF_cdf μ) hPQ.1 hq (bridgeL1 B (cdf μ) ω')) =
      (P'.map (bridgeL1 B (cdf μ))).map (derivMap (isCDF_cdf μ) hPQ.1 hq) :=
    (AEMeasurable.map_map_of_aemeasurable
      (derivMap (isCDF_cdf μ) hPQ.1 hq).continuous.aemeasurable hZ).symm
  rw [hmap]
  have hAR := TendstoInMeasure.of_abs_le_add zero_le_one (tendstoInMeasure_avg_bootRem hPQ hX hB hq)
    (tendstoInMeasure_norm_quantProcL1_sub hPQ hX hB hq) (Eventually.of_forall fun n =>
      ae_of_all _ fun ω => by
        rw [one_mul]
        exact (abs_of_nonneg (add_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun I _ => le_min zero_le_two (bootRem_nonneg _ _ _ _ _ _ _))) (norm_nonneg _))).le)
  refine TendstoInMeasure.of_abs_le_add (K := ‖derivMap (isCDF_cdf μ) hPQ.1 hq‖ + 1)
    (by positivity) hAR
    (tendstoInMeasure_dBL_bootEmpL1 hPQ hX hB) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  filter_upwards [ae_goodSample hX] with ω hgood
  rw [abs_of_nonneg (dBL_nonneg _ _)]
  exact dBL_quantBootL1_le _ _ _ _ _ (hgood n hn) _

end Theorem31Boot

end QuantileProcess.QuantileL1
