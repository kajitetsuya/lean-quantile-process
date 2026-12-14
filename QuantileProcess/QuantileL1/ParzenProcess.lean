/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.QuantileL1.Parzen

/-!
# The Parzen quantile process (p. 3)

`propertyQ_iff_parzen`: if `Q ∈ L²(0, 1)`, then Property Q holds if and only if
`√n (Q̌_n - Q)` converges in distribution in `L¹(0, 1)`. The proof follows p. 3.

* By the first identity in (4), `√n ‖Q̌_n - Q_n‖₁ = (X_{n,n} - X_{1,n})/(2√n)`
  (`norm_parzenProcN_sub`).
* When `E X² < ∞`, `max_{i<n} |X_i| = o_P(n^{1/2})` (`tendsto_card_mul_measure_ge`), so the
  Parzen and quantile processes differ by `o_P(1)` (`tendstoInMeasure_parzenProcN_sub`).
* Slutsky's lemma then transfers `propertyQ_iff_exists_tendstoInDistribution`.

`measurable_parzenProcN`: the Parzen process is a measurable function of the sample. The
estimator moves by at most `max_i |x_i - y_i|` when the data do.

The paper's further remark, that `√n ∫(Q̌_n - Q)` does not converge in distribution when
`Q ∉ L²(0, 1)`, is stated there without proof ("it may be shown") and is not formalized.
-/

namespace QuantileProcess.QuantileL1

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal NNReal

variable {Q : ℝ → ℝ} {x : ℕ → ℝ} {n : ℕ}

open Classical in
/-- The class of `√n (Q̌_n - Q)` in `L¹(0, 1)`, and `0` where it is not integrable. -/
noncomputable def parzenProcN (Q : ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ) : L1Unit :=
  if h : Integrable (fun u => √(n : ℝ) * (parzenQuantile x n u - Q u)) unifP then h.toL1 _
  else 0

theorem integrableOn_parzen_sub (hn : 0 < n) :
    IntegrableOn (fun u => parzenQuantile x n u - empQuantile x n u) (Ioo 0 1) :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegrable_parzen_sub hn)).mono_set Ioo_subset_Ioc_self

theorem integrable_parzenFn (hQ : IntegrableOn Q (Ioo 0 1)) (x : ℕ → ℝ) (hn : 0 < n) :
    Integrable (fun u => √(n : ℝ) * (parzenQuantile x n u - Q u)) unifP := by
  have h := ((integrableOn_parzen_sub (x := x) hn).add
    (((isIntegrableCDF_empCdf x hn).2).sub hQ)).const_mul √(n : ℝ)
  refine h.congr (ae_of_all _ fun u => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, empQuantile]
  ring

theorem coeFn_parzenProcN (hQ : IntegrableOn Q (Ioo 0 1)) (x : ℕ → ℝ) (hn : 0 < n) :
    (parzenProcN Q x n : ℝ → ℝ) =ᵐ[unifP] fun u => √(n : ℝ) * (parzenQuantile x n u - Q u) := by
  rw [parzenProcN, dite_eq_left (integrable_parzenFn hQ x hn)]
  exact Integrable.coeFn_toL1 _

/-- `‖√n (Q̌_n - Q) - √n (Q_n - Q)‖₁ = √n (X_{n,n} - X_{1,n})/(2n)`. -/
theorem norm_parzenProcN_sub (hQ : IntegrableOn Q (Ioo 0 1)) (x : ℕ → ℝ) (hn : 0 < n) :
    ‖parzenProcN Q x n - quantProcN Q x n‖ =
      √(n : ℝ) * ((ordStat x n n - ordStat x n 1) / (2 * n)) := by
  rw [L1.norm_eq_integral_norm, ← integral_abs_parzen_sub hn,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (parzenProcN Q x n) (quantProcN Q x n),
    coeFn_parzenProcN hQ x hn, coeFn_quantProcN hQ x hn] with u h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3, ← mul_sub, sub_sub_sub_cancel_right, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]

/-- `X_{n,n} - X_{1,n} ≤ 2 max_{i<n} |x_i|`. -/
theorem ordStat_sub_le (hn : 0 < n) :
    ordStat x n n - ordStat x n 1 ≤
      2 * (Finset.range n).sup' (Finset.nonempty_range_iff.mpr hn.ne') fun i => |x i| := by
  rw [ordStat_eq_sup' hn, ordStat_one_eq_inf' hn]
  have h1 : (Finset.range n).sup' (Finset.nonempty_range_iff.mpr hn.ne') x ≤
      (Finset.range n).sup' (Finset.nonempty_range_iff.mpr hn.ne') fun i => |x i| :=
    Finset.sup'_mono_fun fun i _ => le_abs_self _
  have h2 : -(Finset.range n).inf' (Finset.nonempty_range_iff.mpr hn.ne') x ≤
      (Finset.range n).sup' (Finset.nonempty_range_iff.mpr hn.ne') fun i => |x i| := by
    obtain ⟨i, hi, hmin⟩ := Finset.exists_mem_eq_inf' (Finset.nonempty_range_iff.mpr hn.ne') x
    rw [hmin]
    exact (neg_le_abs (x i)).trans (Finset.le_sup' (fun i => |x i|) hi)
  linarith

/-! ### Measurability -/

theorem parzenQuantile_extSample (x : ℕ → ℝ) (n : ℕ) :
    parzenQuantile (Core.finSeq fun i : Fin n => x i) n = parzenQuantile x n := by
  funext u
  simp only [parzenQuantile, ordStat, empQuantile, empCdf_extSample]

theorem parzenProcN_extSample (x : ℕ → ℝ) (n : ℕ) :
    parzenProcN Q (Core.finSeq fun i : Fin n => x i) n = parzenProcN Q x n := by
  unfold parzenProcN
  rw [parzenQuantile_extSample]

/-- `|Q̌_n^x(u) - Q̌_n^y(u)| ≤ ε` when `|x_i - y_i| ≤ ε` for `i < n`, on `(0, 1]`. -/
theorem abs_parzenQuantile_sub_le {y : ℕ → ℝ} {ε : ℝ} (hn : 0 < n) {u : ℝ} (hu : u ∈ Ioc 0 1)
    (h : ∀ i < n, |x i - y i| ≤ ε) :
    |parzenQuantile x n u - parzenQuantile y n u| ≤ ε := by
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set k := ⌈(n : ℝ) * u⌉₊ with hk
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hnr hu.1)).ne'
  have hkn : k ≤ n := Nat.ceil_le.mpr (by nlinarith [hu.2])
  have hord : ∀ m, m ≤ n → |ordStat x n m - ordStat y n m| ≤ ε := by
    intro m hm
    refine abs_quantile_empCdf_sub_le hn ⟨by positivity, ?_⟩ h
    rw [div_le_one hnr]; exact_mod_cast max_le hm hn
  have hw1 : 0 ≤ (k : ℝ) - n * u := sub_nonneg.mpr (Nat.le_ceil _)
  have hw2 : 0 ≤ (n : ℝ) * u - k + 1 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ n * u by nlinarith [hu.1])
    linarith
  have e : parzenQuantile x n u - parzenQuantile y n u =
      ((k : ℝ) - n * u) * (ordStat x n (k - 1) - ordStat y n (k - 1)) +
        ((n : ℝ) * u - k + 1) * (ordStat x n k - ordStat y n k) := by
    simp only [parzenQuantile, ← hk]; ring
  rw [e]
  calc |((k : ℝ) - n * u) * (ordStat x n (k - 1) - ordStat y n (k - 1)) +
        ((n : ℝ) * u - k + 1) * (ordStat x n k - ordStat y n k)|
      ≤ ((k : ℝ) - n * u) * ε + ((n : ℝ) * u - k + 1) * ε := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
        · rw [abs_of_nonneg hw1]
          exact mul_le_mul_of_nonneg_left (hord _ (Nat.sub_le_of_le_add (by omega))) hw1
        · rw [abs_of_nonneg hw2]
          exact mul_le_mul_of_nonneg_left (hord _ hkn) hw2
    _ = ε := by ring

theorem measurable_parzenProcN (hQ : IntegrableOn Q (Ioo 0 1)) {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (n : ℕ) :
    Measurable fun ω => parzenProcN Q (fun i => X i ω) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have e : (fun ω => parzenProcN Q (fun i => X i ω) 0) = fun _ => 0 := funext fun ω => by
      unfold parzenProcN
      split_ifs with h
      · refine Lp.ext ?_
        filter_upwards [Integrable.coeFn_toL1 h, Lp.coeFn_zero ℝ 1 unifP] with u h1 h2
        rw [h1, h2]; simp
      · rfl
    rw [e]; exact measurable_const
  set G : (Fin n → ℝ) → L1Unit := fun y => parzenProcN Q (Core.finSeq y) n with hG
  have hGL : LipschitzWith (Real.toNNReal √(n : ℝ)) G := by
    intro y y'
    show _ ≤ ENNReal.ofReal √(n : ℝ) * edist y y'
    rw [Lp.edist_def, eLpNorm_one_eq_lintegral_enorm
      ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))]
    have hε : ∀ i < n, |Core.finSeq y i - Core.finSeq y' i| ≤ (edist y y').toReal := by
      intro i hi
      simp only [Core.finSeq, dite_eq_left hi]
      rw [← Real.dist_eq]
      exact (dist_le_pi_dist y y' ⟨i, hi⟩).trans (by
        rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg])
    calc ∫⁻ u, ‖(G y : ℝ → ℝ) u - (G y' : ℝ → ℝ) u‖ₑ ∂unifP
        = ∫⁻ u in Ioo 0 1, ENNReal.ofReal √(n : ℝ) *
            ‖parzenQuantile (Core.finSeq y) n u - parzenQuantile (Core.finSeq y') n u‖ₑ := by
          refine lintegral_congr_ae ?_
          filter_upwards [coeFn_parzenProcN hQ (Core.finSeq y) hn,
            coeFn_parzenProcN hQ (Core.finSeq y') hn] with u h1 h2
          rw [hG]
          simp only
          rw [h1, h2, ← mul_sub, sub_sub_sub_cancel_right, enorm_mul,
            Real.enorm_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ ∫⁻ (u : ℝ) in Ioo (0 : ℝ) 1, ENNReal.ofReal √(n : ℝ) * edist y y' := by
          refine setLIntegral_mono' measurableSet_Ioo fun u hu => ?_
          gcongr
          by_cases htop : edist y y' = ∞
          · rw [htop]; exact le_top
          rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_toReal htop]
          exact ENNReal.ofReal_le_ofReal (abs_parzenQuantile_sub_le hn (Ioo_subset_Ioc_self hu) hε)
      _ = ENNReal.ofReal √(n : ℝ) * edist y y' := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
  have hv : Measurable fun ω => (fun i : Fin n => X i ω) := measurable_pi_iff.mpr fun i => hX i
  have e : (fun ω => parzenProcN Q (fun i => X i ω) n) = G ∘ fun ω (i : Fin n) => X i ω :=
    funext fun ω => (parzenProcN_extSample (fun i => X i ω) n).symm
  rw [e]
  exact hGL.continuous.measurable.comp hv

/-! ### `max_{i<n} |X_i| = o_P(n^{1/2})` under a finite second moment -/

section Prob

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}

/-- `n P(|X₀| ≥ ε √n) → 0` when `E X₀² < ∞`. -/
theorem tendsto_card_mul_measure_ge (hX : IIDSample μ P X)
    (h2 : ∫⁻ ω, ENNReal.ofReal (X 0 ω ^ 2) ∂P < ∞) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (n : ℝ≥0∞) * P {ω | ε * √(n : ℝ) ≤ |X 0 ω|}) atTop (𝓝 0) := by
  have hX0 := hX.measurable 0
  set A : ℕ → Set Ω := fun n => {ω | ε * √(n : ℝ) ≤ |X 0 ω|} with hAdef
  have hAm : ∀ n, MeasurableSet (A n) := fun n =>
    measurableSet_le measurable_const (continuous_abs.measurable.comp hX0)
  have hb : ∀ n : ℕ, (n : ℝ≥0∞) * P (A n) ≤ ENNReal.ofReal (1 / ε ^ 2) *
      ∫⁻ ω, (A n).indicator (fun ω => ENNReal.ofReal (X 0 ω ^ 2)) ω ∂P := by
    intro n
    rw [← lintegral_const_mul _ ((hX0.pow_const 2).ennreal_ofReal.indicator (hAm n)),
      ← lintegral_indicator_const (hAm n)]
    refine lintegral_mono fun ω => ?_
    by_cases hω : ω ∈ A n
    · rw [indicator_of_mem hω, indicator_of_mem hω, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      have hω' : ε * √(n : ℝ) ≤ |X 0 ω| := hω
      have hsq : (ε * √(n : ℝ)) ^ 2 ≤ X 0 ω ^ 2 := by
        rw [← sq_abs (X 0 ω)]; exact pow_le_pow_left₀ (by positivity) hω' 2
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hsq
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
      linarith
    · rw [indicator_of_notMem hω, indicator_of_notMem hω, mul_zero]
  have hlim : Tendsto (fun n : ℕ => ∫⁻ ω, (A n).indicator
      (fun ω => ENNReal.ofReal (X 0 ω ^ 2)) ω ∂P) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence (μ := P)
      (fun ω => ENNReal.ofReal (X 0 ω ^ 2)) (f := fun _ => 0)
      (fun n => (hX0.pow_const 2).ennreal_ofReal.indicator (hAm n))
      (fun n => ae_of_all _ fun ω => indicator_le_self _ _ ω) h2.ne
      (ae_of_all _ fun ω => ?_)
    · simpa using this
    · have ht : Tendsto (fun n : ℕ => ε * √(n : ℝ)) atTop atTop :=
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hε
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [ht.eventually_gt_atTop |X 0 ω|] with n hn
      rw [indicator_of_notMem (show ω ∉ A n from fun h => absurd h (not_le.mpr hn))]
  have hlim' := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1 / ε ^ 2)) hlim
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hlim'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim' (fun _ => zero_le) hb

/-- **The Parzen and quantile processes differ by `o_P(1)`** when `E X² < ∞`. -/
theorem tendstoInMeasure_parzenProcN_sub (hQ : IntegrableOn (quantile μ) (Ioo 0 1))
    (hX : IIDSample μ P X) (h2 : ∫⁻ ω, ENNReal.ofReal (X 0 ω ^ 2) ∂P < ∞) :
    TendstoInMeasure P (fun n ω => parzenProcN (quantile μ) (fun i => X i ω) n -
      quantProcN (quantile μ) (fun i => X i ω) n) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_card_mul_measure_ge hX h2 hε) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsub : {ω | ε ≤ ‖parzenProcN (quantile μ) (fun i => X i ω) n -
      quantProcN (quantile μ) (fun i => X i ω) n - 0‖} ⊆
      ⋃ i ∈ Finset.range n, {ω | ε * √(n : ℝ) ≤ |X i ω|} := by
    intro ω hω
    simp only [mem_ofPred_eq, sub_zero] at hω
    rw [norm_parzenProcN_sub hQ _ hn] at hω
    have hb := ordStat_sub_le (x := fun i => X i ω) hn
    obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_range_iff.mpr hn.ne')
      fun i => |X i ω|
    rw [hmax] at hb
    refine mem_biUnion hi ?_
    show ε * √(n : ℝ) ≤ |X i ω|
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnr
    have e : √(n : ℝ) * ((ordStat (fun i => X i ω) n n - ordStat (fun i => X i ω) n 1) / (2 * n))
        = (ordStat (fun i => X i ω) n n - ordStat (fun i => X i ω) n 1) / (2 * √(n : ℝ)) := by
      field_simp
      rw [Real.sq_sqrt hnr.le]; ring
    rw [e, le_div_iff₀ (by positivity)] at hω
    nlinarith
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans (le_of_eq ?_))
  rw [Finset.sum_congr rfl fun i _ => ?_, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hm : MeasurableSet {y : ℝ | ε * √(n : ℝ) ≤ |y|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  exact (hX.identDistrib i).measure_mem_eq hm

/-- **Parzen's estimator** (p. 3): if `Q ∈ L²(0, 1)`, then Property Q holds if and only if
`√n (Q̌_n - Q)` converges in distribution in `L¹(0, 1)`. -/
theorem propertyQ_iff_parzen
    (hQ2 : MemLp (quantile μ) 2 unifP) (hX : IIDSample μ P X) :
    PropertyQ μ ↔ ∃ (Ω'' : Type) (_ : MeasurableSpace Ω'') (P'' : Measure Ω'')
      (_ : IsProbabilityMeasure P'') (Z : Ω'' → L1Unit),
      TendstoInDistribution (fun n ω => parzenProcN (quantile μ) (fun i => X i ω) n) atTop Z
        (fun _ => P) P'' := by
  have hQ : IntegrableOn (quantile μ) (Ioo 0 1) := hQ2.integrable one_le_two
  -- `E X₀² < ∞`
  have h2 : ∫⁻ ω, ENNReal.ofReal (X 0 ω ^ 2) ∂P < ∞ := by
    have hX0 := hX.measurable 0
    have hm : Measurable fun y : ℝ => ENNReal.ofReal (y ^ 2) := (measurable_id.pow_const 2).ennreal_ofReal
    have hF := isCDF_cdf μ
    rw [← lintegral_map hm hX0, hX.map_eq, ← map_quantileMk_cdf μ,
      lintegral_map hm (measurable_quantileMk _)]
    refine lt_of_eq_of_lt (lintegral_congr_ae ?_) ((hQ2.integrable_sq).hasFiniteIntegral)
    filter_upwards [hF.quantileFn_ae_eq_quantileMk] with u hu
    rw [← hu, Real.enorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    rfl
  have hD := tendstoInMeasure_parzenProcN_sub hQ hX h2
  have hmP : ∀ n, AEMeasurable (fun ω => parzenProcN (quantile μ) (fun i => X i ω) n) P :=
    fun n => (measurable_parzenProcN hQ hX.measurable n).aemeasurable
  have hmQ : ∀ n, AEMeasurable (fun ω => quantProcN (quantile μ) (fun i => X i ω) n) P :=
    fun n => (measurable_quantProcN hQ hX.measurable n).aemeasurable
  rw [propertyQ_iff_exists_tendstoInDistribution hQ hX]
  constructor
  · rintro ⟨Ω'', _, P'', _, Z, h⟩
    exact ⟨Ω'', _, P'', _, Z, tendstoInDistribution_of_tendstoInMeasure_sub _ Z h hD hmP⟩
  · rintro ⟨Ω'', _, P'', _, Z, h⟩
    refine ⟨Ω'', _, P'', _, Z, tendstoInDistribution_of_tendstoInMeasure_sub _ Z h ?_ hmQ⟩
    have hneg : TendstoInMeasure P (fun n ω => quantProcN (quantile μ) (fun i => X i ω) n -
        parzenProcN (quantile μ) (fun i => X i ω) n) atTop (fun _ => 0) := by
      rw [tendstoInMeasure_iff_norm] at hD ⊢
      intro ε hε
      refine (hD ε hε).congr fun n => ?_
      congr 1
      ext ω
      simp only [mem_ofPred_eq, sub_zero, norm_sub_rev]
    exact hneg

end Prob

end QuantileProcess.QuantileL1
