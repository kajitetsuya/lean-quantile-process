/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.QuantileL1.LowerBound
import QuantileProcess.QuantileL1.MeasureCompare
import QuantileProcess.Core.Empirical.L1Distance
import QuantileProcess.QuantileL1.BridgeExists

/-!
# Necessity of Property Q (Theorem 3.2)

`propertyQ_of_tendstoInDistribution` (**Theorem 3.2**): if `Q ∈ L¹(0, 1)` and the quantile process
`√n (Q_n - Q)` converges in distribution in `L¹(0, 1)` to some `L¹(0, 1)`-valued random variable
`Z`, then `Q` has Property Q. Lemma 3.3 enters through `l1DistTightNecessity` (part (i), the
"only if" direction) and `l1DistSecondMoment` (part (ii), in the weaker form "`E ζ_n²` has a
finite limit"), both proved in `Core/Empirical/L1Distance.lean`. It also takes a Brownian bridge
`B` as an argument; its existence is not proved here.

The proof follows the paper:

* the norms `‖√n (Q_n - Q)‖₁ = √n ∫ |F_n - F| = ζ_n` are stochastically bounded, so (1) holds by
  Lemma 3.3(i);
* by the second-moment bound, `limsup E √n ∫_a^b |Q_n - Q| ≤ E ∫_a^b |Z|` (the inequality half
  of (47)), and `E ‖Z‖₁ < ∞`;
* with Lemma 3.4 this gives `E ∫_{(a,b)} |B| dQ ≤ E ∫_a^b |Z|` for all `0 ≤ a < b ≤ 1`, the
  open-interval form of (48).

The last step differs from the paper's ε-δ argument. The two sides of (48) are finite measures
`ρ = m dQ`, `m(u) = E|B(u)| > 0` on `(0, 1)`, and `ν(A) = E ∫_A |Z|`, which is absolutely
continuous. Comparison on open intervals gives `ρ ≤ ν` (`Measure.le_of_forall_Ioo_le`), so
`dQ ≪ λ` on `(0, 1)`, and `Q` is locally absolutely continuous
(`locallyAbsCont_of_absolutelyContinuous`).
-/

namespace QuantileProcess.QuantileL1

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

/-! ### The quantile process in `L¹(0, 1)` without Property Q -/

open Classical in
/-- The class of `√n (Q_n - Q)` in `L¹(0, 1)`, and `0` where that function is not integrable
(which does not happen for `n ≥ 1` when `Q ∈ L¹(0, 1)`, `integrable_quantProcFn`). -/
noncomputable def quantProcN (Q : ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ) : L1Unit :=
  if h : Integrable (fun u => √(n : ℝ) * (empQuantile x n u - Q u)) unifP then h.toL1 _ else 0

variable {Q : ℝ → ℝ}

theorem integrable_quantProcFn (hQ : IntegrableOn Q (Ioo 0 1)) (x : ℕ → ℝ) {n : ℕ}
    (hn : 0 < n) : Integrable (fun u => √(n : ℝ) * (empQuantile x n u - Q u)) unifP :=
  (((isIntegrableCDF_empCdf x hn).2).sub hQ).const_mul _

theorem coeFn_quantProcN (hQ : IntegrableOn Q (Ioo 0 1)) (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    (quantProcN Q x n : ℝ → ℝ) =ᵐ[unifP] fun u => √(n : ℝ) * (empQuantile x n u - Q u) := by
  rw [quantProcN, dite_eq_left (integrable_quantProcFn hQ x hn)]
  exact Integrable.coeFn_toL1 _

/-- `∫_A |y|` for `y ∈ L¹(0, 1)`. -/
noncomputable def setNorm (A : Set ℝ) (y : L1Unit) : ℝ := ∫ u in A, |(y : ℝ → ℝ) u| ∂unifP

theorem setNorm_nonneg (A : Set ℝ) (y : L1Unit) : 0 ≤ setNorm A y :=
  integral_nonneg fun _ => abs_nonneg _

theorem ofReal_setNorm (A : Set ℝ) (y : L1Unit) :
    ENNReal.ofReal (setNorm A y) = ∫⁻ u in A, ‖(y : ℝ → ℝ) u‖ₑ ∂unifP := by
  rw [setNorm, ofReal_integral_eq_lintegral_ofReal (L1.integrable_coeFn y).abs.restrict
    (ae_of_all _ fun _ => abs_nonneg _)]
  simp_rw [Real.enorm_eq_ofReal_abs]

theorem lipschitzWith_setNorm (A : Set ℝ) : LipschitzWith 1 (setNorm A) := by
  refine LipschitzWith.of_dist_le_mul fun h k => ?_
  have ih : Integrable (fun u => |(h : ℝ → ℝ) u|) unifP := (L1.integrable_coeFn h).abs
  have ik : Integrable (fun u => |(k : ℝ → ℝ) u|) unifP := (L1.integrable_coeFn k).abs
  have hhk : Integrable (fun u => |(h : ℝ → ℝ) u - (k : ℝ → ℝ) u|) unifP :=
    ((L1.integrable_coeFn h).sub (L1.integrable_coeFn k)).abs
  rw [NNReal.coe_one, one_mul, Real.dist_eq, setNorm, setNorm, ← integral_sub ih.restrict ik.restrict,
    dist_eq_norm, L1.norm_eq_integral_norm]
  calc |∫ u in A, (|(h : ℝ → ℝ) u| - |(k : ℝ → ℝ) u|) ∂unifP|
      ≤ ∫ u in A, |(|(h : ℝ → ℝ) u| - |(k : ℝ → ℝ) u|)| ∂unifP := abs_integral_le_integral_abs
    _ ≤ ∫ u in A, |(h : ℝ → ℝ) u - (k : ℝ → ℝ) u| ∂unifP :=
        integral_mono (ih.restrict.sub ik.restrict).abs hhk.restrict fun u =>
          abs_abs_sub_abs_le_abs_sub _ _
    _ ≤ ∫ u, |(h : ℝ → ℝ) u - (k : ℝ → ℝ) u| ∂unifP :=
        setIntegral_le_integral hhk (ae_of_all _ fun _ => abs_nonneg _)
    _ = ∫ u, ‖((h - k : L1Unit) : ℝ → ℝ) u‖ ∂unifP := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub h k] with u hu
        rw [hu, Pi.sub_apply, Real.norm_eq_abs]

theorem setNorm_mono {A A' : Set ℝ} (hAA' : A ⊆ A') (y : L1Unit) : setNorm A y ≤ setNorm A' y :=
  setIntegral_mono_set (L1.integrable_coeFn y).abs.integrableOn
    (ae_of_all _ fun _ => abs_nonneg _) (Eventually.of_forall hAA')

/-- `∫_A |√n (Q_n - Q)| = √n ∫_{A ∩ (0,1)} |Q_n - Q|` for `n ≥ 1`. -/
theorem ofReal_setNorm_quantProcN (hQ : IntegrableOn Q (Ioo 0 1)) (x : ℕ → ℝ) {n : ℕ}
    (hn : 0 < n) {A : Set ℝ} (hA : MeasurableSet A) :
    ENNReal.ofReal (setNorm A (quantProcN Q x n)) =
      ENNReal.ofReal √(n : ℝ) * ∫⁻ u in A ∩ Ioo 0 1, ‖empQuantile x n u - Q u‖ₑ := by
  rw [ofReal_setNorm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← Measure.restrict_restrict hA]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (coeFn_quantProcN hQ x hn)] with u hu
  rw [hu, enorm_mul, Real.enorm_of_nonneg (Real.sqrt_nonneg _)]

/-- `‖√n (Q_n - Q)‖_{L¹(0,1)} = √n ∫ |F_n - F| = ζ_n` for `n ≥ 1`. -/
theorem ofReal_setNorm_univ_quantProcN {F : ℝ → ℝ} (hF : IsCDF F)
    (hQ : IntegrableOn (quantileFn F) (Ioo 0 1)) (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    ENNReal.ofReal (setNorm univ (quantProcN (quantileFn F) x n)) =
      ENNReal.ofReal √(n : ℝ) * ∫⁻ t, ‖empCdf x n t - F t‖ₑ := by
  rw [ofReal_setNorm_quantProcN hQ x hn MeasurableSet.univ, univ_inter,
    lintegral_empQuantile_sub_eq hF x hn]

/-! ### Stochastic boundedness from convergence in distribution -/

/-- If `X_n → Z` in distribution and `N` is continuous, then `N(X_n)` is stochastically
bounded. -/
theorem stochBounded_of_tendstoInDistribution {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℕ → Ω → E} {Z : Ω' → E}
    (h : TendstoInDistribution X atTop Z (fun _ => P) P') {N : E → ℝ} (hN : Continuous N) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ᶠ n in atTop, P {ω | M < N (X n ω)} ≤ ENNReal.ofReal ε := by
  intro ε hε
  set g : ℝ → E → ℝ := fun M y => min (max (N y - M) 0) 1 with hgdef
  have hgc : ∀ M, Continuous (g M) := fun M =>
    ((hN.sub continuous_const).max continuous_const).min continuous_const
  have hg0 : ∀ M y, 0 ≤ g M y := fun M y => le_min (le_max_right _ _) zero_le_one
  have hg1 : ∀ M y, g M y ≤ 1 := fun M y => min_le_right _ _
  -- `E g_M(Z) → 0`
  have hlimZ : Tendsto (fun M : ℕ => ∫⁻ ω, ENNReal.ofReal (g M (Z ω)) ∂P') atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence' (μ := P') (fun _ => 1)
      (F := fun M : ℕ => fun ω => ENNReal.ofReal (g M (Z ω))) (f := fun _ => 0)
      (fun M => ((hgc M).measurable.comp_aemeasurable h.aemeasurable_limit).ennreal_ofReal)
      (fun M => ae_of_all _ fun ω => by
        simpa using ENNReal.ofReal_le_ofReal (hg1 M (Z ω)))
      (by simp) (ae_of_all _ fun ω => ?_)
    · simpa using this
    · obtain ⟨K, hK⟩ := exists_nat_ge (N (Z ω))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop K] with M hM
      have : N (Z ω) - M ≤ 0 := by linarith [(Nat.cast_le (α := ℝ)).mpr hM]
      simp [hgdef, max_eq_right this]
  obtain ⟨M, hM⟩ := (hlimZ.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
  have hlim := TendstoInDistribution.tendsto_lintegral_ofReal h (hgc M) (hg0 M) (hg1 M)
  refine ⟨M + 1, ?_⟩
  filter_upwards [hlim.eventually (gt_mem_nhds hM)] with n hn
  refine le_trans ?_ hn.le
  have hsub : {ω | ((M : ℝ) + 1) < N (X n ω)} ⊆ {ω | 1 ≤ ENNReal.ofReal (g M (X n ω))} := by
    intro ω hω
    have h1 : 1 ≤ N (X n ω) - M := by simp only [mem_ofPred_eq] at hω; linarith
    simp only [mem_ofPred_eq, hgdef, max_eq_left (by linarith : (0 : ℝ) ≤ N (X n ω) - M),
      min_eq_right h1, ENNReal.ofReal_one, le_refl]
  refine (measure_mono hsub).trans ?_
  have := mul_meas_ge_le_lintegral₀ (μ := P)
    (((hgc M).measurable.comp_aemeasurable (h.forall_aemeasurable n)).ennreal_ofReal) 1
  simpa using this

/-! ### Uniform integrability from a second-moment bound -/

theorem ofReal_le_min_add_sq_mul {t M : ℝ} (ht : 0 ≤ t) (hM : 0 < M) :
    ENNReal.ofReal t ≤
      ENNReal.ofReal (min t M) + ENNReal.ofReal t ^ 2 * (ENNReal.ofReal M)⁻¹ := by
  rcases le_total t M with h | h
  · rw [min_eq_left h]; exact le_self_add
  · have : t ≤ t ^ 2 / M := by rw [le_div_iff₀ hM]; nlinarith
    calc ENNReal.ofReal t ≤ ENNReal.ofReal (t ^ 2 / M) := ENNReal.ofReal_le_ofReal this
      _ = ENNReal.ofReal t ^ 2 * (ENNReal.ofReal M)⁻¹ := by
        rw [div_eq_mul_inv, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow ht,
          ENNReal.ofReal_inv_of_pos hM]
      _ ≤ _ := le_add_self

theorem ofReal_le_one_add_sq {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal t ≤ 1 + ENNReal.ofReal t ^ 2 := by
  rcases le_total t 1 with h | h
  · exact (ENNReal.ofReal_le_one.mpr h).trans le_self_add
  · rw [← ENNReal.ofReal_pow ht]
    exact (ENNReal.ofReal_le_ofReal (by nlinarith)).trans le_add_self

section UI

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y : ℕ → Ω → L1Unit}
  {Z : Ω' → L1Unit} (hconv : TendstoInDistribution Y atTop Z (fun _ => P) P') {C : ℝ≥0∞}
  (hbound : ∀ᶠ n in atTop, ∫⁻ ω, ENNReal.ofReal (setNorm univ (Y n ω)) ^ 2 ∂P ≤ C)

include hconv in
theorem tendsto_lintegral_min_setNorm (A : Set ℝ) (k : ℕ) :
    Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (min (setNorm A (Y n ω)) k) ∂P) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (min (setNorm A (Z ω)) k) ∂P')) :=
  TendstoInDistribution.tendsto_lintegral_ofReal hconv
    ((lipschitzWith_setNorm A).continuous.min continuous_const)
    (fun y => le_min (setNorm_nonneg A y) (Nat.cast_nonneg k)) (fun _ => min_le_right _ _)

include hconv hbound in
/-- The inequality half of (47): `limsup E ∫_A |Y_n| ≤ E ∫_A |Z|` under a second-moment bound. -/
theorem limsup_lintegral_setNorm_le (hC : C ≠ ∞) (A : Set ℝ) :
    limsup (fun n => ∫⁻ ω, ENNReal.ofReal (setNorm A (Y n ω)) ∂P) atTop ≤
      ∫⁻ ω, ENNReal.ofReal (setNorm A (Z ω)) ∂P' := by
  set T := ∫⁻ ω, ENNReal.ofReal (setNorm A (Z ω)) ∂P'
  have hcont : ∀ B, Continuous (setNorm B) := fun B => (lipschitzWith_setNorm B).continuous
  have hk : ∀ k : ℕ, 0 < k → limsup (fun n => ∫⁻ ω, ENNReal.ofReal (setNorm A (Y n ω)) ∂P)
      atTop ≤ T + C * (k : ℝ≥0∞)⁻¹ := by
    intro k hk0
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
    have hlim := tendsto_lintegral_min_setNorm hconv A k
    have hmin : ∫⁻ ω, ENNReal.ofReal (min (setNorm A (Z ω)) k) ∂P' ≤ T :=
      lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (min_le_left _ _)
    calc limsup (fun n => ∫⁻ ω, ENNReal.ofReal (setNorm A (Y n ω)) ∂P) atTop
        ≤ limsup (fun n => ∫⁻ ω, ENNReal.ofReal (min (setNorm A (Y n ω)) k) ∂P +
            C * (k : ℝ≥0∞)⁻¹) atTop := by
          refine limsup_le_limsup ?_
          filter_upwards [hbound] with n hn
          have hm1 : AEMeasurable (fun ω => ENNReal.ofReal (min (setNorm A (Y n ω)) k)) P :=
            (((hcont A).min continuous_const).measurable.comp_aemeasurable
              (hconv.forall_aemeasurable n)).ennreal_ofReal
          have hm2 : AEMeasurable (fun ω => ENNReal.ofReal (setNorm univ (Y n ω)) ^ 2) P :=
            ((hcont univ).measurable.comp_aemeasurable
              (hconv.forall_aemeasurable n)).ennreal_ofReal.pow_const 2
          calc ∫⁻ ω, ENNReal.ofReal (setNorm A (Y n ω)) ∂P
              ≤ ∫⁻ ω, (ENNReal.ofReal (min (setNorm A (Y n ω)) k) +
                  ENNReal.ofReal (setNorm univ (Y n ω)) ^ 2 * (ENNReal.ofReal k)⁻¹) ∂P := by
                refine lintegral_mono fun ω => (ofReal_le_min_add_sq_mul (setNorm_nonneg _ _)
                  hkpos).trans ?_
                gcongr
                exact setNorm_mono (subset_univ A) _
            _ = ∫⁻ ω, ENNReal.ofReal (min (setNorm A (Y n ω)) k) ∂P +
                  (∫⁻ ω, ENNReal.ofReal (setNorm univ (Y n ω)) ^ 2 ∂P) *
                    (ENNReal.ofReal k)⁻¹ := by
                rw [lintegral_add_left' hm1, lintegral_mul_const'' _ hm2]
            _ ≤ _ := by
                rw [ENNReal.ofReal_natCast]
                gcongr
      _ = ∫⁻ ω, ENNReal.ofReal (min (setNorm A (Z ω)) k) ∂P' + C * (k : ℝ≥0∞)⁻¹ :=
          (hlim.add tendsto_const_nhds).limsup_eq
      _ ≤ T + C * (k : ℝ≥0∞)⁻¹ := by gcongr
  have ht : Tendsto (fun k : ℕ => T + C * (k : ℝ≥0∞)⁻¹) atTop (𝓝 T) := by
    simpa using tendsto_const_nhds.add
      (ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hC))
  exact ge_of_tendsto ht ((eventually_gt_atTop 0).mono hk)

include hconv hbound in
/-- `E ‖Z‖₁ ≤ 1 + C`. -/
theorem lintegral_setNorm_univ_le :
    ∫⁻ ω, ENNReal.ofReal (setNorm univ (Z ω)) ∂P' ≤ 1 + C := by
  have hcont : Continuous (setNorm univ) := (lipschitzWith_setNorm univ).continuous
  have hk : ∀ k : ℕ, ∫⁻ ω, ENNReal.ofReal (min (setNorm univ (Z ω)) k) ∂P' ≤ 1 + C := by
    intro k
    refine le_of_tendsto (tendsto_lintegral_min_setNorm hconv univ k) ?_
    filter_upwards [hbound] with n hn
    calc ∫⁻ ω, ENNReal.ofReal (min (setNorm univ (Y n ω)) k) ∂P
        ≤ ∫⁻ ω, (1 + ENNReal.ofReal (setNorm univ (Y n ω)) ^ 2) ∂P :=
          lintegral_mono fun ω => (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans
            (ofReal_le_one_add_sq (setNorm_nonneg _ _))
      _ = 1 + ∫⁻ ω, ENNReal.ofReal (setNorm univ (Y n ω)) ^ 2 ∂P := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ 1 + C := by gcongr
  refine le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone
    (fun k => ((hcont.min continuous_const).measurable.comp_aemeasurable
      hconv.aemeasurable_limit).ennreal_ofReal)
    (ae_of_all _ fun ω k l hkl => ENNReal.ofReal_le_ofReal
      (min_le_min_left _ (Nat.cast_le.mpr hkl)))
    (ae_of_all _ fun ω => ?_)) hk
  obtain ⟨K, hK⟩ := exists_nat_ge (setNorm univ (Z ω))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop K] with k hk
  show _ = ENNReal.ofReal (min (setNorm univ (Z ω)) k)
  rw [min_eq_left (hK.trans (Nat.cast_le.mpr hk))]

end UI

/-! ### The two measures in (48) -/

section Bridge

variable {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {B : ℝ → Ω' → ℝ}

/-- `m(u) = E|B(u)|`, with `u` clamped to `[0, 1]`. -/
noncomputable def bridgeAbsMean (B : ℝ → Ω' → ℝ) (P' : Measure Ω') (u : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ‖B (projIcc 0 1 zero_le_one u) ω‖ₑ ∂P'

omit [IsProbabilityMeasure P'] in
theorem bridgeAbsMean_of_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    bridgeAbsMean B P' u = ∫⁻ ω, ‖B u ω‖ₑ ∂P' := by
  simp [bridgeAbsMean, projIcc_of_mem zero_le_one hu]

theorem measurable_bridgeAbsMean (hB : IsBrownianBridge B P') :
    Measurable (bridgeAbsMean B P') := by
  set B' : ℝ → Ω' → ℝ := fun t ω => B (projIcc 0 1 zero_le_one t) ω
  have hcont : ∀ ω, Continuous fun t => B' t ω := fun ω =>
    (hB.continuousOn ω).comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun t => Subtype.mem _
  have hm : Measurable (Function.uncurry B') :=
    measurable_uncurry_of_continuous_of_measurable hcont fun t => hB.measurable _
  exact hm.enorm.lintegral_prod_right'

theorem bridgeAbsMean_pos (hB : IsBrownianBridge B P') {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 < bridgeAbsMean B P' u := by
  rw [bridgeAbsMean_of_mem (Ioo_subset_Icc_self hu)]
  refine pos_iff_ne_zero.mpr fun h0 => ?_
  rw [lintegral_eq_zero_iff (hB.measurable u).enorm] at h0
  have hsq := hB.integral_sq (Ioo_subset_Icc_self hu)
  have h2 : (fun ω => B u ω ^ 2) =ᵐ[P'] 0 := h0.mono fun ω h => by
    simp only [Pi.zero_apply, enorm_eq_zero] at h
    simp [h]
  rw [integral_congr_ae h2] at hsq
  simp only [Pi.zero_apply, integral_zero] at hsq
  nlinarith [hu.1, hu.2]

/-- `∫_{(a,b)} m dQ = E ∫ 1(a < F(x) < b) |B(F(x))| dx` for `0 ≤ a`, `b ≤ 1`. -/
theorem withDensity_bridgeAbsMean_Ioo (hB : IsBrownianBridge B P') {F : ℝ → ℝ} (hF : IsCDF F)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    (lsMeasure F).withDensity (bridgeAbsMean B P') (Ioo a b) =
      ∫⁻ ω', (∫⁻ x, (Ioo a b).indicator (fun t => ‖B t ω'‖ₑ) (F x)) ∂P' := by
  have hm := measurable_bridgeAbsMean hB
  rw [withDensity_apply _ measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
    hF.lintegral_lsMeasure (hm.indicator measurableSet_Ioo),
    setLIntegral_eq_of_support_subset (fun x hx => ?_)]
  · have hj : Measurable (Function.uncurry fun x ω' =>
        (Ioo a b).indicator (fun t => ‖B t ω'‖ₑ) (F x)) := by
      have e : (Function.uncurry fun x ω' => (Ioo a b).indicator (fun t => ‖B t ω'‖ₑ) (F x)) =
          (Prod.fst ⁻¹' (F ⁻¹' Ioo a b)).indicator
            (fun p : ℝ × Ω' => ‖B (F p.1) p.2‖ₑ) := by
        funext p
        show (Ioo a b).indicator (fun t => ‖B t p.2‖ₑ) (F p.1) = _
        by_cases hp : F p.1 ∈ Ioo a b
        · rw [indicator_of_mem hp, indicator_of_mem (show p ∈ Prod.fst ⁻¹' (F ⁻¹' Ioo a b)
            from hp)]
        · rw [indicator_of_notMem hp, indicator_of_notMem (show p ∉ Prod.fst ⁻¹' (F ⁻¹' Ioo a b)
            from hp)]
      rw [e]
      exact ((hB.measurable_comp hF).comp measurable_swap).enorm.indicator
        ((measurableSet_Ioo.preimage hF.measurable).preimage measurable_fst)
    rw [← lintegral_lintegral_swap hj.aemeasurable]
    refine lintegral_congr fun x => ?_
    by_cases hx : F x ∈ Ioo a b
    · simp only [indicator_of_mem hx]
      exact bridgeAbsMean_of_mem ⟨hF.nonneg x, hF.le_one x⟩
    · simp [indicator_of_notMem hx]
  · by_contra h
    refine (Function.mem_support.mp hx) (indicator_of_notMem (fun h' => h ?_) _)
    exact ⟨by linarith [h'.1], by linarith [h'.2]⟩

end Bridge

section MeanNorm

variable {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''}

/-- `ν(A) = E ∫_A |Z|` for an `L¹(0, 1)`-valued random variable `Z`. -/
noncomputable def meanNormMeasure (Z : Ω'' → L1Unit) (P'' : Measure Ω'') (hZ : AEMeasurable Z P'') :
    Measure ℝ :=
  Measure.ofMeasurable (fun A _ => ∫⁻ ω, ∫⁻ u in A, ‖(Z ω : ℝ → ℝ) u‖ₑ ∂unifP ∂P'')
    (by simp) fun f hf hd => by
      simp_rw [lintegral_iUnion hf hd]
      refine lintegral_tsum fun i => ?_
      have e : (fun ω => ∫⁻ u in f i, ‖(Z ω : ℝ → ℝ) u‖ₑ ∂unifP) =
          fun ω => ENNReal.ofReal (setNorm (f i) (Z ω)) := funext fun ω => (ofReal_setNorm _ _).symm
      rw [e]
      exact ((lipschitzWith_setNorm _).continuous.measurable.comp_aemeasurable hZ).ennreal_ofReal

theorem meanNormMeasure_apply {Z : Ω'' → L1Unit} (hZ : AEMeasurable Z P'') {A : Set ℝ}
    (hA : MeasurableSet A) :
    meanNormMeasure Z P'' hZ A = ∫⁻ ω, ENNReal.ofReal (setNorm A (Z ω)) ∂P'' := by
  rw [meanNormMeasure, Measure.ofMeasurable_apply _ hA]
  simp_rw [ofReal_setNorm]

theorem meanNormMeasure_absolutelyContinuous {Z : Ω'' → L1Unit} (hZ : AEMeasurable Z P'') :
    meanNormMeasure Z P'' hZ ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  rw [meanNormMeasure, Measure.ofMeasurable_apply _ hA]
  refine (lintegral_congr fun ω => ?_).trans lintegral_zero
  exact setLIntegral_measure_zero _ _ (measure_mono_null (fun _ h => h)
    (by rw [Measure.restrict_apply hA]; exact measure_mono_null inter_subset_left h0))

end MeanNorm

/-! ### Theorem 3.2 -/

/-- **Theorem 3.2** (necessity of Property Q): if `Q ∈ L¹(0, 1)` and the quantile process
`√n (Q_n - Q)` converges in distribution in `L¹(0, 1)` to some `L¹(0, 1)`-valued random variable,
then `Q` has Property Q. Lemma 3.3 enters through `l1DistTightNecessity` (part (i)) and
`l1DistSecondMoment` (part (ii)); a Brownian bridge `B` is taken as given. -/
theorem propertyQ_of_tendstoInDistribution {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hQ : IntegrableOn (quantile μ) (Ioo 0 1))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : IIDSample μ P X) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {B : ℝ → Ω' → ℝ} (hB : IsBrownianBridge B P')
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {Z : Ω'' → L1Unit}
    (hconv : TendstoInDistribution (fun n ω => quantProcN (quantile μ) (fun i => X i ω) n)
      atTop Z (fun _ => P) P'') :
    PropertyQ μ := by
  have hF := isCDF_cdf μ
  have hζ : ∀ n, 0 < n → ∀ ω, ENNReal.ofReal
      (setNorm univ (quantProcN (quantile μ) (fun i => X i ω) n)) =
      ENNReal.ofReal √(n : ℝ) * ∫⁻ t, ‖empCdf (fun i => X i ω) n t - cdf μ t‖ₑ :=
    fun n hn ω => ofReal_setNorm_univ_quantProcN hF hQ _ hn
  -- Step 1: condition (1), by Lemma 3.3(i)
  have hPQ' : ∫⁻ x, ENNReal.ofReal √(cdf μ x * (1 - cdf μ x)) < ∞ := by
    refine l1DistTightNecessity μ P X hX fun ε hε => ?_
    obtain ⟨M, hM⟩ := stochBounded_of_tendstoInDistribution hconv
      (lipschitzWith_setNorm univ).continuous ε hε
    refine ⟨M, ?_⟩
    filter_upwards [hM, eventually_gt_atTop 0] with n hn hn0
    refine le_trans (measure_mono fun ω hω => ?_) hn
    have hω' : ENNReal.ofReal M < ENNReal.ofReal
        (setNorm univ (quantProcN (quantile μ) (fun i => X i ω) n)) := by
      rw [hζ n hn0 ω]; exact hω
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp hω').1
  -- Step 2: the second-moment bound, by Lemma 3.3(ii)
  obtain ⟨C, hC, hlim⟩ := l1DistSecondMoment μ P X hX hPQ'
  have hbound : ∀ᶠ n in atTop, ∫⁻ ω, ENNReal.ofReal
      (setNorm univ (quantProcN (quantile μ) (fun i => X i ω) n)) ^ 2 ∂P ≤ C + 1 := by
    filter_upwards [hlim.eventually (gt_mem_nhds (ENNReal.lt_add_right hC.ne one_ne_zero)),
      eventually_gt_atTop 0] with n hn hn0
    refine le_of_eq_of_le (lintegral_congr fun ω => ?_) hn.le
    rw [hζ n hn0 ω]
  have hC1 : C + 1 ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hC.ne, ENNReal.one_ne_top⟩
  -- Step 3: (48) on open intervals
  set ρ := (lsMeasure (cdf μ)).withDensity (bridgeAbsMean B P') with hρdef
  set ν := meanNormMeasure Z P'' hconv.aemeasurable_limit with hνdef
  have hE : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → ρ (Ioo a b) ≤ ν (Ioo a b) := by
    intro a b ha hb
    rw [hρdef, withDensity_bridgeAbsMean_Ioo hB hF ha hb, hνdef,
      meanNormMeasure_apply _ measurableSet_Ioo]
    refine (lintegral_bridge_le_liminf hPQ' hX hB ha hb).trans (le_trans liminf_le_limsup ?_)
    refine le_of_eq_of_le (limsup_congr ?_)
      (limsup_lintegral_setNorm_le hconv hbound hC1 (Ioo a b))
    filter_upwards [eventually_gt_atTop 0] with n hn0
    refine lintegral_congr fun ω => ?_
    rw [ofReal_setNorm_quantProcN hQ _ hn0 measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo ha hb)]
  -- Step 4: `ρ ≤ ν`, hence `dQ ≪ λ`
  have hνfin : ν univ < ∞ := by
    rw [hνdef, meanNormMeasure_apply _ MeasurableSet.univ]
    exact (lintegral_setNorm_univ_le hconv hbound).trans_lt
      (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hC1.lt_top⟩)
  have : IsFiniteMeasure ν := ⟨hνfin⟩
  have hρc : ρ (Ioo 0 1)ᶜ = 0 :=
    withDensity_absolutelyContinuous _ _ hF.lsMeasure_compl_Ioo
  have hρsplit : ∀ s : Set ℝ, ρ s ≤ ρ (s ∩ Ioo 0 1) := by
    intro s
    calc ρ s ≤ ρ (s ∩ Ioo 0 1 ∪ (Ioo 0 1)ᶜ) :=
          measure_mono fun y hy => by
            by_cases h : y ∈ Ioo (0 : ℝ) 1
            · exact Or.inl ⟨hy, h⟩
            · exact Or.inr h
      _ ≤ ρ (s ∩ Ioo 0 1) + ρ (Ioo 0 1)ᶜ := measure_union_le _ _
      _ = ρ (s ∩ Ioo 0 1) := by rw [hρc, add_zero]
  have : IsFiniteMeasure ρ := ⟨by
    refine ((hρsplit univ).trans ?_).trans_lt hνfin
    rw [univ_inter]
    exact (hE 0 1 le_rfl le_rfl).trans (measure_mono (subset_univ _))⟩
  have hcomp : ∀ a b : ℝ, a < b → ρ (Ioo a b) ≤ ν (Ioo a b) := by
    intro a b _
    have e : Ioo a b ∩ Ioo 0 1 = Ioo (max a 0) (min b 1) := by
      ext y
      simp only [mem_inter_iff, mem_Ioo, max_lt_iff, lt_min_iff]
      tauto
    refine (hρsplit _).trans ?_
    rw [e]
    exact (hE _ _ (le_max_right _ _) (min_le_right _ _)).trans
      (measure_mono (Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)))
  have hρac : ρ ≪ volume := (Measure.absolutelyContinuous_of_le
    (Measure.le_of_forall_Ioo_le hcomp)).trans (meanNormMeasure_absolutelyContinuous _)
  have hQac : lsMeasure (cdf μ) ≪ volume := by
    refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    have h1 : ρ A = 0 := hρac h0
    rw [hρdef, withDensity_apply _ hA, lintegral_eq_zero_iff (measurable_bridgeAbsMean hB)] at h1
    have h2 : ∀ᵐ u ∂(lsMeasure (cdf μ)).restrict A, False := by
      filter_upwards [h1, ae_restrict_of_ae hF.ae_lsMeasure_mem_Ioo] with u hu hu'
      exact (bridgeAbsMean_pos hB hu').ne' hu
    rw [ae_iff] at h2
    simpa [Measure.restrict_apply_univ] using h2
  exact ⟨locallyAbsCont_of_absolutelyContinuous hF hQac, by
    rw [lintegral_sqrt_lsMeasure hF]; exact hPQ'⟩

/-- **Theorem 3.2** without a Brownian bridge argument: the bridge is built from Brownian motion
(`exists_isBrownianBridge`, from `External.brownianExists`). -/
theorem propertyQ_of_tendstoInDistribution_of_brownianExists
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hQ : IntegrableOn (quantile μ) (Ioo 0 1))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : IIDSample μ P X) {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''}
    [IsProbabilityMeasure P''] {Z : Ω'' → L1Unit}
    (hconv : TendstoInDistribution (fun n ω => quantProcN (quantile μ) (fun i => X i ω) n)
      atTop Z (fun _ => P) P'') :
    PropertyQ μ := by
  obtain ⟨Ω', _, P', _, B, hB⟩ := exists_isBrownianBridge
  exact propertyQ_of_tendstoInDistribution hQ hX hB hconv

end QuantileProcess.QuantileL1
