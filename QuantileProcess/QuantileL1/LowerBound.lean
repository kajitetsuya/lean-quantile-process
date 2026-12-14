/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.QuantileL1.QuantileTheorem
import QuantileProcess.QuantileL1.IntroClaims

/-!
# A lower bound for the local `L¹` norm of the quantile process (Lemma 3.4)

Let `μ` satisfy (1), `∫ √(F(1-F)) < ∞`, let `X` be an i.i.d. sample from `μ`, and let `B` be a
Brownian bridge. For `0 ≤ a ≤ b ≤ 1`,
`liminf_n E √n ∫_a^b |Q_n - Q| ≥ E ∫ 1(a < F(x) < b) |B(F(x))| dx` (`lintegral_bridge_le_liminf`).
By Lemma A.2 the right side is `E ∫_{(a,b)} |B| dQ`.

The proof differs from the paper's. It needs neither continuity of `Q` at `a` and `b` nor uniform
integrability (Lemma 3.3(ii)):

* `lintegral_midSet_le`: for cdfs `G` and `F`,
  `∫_{S_δ} min(|G - F|, δ) ≤ ∫_a^b |G⁻¹ - F⁻¹|` where `S_δ = {a + δ ≤ F ≤ b - δ}`;
* for `√n δ ≥ M` this gives `√n ∫_a^b |Q_n - Q| ≥ Ψ(√n (F_n - F))` with the bounded Lipschitz
  functional `Ψ(h) = ∫_{S_δ} min(|h|, M)` on `L¹(ℝ)`;
* Lemma 3.2 gives `E Ψ(√n (F_n - F)) → E Ψ(B ∘ F)`, and monotone convergence in `δ ↓ 0`,
  `M ↑ ∞` gives the bound.
-/

namespace QuantileProcess.QuantileL1

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal BoundedContinuousFunction

variable {F G : ℝ → ℝ} {a b δ : ℝ}

/-! ### The pointwise bound -/

/-- If `a + δ ≤ B ≤ b - δ` then `min(|A - B|, δ) ≤ ∫_a^b |1(u ≤ A) - 1(u ≤ B)| du`. -/
theorem ofReal_min_le_lintegral_Ioo {A Bv : ℝ} (hδ : 0 ≤ δ) (hB1 : a + δ ≤ Bv)
    (hB2 : Bv ≤ b - δ) :
    ENNReal.ofReal (min |A - Bv| δ) ≤
      ∫⁻ u in Ioo a b, ‖(if u ≤ A then (1 : ℝ) else 0) - (if u ≤ Bv then 1 else 0)‖ₑ := by
  set c := min |A - Bv| δ with hcdef
  have hcA : c ≤ |A - Bv| := min_le_left _ _
  have hcδ : c ≤ δ := min_le_right _ _
  have key : ∀ l, Ioo l (l + c) ⊆ Ioo a b → (∀ u ∈ Ioo l (l + c), (1 : ℝ≥0∞) ≤
      ‖(if u ≤ A then (1 : ℝ) else 0) - (if u ≤ Bv then 1 else 0)‖ₑ) →
      ENNReal.ofReal c ≤
        ∫⁻ u in Ioo a b, ‖(if u ≤ A then (1 : ℝ) else 0) - (if u ≤ Bv then 1 else 0)‖ₑ := by
    intro l hsub hpt
    calc ENNReal.ofReal c = volume (Ioo l (l + c)) := by rw [Real.volume_Ioo]; congr 1; ring
      _ = ∫⁻ u in Ioo a b, (Ioo l (l + c)).indicator 1 u := by
          rw [lintegral_indicator_one measurableSet_Ioo, Measure.restrict_apply measurableSet_Ioo,
            inter_eq_left.mpr hsub]
      _ ≤ _ := lintegral_mono fun u => by
          by_cases hu : u ∈ Ioo l (l + c)
          · rw [indicator_of_mem hu, Pi.one_apply]; exact hpt u hu
          · rw [indicator_of_notMem hu]; exact zero_le
  rcases le_total Bv A with h | h
  · have hc : c ≤ A - Bv := by rwa [abs_of_nonneg (sub_nonneg.mpr h)] at hcA
    refine key Bv (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩) fun u hu => ?_
    have h1 : u ≤ A := by linarith [hu.2]
    have h2 : ¬ u ≤ Bv := not_le.mpr hu.1
    simp [h1, h2]
  · have hc : c ≤ Bv - A := by rwa [abs_of_nonpos (sub_nonpos.mpr h), neg_sub] at hcA
    refine key (Bv - c) (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩) fun u hu => ?_
    have h1 : ¬ u ≤ A := not_le.mpr (by linarith [hu.1])
    have h2 : u ≤ Bv := by linarith [hu.2]
    simp [h1, h2]

/-- `S_δ = {x : a + δ ≤ F(x) ≤ b - δ}`. -/
def midSet (F : ℝ → ℝ) (a b δ : ℝ) : Set ℝ := {x | a + δ ≤ F x ∧ F x ≤ b - δ}

theorem measurableSet_midSet (hF : IsCDF F) : MeasurableSet (midSet F a b δ) :=
  (measurableSet_le measurable_const hF.measurable).inter
    (measurableSet_le hF.measurable measurable_const)

/-- `S_δ` is bounded when `0 < a + δ` and `b - δ < 1`. -/
theorem volume_midSet_lt_top (hF : IsCDF F) (h1 : 0 < a + δ) (h2 : b - δ < 1) :
    volume (midSet F a b δ) < ∞ := by
  obtain ⟨L, hL⟩ := eventually_atBot.mp (hF.tendsto_atBot.eventually (gt_mem_nhds h1))
  obtain ⟨U, hU⟩ := eventually_atTop.mp (hF.tendsto_atTop.eventually (lt_mem_nhds h2))
  refine (measure_mono (t := Icc L U) fun x hx => ?_).trans_lt measure_Icc_lt_top
  exact ⟨(not_le.mp fun h => not_le.mpr (hL x h) hx.1).le,
    (not_le.mp fun h => not_le.mpr (hU x h) hx.2).le⟩

/-- `∫_{S_δ} min(|G - F|, δ) ≤ ∫_a^b |G⁻¹ - F⁻¹|` for cdfs `G`, `F` and `0 ≤ a`, `b ≤ 1`. -/
theorem lintegral_midSet_le (hF : IsCDF F) (hG : IsCDF G) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hδ : 0 ≤ δ) :
    ∫⁻ x in midSet F a b δ, ENNReal.ofReal (min |G x - F x| δ) ≤
      ∫⁻ u in Ioo a b, ‖quantileFn G u - quantileFn F u‖ₑ := by
  have hjoint : Measurable (Function.uncurry fun u x =>
      ‖(if u ≤ G x then (1 : ℝ) else 0) - (if u ≤ F x then 1 else 0)‖ₑ) := by
    refine Measurable.enorm (Measurable.sub ?_ ?_) <;>
      refine Measurable.ite (measurableSet_le measurable_fst ?_) measurable_const measurable_const
    · exact hG.measurable.comp measurable_snd
    · exact hF.measurable.comp measurable_snd
  calc ∫⁻ x in midSet F a b δ, ENNReal.ofReal (min |G x - F x| δ)
      ≤ ∫⁻ x in midSet F a b δ, ∫⁻ u in Ioo a b,
          ‖(if u ≤ G x then (1 : ℝ) else 0) - (if u ≤ F x then 1 else 0)‖ₑ :=
        setLIntegral_mono' (measurableSet_midSet hF) fun x hx =>
          ofReal_min_le_lintegral_Ioo hδ hx.1 hx.2
    _ ≤ ∫⁻ x, ∫⁻ u in Ioo a b,
          ‖(if u ≤ G x then (1 : ℝ) else 0) - (if u ≤ F x then 1 else 0)‖ₑ :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ u in Ioo a b, ∫⁻ x,
          ‖(if u ≤ G x then (1 : ℝ) else 0) - (if u ≤ F x then 1 else 0)‖ₑ :=
        (lintegral_lintegral_swap hjoint.aemeasurable).symm
    _ = ∫⁻ u in Ioo a b, ‖quantileFn G u - quantileFn F u‖ₑ := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
        rw [Real.enorm_eq_ofReal_abs,
          ofReal_abs_quantileFn_sub hG hF (Ioo_subset_Ioo ha hb hu)]

/-! ### A bounded Lipschitz functional on `L¹(ℝ)` -/

/-- `Ψ(h) = ∫_S min(|h|, M)`. -/
noncomputable def truncInt (S : Set ℝ) (M : ℝ) (h : L1Real) : ℝ := ∫ x in S, min |h x| M

theorem integrable_min_abs (h : L1Real) {M : ℝ} (hM : 0 ≤ M) (S : Set ℝ) :
    Integrable (fun x => min |(h : ℝ → ℝ) x| M) (volume.restrict S) := by
  refine ((L1.integrable_coeFn h).norm.restrict).mono'
    ((continuous_abs.min continuous_const).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable h).restrict) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) hM), Real.norm_eq_abs]
  exact min_le_left _ _

theorem truncInt_nonneg (S : Set ℝ) {M : ℝ} (hM : 0 ≤ M) (h : L1Real) : 0 ≤ truncInt S M h :=
  integral_nonneg fun _ => le_min (abs_nonneg _) hM

theorem truncInt_le (S : Set ℝ) (hS : volume S < ∞) {M : ℝ} (hM : 0 ≤ M) (h : L1Real) :
    truncInt S M h ≤ M * (volume S).toReal := by
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun x => min |(h : ℝ → ℝ) x| M)
    (C := M) hS fun x _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) hM)]; exact min_le_right _ _
  rw [Real.norm_eq_abs] at this
  calc truncInt S M h ≤ |truncInt S M h| := le_abs_self _
    _ ≤ M * volume.real S := this
    _ = M * (volume S).toReal := by rw [measureReal_def]

theorem lipschitzWith_truncInt (S : Set ℝ) {M : ℝ} (hM : 0 ≤ M) :
    LipschitzWith 1 (truncInt S M) := by
  refine LipschitzWith.of_dist_le_mul fun h k => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, truncInt, truncInt,
    ← integral_sub (integrable_min_abs h hM S) (integrable_min_abs k hM S), dist_eq_norm,
    L1.norm_eq_integral_norm]
  have hhk : Integrable (fun x => |(h : ℝ → ℝ) x - (k : ℝ → ℝ) x|) volume :=
    ((L1.integrable_coeFn h).sub (L1.integrable_coeFn k)).abs
  calc |∫ x in S, (min |(h : ℝ → ℝ) x| M - min |(k : ℝ → ℝ) x| M)|
      ≤ ∫ x in S, |min |(h : ℝ → ℝ) x| M - min |(k : ℝ → ℝ) x| M| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x in S, |(h : ℝ → ℝ) x - (k : ℝ → ℝ) x| := by
        refine integral_mono ((integrable_min_abs h hM S).sub (integrable_min_abs k hM S)).abs
          hhk.restrict fun x => ?_
        refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
        simp only [sub_self, abs_zero]
        exact max_le (abs_abs_sub_abs_le_abs_sub _ _) (abs_nonneg _)
    _ ≤ ∫ x, |(h : ℝ → ℝ) x - (k : ℝ → ℝ) x| :=
        setIntegral_le_integral hhk (ae_of_all _ fun _ => abs_nonneg _)
    _ = ∫ x, ‖((h - k : L1Real) : ℝ → ℝ) x‖ := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub h k] with x hx
        rw [hx, Pi.sub_apply, Real.norm_eq_abs]

theorem lintegral_ofReal_comp_eq {E : Type*} [MeasurableSpace E] {Ω₀ : Type*}
    [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsFiniteMeasure P₀] {Y : Ω₀ → E}
    (hY : AEMeasurable Y P₀) {g : E → ℝ} (hg : Measurable g) {C : ℝ} (h0 : ∀ x, 0 ≤ g x)
    (hC : ∀ x, g x ≤ C) :
    ∫⁻ ω, ENNReal.ofReal (g (Y ω)) ∂P₀ = ENNReal.ofReal (∫ ω, g (Y ω) ∂P₀) := by
  rw [ofReal_integral_eq_lintegral_ofReal]
  · refine Integrable.of_bound (hg.comp_aemeasurable hY).aestronglyMeasurable C
      (ae_of_all _ fun ω => ?_)
    simp only [Real.norm_eq_abs, abs_of_nonneg (h0 _)]
    exact hC _
  · exact ae_of_all _ fun _ => h0 _

/-- Convergence in distribution gives convergence of `E g(X_n)` for continuous `g` with
`0 ≤ g ≤ C`, in `ℝ≥0∞`. -/
theorem TendstoInDistribution.tendsto_lintegral_ofReal {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℕ → Ω → E} {Z : Ω' → E}
    (h : TendstoInDistribution X atTop Z (fun _ => P) P') {g : E → ℝ} (hg : Continuous g)
    {C : ℝ} (h0 : ∀ x, 0 ≤ g x) (hC : ∀ x, g x ≤ C) :
    Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (g (X n ω)) ∂P) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (g (Z ω)) ∂P')) := by
  set f : E →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨g, hg⟩ C fun x y => by
    simp only [ContinuousMap.coe_mk, Real.dist_eq]
    rw [abs_le]; constructor <;> linarith [h0 x, h0 y, hC x, hC y]
  have ht := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ h.forall_aemeasurable
    h.aemeasurable_limit).mp h f
  have e1 : (fun n => ∫⁻ ω, ENNReal.ofReal (g (X n ω)) ∂P) =
      fun n => ENNReal.ofReal (∫ ω, f (X n ω) ∂P) := funext fun n =>
    lintegral_ofReal_comp_eq (h.forall_aemeasurable n) hg.measurable h0 hC
  rw [e1, lintegral_ofReal_comp_eq h.aemeasurable_limit hg.measurable h0 hC]
  exact ENNReal.tendsto_ofReal ht

/-! ### Lemma 3.4 -/

section Lemma34

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
  (hPQ' : ∫⁻ x, ENNReal.ofReal √(cdf μ x * (1 - cdf μ x)) < ∞)
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
  (hX : IIDSample μ P X) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
  [IsProbabilityMeasure P'] {B : ℝ → Ω' → ℝ} (hB : IsBrownianBridge B P')

/-- `min(√n t, M) ≤ √n min(t, δ)` when `√n δ ≥ M`. -/
theorem min_mul_le_mul_min {r t δ M : ℝ} (hM : M ≤ r * δ) :
    min (r * t) M ≤ r * min t δ := by
  rcases le_total t δ with h | h
  · rw [min_eq_left h]; exact min_le_left _ _
  · rw [min_eq_right h]; exact (min_le_right _ _).trans hM

include hPQ' hX hB in
/-- **Lemma 3.4** (in the form used here): under (1), for `0 ≤ a` and `b ≤ 1`,
`E ∫ 1(a < F(x) < b) |B(F(x))| dx ≤ liminf_n E √n ∫_a^b |Q_n - Q|`. The paper states it for
continuity points `a < b` of `Q` with `∫_{[a,b)} |B| dQ` on the left; at continuity points the
two left sides agree (Lemma A.2). -/
theorem lintegral_bridge_le_liminf (ha : 0 ≤ a) (hb : b ≤ 1) :
    ∫⁻ ω', (∫⁻ x, (Ioo a b).indicator (fun t => ‖B t ω'‖ₑ) (cdf μ x)) ∂P' ≤
      liminf (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal √(n : ℝ) *
        (∫⁻ u in Ioo a b, ‖empQuantile (fun i => X i ω) n u - quantile μ u‖ₑ) ∂P) atTop := by
  have hF := isCDF_cdf μ
  set δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hδdef
  have hδpos : ∀ k, 0 < δ k := fun k => by positivity
  have hδanti : ∀ k l : ℕ, k ≤ l → δ l ≤ δ k := fun k l hkl => by
    simp only [hδdef]
    gcongr
  set S : ℕ → Set ℝ := fun k => midSet (cdf μ) a b (δ k) with hSdef
  have hSmono : ∀ k l : ℕ, k ≤ l → S k ⊆ S l := fun k l hkl y hy =>
    ⟨by linarith [hy.1, hδanti k l hkl], by linarith [hy.2, hδanti k l hkl]⟩
  set g : ℕ → Ω' → ℝ≥0∞ := fun k ω' =>
    ∫⁻ x, (S k).indicator (fun x => ENNReal.ofReal (min |B (cdf μ x) ω'| k)) x with hgdef
  -- each `E g_k` is a lower bound
  have hk : ∀ k, ∫⁻ ω', g k ω' ∂P' ≤ liminf (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal √(n : ℝ) *
        (∫⁻ u in Ioo a b, ‖empQuantile (fun i => X i ω) n u - quantile μ u‖ₑ) ∂P) atTop := by
    intro k
    have hSm : MeasurableSet (S k) := measurableSet_midSet hF
    have hS : volume (S k) < ∞ :=
      volume_midSet_lt_top hF (by linarith [hδpos k]) (by linarith [hδpos k])
    have hM : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hlim := TendstoInDistribution.tendsto_lintegral_ofReal
      (tendstoInDistribution_empProcL1_bridge_of_lintegral hX hB hPQ')
      (lipschitzWith_truncInt (S k) hM).continuous (truncInt_nonneg (S k) hM)
      (truncInt_le (S k) hS hM)
    have hZ : ∫⁻ ω', ENNReal.ofReal (truncInt (S k) k (bridgeL1 B (cdf μ) ω')) ∂P' =
        ∫⁻ ω', g k ω' ∂P' := by
      refine lintegral_congr_ae ?_
      filter_upwards [coeFn_bridgeL1 hB hF hPQ'] with ω' hω'
      rw [truncInt, ofReal_integral_eq_lintegral_ofReal (integrable_min_abs _ hM _)
        (ae_of_all _ fun _ => le_min (abs_nonneg _) hM), hgdef]
      beta_reduce
      rw [lintegral_indicator hSm]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hω'] with x hx
      rw [hx]
    rw [hZ] at hlim
    rw [← hlim.liminf_eq]
    refine liminf_le_liminf ?_
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ((k : ℝ) * ((k : ℝ) + 1)) ^ 2 ≤ N := exists_nat_ge _
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hn1 : 0 < n := lt_of_lt_of_le zero_lt_one (le_of_max_le_right hn)
    have hsq : (k : ℝ) ≤ √(n : ℝ) * δ k := by
      have h1 : (k : ℝ) * ((k : ℝ) + 1) ≤ √(n : ℝ) := by
        rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg n)]
        exact hN.trans (Nat.cast_le.mpr (le_of_max_le_left hn))
      have h2 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      simp only [hδdef]
      rw [mul_one_div, le_div_iff₀ h2]
      exact h1
    refine lintegral_mono fun ω => ?_
    rw [truncInt, ofReal_integral_eq_lintegral_ofReal (integrable_min_abs _ hM _)
      (ae_of_all _ fun _ => le_min (abs_nonneg _) hM)]
    calc ∫⁻ x in S k, ENNReal.ofReal
          (min |(empProcL1 hF hPQ' (fun i => X i ω) n : ℝ → ℝ) x| k)
        = ∫⁻ x in S k, ENNReal.ofReal
          (min (√(n : ℝ) * |empCdf (fun i => X i ω) n x - cdf μ x|) k) := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_of_ae (coeFn_empProcL1 hF hPQ' (fun i => X i ω) hn1)]
            with x hx
          rw [hx, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ ∫⁻ x in S k, ENNReal.ofReal √(n : ℝ) *
          ENNReal.ofReal (min |empCdf (fun i => X i ω) n x - cdf μ x| (δ k)) :=
          lintegral_mono fun x => by
            rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (min_mul_le_mul_min hsq)
      _ = ENNReal.ofReal √(n : ℝ) * ∫⁻ x in S k,
          ENNReal.ofReal (min |empCdf (fun i => X i ω) n x - cdf μ x| (δ k)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal √(n : ℝ) *
          ∫⁻ u in Ioo a b, ‖empQuantile (fun i => X i ω) n u - quantile μ u‖ₑ :=
          mul_le_mul_of_nonneg_left
            (lintegral_midSet_le hF (isCDF_empCdf _ hn1) ha hb (hδpos k).le) zero_le
  -- monotone convergence of `g_k`
  have hjm : ∀ k, Measurable fun p : Ω' × ℝ =>
      (S k).indicator (fun x => ENNReal.ofReal (min |B (cdf μ x) p.1| k)) p.2 := by
    intro k
    have e : (fun p : Ω' × ℝ =>
        (S k).indicator (fun x => ENNReal.ofReal (min |B (cdf μ x) p.1| k)) p.2) =
        (Prod.snd ⁻¹' S k).indicator
          (fun p : Ω' × ℝ => ENNReal.ofReal (min |B (cdf μ p.2) p.1| k)) := by
      funext p
      by_cases hp : p.2 ∈ S k
      · rw [indicator_of_mem hp, indicator_of_mem (show p ∈ Prod.snd ⁻¹' S k from hp)]
      · rw [indicator_of_notMem hp, indicator_of_notMem (show p ∉ Prod.snd ⁻¹' S k from hp)]
    rw [e]
    exact (((continuous_abs.min continuous_const).measurable.comp
      (hB.measurable_comp hF)).ennreal_ofReal).indicator
      ((measurableSet_midSet hF).preimage measurable_snd)
  have hmeas : ∀ k, Measurable (g k) := fun k => (hjm k).lintegral_prod_right'
  have hpt_mono : ∀ ω' x, Monotone fun k : ℕ =>
      (S k).indicator (fun x => ENNReal.ofReal (min |B (cdf μ x) ω'| k)) x := by
    intro ω' x k l hkl
    beta_reduce
    by_cases hx : x ∈ S k
    · rw [indicator_of_mem hx, indicator_of_mem (hSmono k l hkl hx)]
      exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hkl))
    · rw [indicator_of_notMem hx]; exact zero_le
  have hmono : ∀ ω', Monotone fun k => g k ω' := fun ω' k l hkl =>
    lintegral_mono fun x => hpt_mono ω' x hkl
  have htend : ∀ ω', Tendsto (fun k => g k ω') atTop
      (𝓝 (∫⁻ x, (Ioo a b).indicator (fun t => ‖B t ω'‖ₑ) (cdf μ x))) := by
    intro ω'
    refine lintegral_tendsto_of_tendsto_of_monotone (fun k => ((hjm k).comp
      (measurable_const.prodMk measurable_id)).aemeasurable)
      (ae_of_all _ fun x => hpt_mono ω' x) (ae_of_all _ fun x => ?_)
    by_cases hx : cdf μ x ∈ Ioo a b
    · rw [indicator_of_mem hx]
      have hδ0 : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have hev1 : ∀ᶠ k in atTop, δ k ≤ min (cdf μ x - a) (b - cdf μ x) :=
        hδ0.eventually (ge_mem_nhds (lt_min (by linarith [hx.1]) (by linarith [hx.2])))
      have hev2 : ∀ᶠ k : ℕ in atTop, |B (cdf μ x) ω'| ≤ k := by
        obtain ⟨N, hN⟩ := exists_nat_ge |B (cdf μ x) ω'|
        filter_upwards [eventually_ge_atTop N] with k hk
        exact hN.trans (Nat.cast_le.mpr hk)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev1, hev2] with k h1 h2
      have hxS : x ∈ S k := ⟨by linarith [min_le_left (cdf μ x - a) (b - cdf μ x)],
        by linarith [min_le_right (cdf μ x - a) (b - cdf μ x)]⟩
      rw [indicator_of_mem hxS, min_eq_left h2, Real.enorm_eq_ofReal_abs]
    · rw [indicator_of_notMem hx]
      refine tendsto_const_nhds.congr fun k => ?_
      have hxS : x ∉ S k := fun h =>
        hx ⟨by linarith [h.1, hδpos k], by linarith [h.2, hδpos k]⟩
      rw [indicator_of_notMem hxS]
  have hconv : Tendsto (fun k => ∫⁻ ω', g k ω' ∂P') atTop (𝓝 (∫⁻ ω', (∫⁻ x,
      (Ioo a b).indicator (fun t => ‖B t ω'‖ₑ) (cdf μ x)) ∂P')) :=
    lintegral_tendsto_of_tendsto_of_monotone (fun k => (hmeas k).aemeasurable)
      (ae_of_all _ hmono) (ae_of_all _ htend)
  exact le_of_tendsto' hconv hk

end Lemma34

end QuantileProcess.QuantileL1
