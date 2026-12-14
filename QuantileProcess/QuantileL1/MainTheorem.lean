/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.QuantileL1.Necessity
import QuantileProcess.QuantileL1.Hoeffding

/-!
# The main theorem: Property Q is necessary and sufficient

`propertyQ_iff_exists_tendstoInDistribution`: for an i.i.d. sample with `Q ∈ L¹(0, 1)`,
Property Q holds if and only if the quantile process `√n (Q_n - Q)` (`quantProcN`, the plain
class in `L¹(0, 1)`) converges in distribution in `L¹(0, 1)` to some random variable. This
combines Theorem 3.1 (sufficiency) and Theorem 3.2 (necessity).

* `quantProcN_eq_quantProcL1`: on good samples, `quantProcN` equals the process `quantProcL1`
  of the delta-method proof, so Theorem 3.1 transfers (`tendstoInDistribution_quantProcN_bridge`).
* `measurable_quantProcN`: `quantProcN` is a measurable function of the sample whenever
  `Q ∈ L¹(0, 1)`. By the Wasserstein identity, `‖√n (Q_n^x - Q_n^y)‖₁ ≤ √n max_i |x_i - y_i|`.
  So the measurability clause of convergence in distribution holds, and statements that the
  quantile process does not converge are not vacuous.
-/

namespace QuantileProcess.QuantileL1

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal NNReal

variable {Q : ℝ → ℝ}

theorem empCdf_extSample (x : ℕ → ℝ) (n : ℕ) :
    empCdf (Core.finSeq fun i : Fin n => x i) n = empCdf x n := by
  funext t
  simp only [empCdf]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [Core.finSeq, Finset.mem_range.mp hi]

theorem quantProcN_extSample (x : ℕ → ℝ) (n : ℕ) :
    quantProcN Q (Core.finSeq fun i : Fin n => x i) n = quantProcN Q x n := by
  unfold quantProcN empQuantile
  rw [empCdf_extSample]

theorem quantProcN_zero (x : ℕ → ℝ) : quantProcN Q x 0 = 0 := by
  unfold quantProcN
  split_ifs with h
  · refine Lp.ext ?_
    filter_upwards [Integrable.coeFn_toL1 h, Lp.coeFn_zero ℝ 1 unifP] with u h1 h2
    rw [h1, h2]
    simp
  · rfl

/-- `∫ |F_n^x - F_n^y| ≤ n⁻¹ ∑_{i<n} |x_i - y_i|`. -/
theorem lintegral_empCdf_sub_le (x y : ℕ → ℝ) (n : ℕ) :
    ∫⁻ t, ‖empCdf x n t - empCdf y n t‖ₑ ≤
      ENNReal.ofReal (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ENNReal.ofReal |x i - y i| := by
  have hpt : ∀ t, ‖empCdf x n t - empCdf y n t‖ₑ ≤ ENNReal.ofReal (n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range n, ‖(if x i ≤ t then (1 : ℝ) else 0) - (if y i ≤ t then 1 else 0)‖ₑ := by
    intro t
    simp only [empCdf, ← mul_sub, ← Finset.sum_sub_distrib]
    rw [enorm_mul, Real.enorm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    gcongr
    exact enorm_sum_le _ _
  calc ∫⁻ t, ‖empCdf x n t - empCdf y n t‖ₑ
      ≤ ∫⁻ t, ENNReal.ofReal (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          ‖(if x i ≤ t then (1 : ℝ) else 0) - (if y i ≤ t then 1 else 0)‖ₑ := lintegral_mono hpt
    _ = ENNReal.ofReal (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          ∫⁻ t, ‖(if x i ≤ t then (1 : ℝ) else 0) - (if y i ≤ t then 1 else 0)‖ₑ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum (Finset.range n)
          (f := fun i t => ‖(if x i ≤ t then (1 : ℝ) else 0) - (if y i ≤ t then 1 else 0)‖ₑ)
          fun i _ => ((measurable_ite_le (x i)).sub (measurable_ite_le (y i))).enorm]
    _ = _ := by simp_rw [lintegral_enorm_ite_sub_ite]

/-- `‖√n (Q_n^x - Q_n^y)‖₁ ≤ √n n⁻¹ ∑_{i<n} |x_i - y_i|`. -/
theorem edist_quantProcN_le (hQ : IntegrableOn Q (Ioo 0 1)) (x y : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    edist (quantProcN Q x n) (quantProcN Q y n) ≤ ENNReal.ofReal √(n : ℝ) *
      (ENNReal.ofReal (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ENNReal.ofReal |x i - y i|) := by
  rw [Lp.edist_def, eLpNorm_one_eq_lintegral_enorm
    ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))]
  calc ∫⁻ u, ‖(quantProcN Q x n : ℝ → ℝ) u - (quantProcN Q y n : ℝ → ℝ) u‖ₑ ∂unifP
      = ∫⁻ u in Ioo 0 1, ENNReal.ofReal √(n : ℝ) *
          ‖quantileFn (empCdf x n) u - quantileFn (empCdf y n) u‖ₑ := by
        refine lintegral_congr_ae ?_
        filter_upwards [coeFn_quantProcN hQ x hn, coeFn_quantProcN hQ y hn] with u h1 h2
        rw [h1, h2, ← mul_sub, sub_sub_sub_cancel_right, enorm_mul,
          Real.enorm_of_nonneg (Real.sqrt_nonneg _)]
        rfl
    _ = ENNReal.ofReal √(n : ℝ) * ∫⁻ t, ‖empCdf x n t - empCdf y n t‖ₑ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_quantileFn_sub_eq (isCDF_empCdf x hn) (isCDF_empCdf y hn)]
    _ ≤ _ := by gcongr; exact lintegral_empCdf_sub_le x y n

/-- The quantile process is a measurable function of the sample when `Q ∈ L¹(0, 1)`. -/
theorem measurable_quantProcN (hQ : IntegrableOn Q (Ioo 0 1)) {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (n : ℕ) :
    Measurable fun ω => quantProcN Q (fun i => X i ω) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have e : (fun ω => quantProcN Q (fun i => X i ω) 0) = fun _ => 0 :=
      funext fun ω => quantProcN_zero _
    rw [e]
    exact measurable_const
  set G : (Fin n → ℝ) → L1Unit := fun y => quantProcN Q (Core.finSeq y) n with hG
  have hGL : LipschitzWith (Real.toNNReal √(n : ℝ)) G := by
    intro y y'
    refine (edist_quantProcN_le hQ _ _ hn).trans ?_
    show _ ≤ ENNReal.ofReal √(n : ℝ) * edist y y'
    gcongr
    have hle : ∀ i ∈ Finset.range n, ENNReal.ofReal |Core.finSeq y i - Core.finSeq y' i| ≤
        edist y y' := fun i hi => by
      have hi' := Finset.mem_range.mp hi
      simp only [Core.finSeq, dite_eq_left hi']
      rw [← Real.dist_eq, ← edist_dist]
      exact edist_le_pi_edist y y' ⟨i, hi'⟩
    calc ENNReal.ofReal (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          ENNReal.ofReal |Core.finSeq y i - Core.finSeq y' i|
        ≤ ENNReal.ofReal (n : ℝ)⁻¹ * ∑ _i ∈ Finset.range n, edist y y' := by
          gcongr with i hi; exact hle i hi
      _ = edist y y' := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hn), ENNReal.ofReal_natCast,
            ENNReal.inv_mul_cancel (by simp [hn.ne']) (by simp), one_mul]
  have hv : Measurable fun ω => (fun i : Fin n => X i ω) := measurable_pi_iff.mpr fun i => hX i
  have e : (fun ω => quantProcN Q (fun i => X i ω) n) = G ∘ fun ω (i : Fin n) => X i ω :=
    funext fun ω => (quantProcN_extSample (fun i => X i ω) n).symm
  rw [e]
  exact hGL.continuous.measurable.comp hv

/-- On good samples `quantProcN` is the delta-method process `quantProcL1`. -/
theorem quantProcN_eq_quantProcL1 {F : ℝ → ℝ} (hF : IsCDF F)
    (hPQ : ∫⁻ x, ENNReal.ofReal √(F x * (1 - F x)) < ∞)
    (hQ : IntegrableOn (quantileFn F) (Ioo 0 1)) (x : ℕ → ℝ) {n : ℕ} (h : GoodSample F x n) :
    quantProcN (quantileFn F) x n = quantProcL1 hF hPQ x n := by
  refine Lp.ext ?_
  filter_upwards [coeFn_quantProcN hQ x h.1, coeFn_quantProcL1 hF hPQ x h] with u h1 h2
  rw [h1, h2]
  rfl

/-- Convergence in distribution is unchanged by almost-everywhere modifications. -/
theorem TendstoInDistribution.congr_ae {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X Y : ℕ → Ω → E} {Z : Ω' → E} (h : TendstoInDistribution X atTop Z (fun _ => P) P')
    (hXY : ∀ n, X n =ᵐ[P] Y n) : TendstoInDistribution Y atTop Z (fun _ => P) P' := by
  refine ⟨fun n => (h.forall_aemeasurable n).congr (hXY n), h.aemeasurable_limit, ?_⟩
  have e : (fun n => (⟨P.map (Y n), inferInstance⟩ : ProbabilityMeasure E)) =
      fun n => ⟨P.map (X n), inferInstance⟩ :=
    funext fun n => Subtype.ext (Measure.map_congr (hXY n)).symm
  rw [e]
  exact h.tendsto

section Main

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}

/-- **Theorem 3.1**, first assertion, for the plain quantile process `quantProcN`. -/
theorem tendstoInDistribution_quantProcN_bridge (hPQ : PropertyQ μ) (hX : IIDSample μ P X)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : ℝ → Ω' → ℝ} (hB : IsBrownianBridge B P') {q : ℝ → ℝ}
    (hq : IsQuantileDensity (quantile μ) q) :
    TendstoInDistribution (fun n ω => quantProcN (quantile μ) (fun i => X i ω) n) atTop
      (derivMap (isCDF_cdf μ) hPQ.1 hq ∘ bridgeL1 B (cdf μ)) (fun _ => P) P' := by
  have hQ : IntegrableOn (quantile μ) (Ioo 0 1) :=
    (memLp_two_quantileFn (isCDF_cdf μ) hPQ.2).integrable one_le_two
  refine TendstoInDistribution.congr_ae (tendstoInDistribution_quantProcL1_bridge hPQ hX hB hq)
    fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ae_of_all _ fun ω => ?_
    show quantProcL1 _ _ _ 0 = quantProcN (quantile μ) (fun i => X i ω) 0
    rw [quantProcN_zero]
    simp [quantProcL1]
  · filter_upwards [ae_goodSample hX] with ω hω
    exact (quantProcN_eq_quantProcL1 (isCDF_cdf μ) hPQ.lintegral_lt_top hQ _ (hω n hn)).symm

/-- **Main theorem** (Theorems 3.1 and 3.2): for an i.i.d. sample with `Q ∈ L¹(0, 1)`, Property Q
holds if and only if the quantile process `√n (Q_n - Q)` converges in distribution in
`L¹(0, 1)`. The limit is then the class of `-qB`. The Brownian bridge is built from Brownian
motion (`External.brownianExists`); necessity uses Lemma 3.3 (`l1DistTightNecessity`,
`l1DistSecondMoment`). -/
theorem propertyQ_iff_exists_tendstoInDistribution
    (hQ : IntegrableOn (quantile μ) (Ioo 0 1)) (hX : IIDSample μ P X) :
    PropertyQ μ ↔ ∃ (Ω'' : Type) (_ : MeasurableSpace Ω'') (P'' : Measure Ω'')
      (_ : IsProbabilityMeasure P'') (Z : Ω'' → L1Unit),
      TendstoInDistribution (fun n ω => quantProcN (quantile μ) (fun i => X i ω) n) atTop Z
        (fun _ => P) P'' := by
  constructor
  · intro hPQ
    obtain ⟨Ω', _, P', _, B, hB⟩ := exists_isBrownianBridge
    exact ⟨Ω', _, P', _, _, tendstoInDistribution_quantProcN_bridge hPQ hX hB
      hPQ.1.isQuantileDensity⟩
  · rintro ⟨Ω'', _, P'', _, Z, h⟩
    exact propertyQ_of_tendstoInDistribution_of_brownianExists hQ hX h

end Main

end QuantileProcess.QuantileL1
