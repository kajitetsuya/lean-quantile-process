/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.Core.CLT.Defs
import QuantileProcess.Core.Weak.Tight
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Proof of the central limit theorem in `L¹(μ)` for pregaussian kernels

This file proves `L1PregaussianCLT` (`l1PregaussianCLT`).

Proof. Write `σ(s) = (E g₀(·, s)²)^{1/2}`, so that `∫ σ dμ < ∞`.
* The rescaled kernels `ψ_i(ω, s) = g_i(ω, s) / σ(s)^{1/2}` (`0` where `σ(s) = 0`) satisfy
  `E ∫ ψ_i(·, s)² dμ(s) ≤ ∫ σ dμ` (Tonelli), so they define random elements `Ψ_i` of the separable
  Hilbert space `L²(μ)` with `E‖Ψ_i‖² < ∞`.
* For `h ∈ L²(μ)`, the scalar variables `⟪h, Ψ_i⟫ = ∫ g_i(·, s) h(s) σ(s)^{-1/2} dμ(s)` are
  i.i.d. with mean zero. Independence is transferred from the kernels: by the strong law of large
  numbers along i.i.d. sampling points (Monte Carlo integration), every integral functional
  `∫ g_i(ω, s) φ(s) dμ(s)` equals `F(g_i(ω, ·))` almost surely for one measurable
  `F : (ℝ → ℝ) → ℝ` that does not depend on `i` (`L1CLT.exists_measurable_integral_eq`).
* Central limit theorem in a separable Hilbert space (`L1CLT.hilbert_clt`): with a countable
  Hilbert basis `(e_m)`, `E⟪e_m, S_n⟫² ≤ E⟪e_m, Ψ₀⟫²` uniformly in `n`, and Parseval's identity
  gives `E‖S_n - P_F S_n‖² ≤ ∑_{m ∉ F} E⟪e_m, Ψ₀⟫²` for the coordinate projection `P_F` on a
  finite set `F`. With Markov's inequality this gives uniform tightness. Each one-dimensional
  projection converges to a centered normal law by the scalar central limit theorem; a tight
  sequence whose one-dimensional projections converge converges (Prokhorov, and uniqueness of
  laws with given characteristic functionals), and the limit is a centered Gaussian measure.
* Multiplication by `σ^{1/2}` is a continuous linear map `M : L²(μ) → L¹(μ)` (Hölder), and
  `ξ_i = M Ψ_i` almost surely, since `g_i(·, s) = 0` almost surely where `σ(s) = 0`. The
  continuous mapping theorem transfers the limit, and the image of a centered Gaussian measure
  under `M` is a centered Gaussian measure.
-/

namespace QuantileProcess.Core

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

/-! ### Countable Hilbert bases and measurability -/

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- In a separable inner product space, a Hilbert basis is countable. -/
theorem L1CLT.countable_hilbertBasis [TopologicalSpace.SeparableSpace H] {ι : Type*}
    (b : HilbertBasis ι ℝ H) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (b i) (1 / 2)) ?_
    (fun i => Metric.isOpen_ball) (fun i => ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
  intro i j hij
  refine Metric.ball_disjoint_ball ?_
  have h1 : ‖b i‖ = 1 := b.orthonormal.1 i
  have h2 : ‖b j‖ = 1 := b.orthonormal.1 j
  have h3 : ⟪b i, b j⟫_ℝ = 0 := b.orthonormal.2 hij
  have h4 : ‖b i - b j‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, h1, h2, h3]; norm_num
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (b i - b j)]

/-- In a separable Hilbert space, a map is measurable once its inner products are. -/
theorem L1CLT.measurable_of_inner [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] {Ω : Type*} [MeasurableSpace Ω] {X : Ω → H}
    (hX : ∀ h : H, Measurable fun ω => ⟪h, X ω⟫_ℝ) : Measurable X := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ H
  have := L1CLT.countable_hilbertBasis b
  have hT : MeasurableEmbedding (fun x : H => fun i : w => ⟪b i, x⟫_ℝ) := by
    refine Continuous.measurableEmbedding ?_ ?_
    · exact continuous_pi fun i => continuous_const.inner continuous_id
    · intro x y hxy
      apply b.repr.injective
      ext i
      rw [b.repr_apply_apply, b.repr_apply_apply]
      exact congrFun hxy i
  rw [← hT.measurable_comp_iff]
  exact measurable_pi_iff.2 fun i => hX (b i)

/-- Parseval's identity in `ℝ≥0∞`. -/
theorem L1CLT.parseval {ι : Type*} (b : HilbertBasis ι ℝ H) (y : H) :
    ENNReal.ofReal (‖y‖ ^ 2) = ∑' m, ENNReal.ofReal (⟪b m, y⟫_ℝ ^ 2) := by
  have hs := b.hasSum_inner_mul_inner y y
  have e : (fun m => ⟪y, b m⟫_ℝ * ⟪b m, y⟫_ℝ) = fun m => ⟪b m, y⟫_ℝ ^ 2 := by
    funext m; rw [real_inner_comm, sq]
  rw [e, real_inner_self_eq_norm_sq] at hs
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun m => sq_nonneg _) hs.summable]

/-- Inner products with a finite coordinate projection. -/
theorem L1CLT.inner_proj {ι : Type*} [DecidableEq ι] (b : HilbertBasis ι ℝ H) (F : Finset ι)
    (x : H) (m : ι) :
    ⟪b m, x - ∑ j ∈ F, ⟪b j, x⟫_ℝ • b j⟫_ℝ = if m ∈ F then 0 else ⟪b m, x⟫_ℝ := by
  have hon := orthonormal_iff_ite.1 b.orthonormal
  rw [inner_sub_right, inner_sum]
  simp_rw [inner_smul_right, hon m]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs <;> ring

/-- Parseval's identity for the remainder of a finite coordinate projection. -/
theorem L1CLT.parseval_proj {ι : Type*} [DecidableEq ι] (b : HilbertBasis ι ℝ H) (F : Finset ι)
    (x : H) :
    ENNReal.ofReal (‖x - ∑ j ∈ F, ⟪b j, x⟫_ℝ • b j‖ ^ 2) =
      ∑' m, if m ∈ F then 0 else ENNReal.ofReal (⟪b m, x⟫_ℝ ^ 2) := by
  rw [L1CLT.parseval b]
  congr 1
  funext m
  rw [L1CLT.inner_proj]
  split_ifs <;> simp

end Hilbert

/-! ### The central limit theorem in a separable Hilbert space -/

section HilbertCLT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → H}

omit [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace Ω] in
/-- The coordinates of the normalized sums. -/
theorem L1CLT.inner_sum (h : H) (n : ℕ) (ω : Ω) :
    ⟪h, (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, X i ω⟫_ℝ =
      (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, ⟪h, X i ω⟫_ℝ := by
  rw [inner_smul_right, _root_.inner_sum]

omit [CompleteSpace H] [SecondCountableTopology H] in
theorem L1CLT.measurable_inner (y : H) {Y : Ω → H} (hY : Measurable Y) :
    Measurable fun ω => ⟪y, Y ω⟫_ℝ :=
  (continuous_const.inner continuous_id).measurable.comp hY

omit [CompleteSpace H] in
theorem L1CLT.measurable_sum (hXm : ∀ i, Measurable (X i)) (n : ℕ) :
    Measurable fun ω => (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, X i ω :=
  (Finset.measurable_fun_sum _ fun i _ => hXm i).const_smul _

omit [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  [IsProbabilityMeasure P] in
theorem L1CLT.coord_memLp (hX2 : MemLp (X 0) 2 P) (h : H) :
    MemLp (fun ω => ⟪h, X 0 ω⟫_ℝ) 2 P := by
  simpa [Function.comp_def] using (innerSL ℝ h).comp_memLp' hX2

omit [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] in
/-- The second moment of a coordinate of `S_n` is at most that of `X₀`. -/
theorem L1CLT.coord_sq_le (hX2 : MemLp (X 0) 2 P)
    (hind : ∀ h : H, iIndepFun (fun i ω => ⟪h, X i ω⟫_ℝ) P)
    (hid : ∀ h : H, ∀ i, IdentDistrib (fun ω => ⟪h, X i ω⟫_ℝ) (fun ω => ⟪h, X 0 ω⟫_ℝ) P P)
    (hmean : ∀ h : H, ∫ ω, ⟪h, X 0 ω⟫_ℝ ∂P = 0) (h : H) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (⟪h, (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, X i ω⟫_ℝ ^ 2) ∂P ≤
      ∫⁻ ω, ENNReal.ofReal (⟪h, X 0 ω⟫_ℝ ^ 2) ∂P := by
  set Y : ℕ → Ω → ℝ := fun i ω => ⟪h, X i ω⟫_ℝ with hYdef
  have hY2 : ∀ i, MemLp (Y i) 2 P := fun i => (hid h i).symm.memLp_snd (L1CLT.coord_memLp hX2 h)
  have hE : ∀ i, ∫ ω, Y i ω ∂P = 0 := fun i => ((hid h i).integral_eq).trans (hmean h)
  have hV : ∀ i, Var[Y i; P] = ∫ ω, Y 0 ω ^ 2 ∂P := fun i => by
    rw [(hid h i).variance_eq, variance_of_integral_eq_zero (hY2 0).aemeasurable (hE 0)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set T : Ω → ℝ := fun ω => ∑ i ∈ Finset.range n, Y i ω with hTdef
  have hTsum : (∑ i ∈ Finset.range n, Y i) = T := by
    funext ω; simp [hTdef, Finset.sum_apply]
  have hT2 : MemLp T 2 P := by rw [← hTsum]; exact memLp_finsetSum' _ fun i _ => hY2 i
  have hTE : ∫ ω, T ω ∂P = 0 := by
    rw [hTdef, integral_finsetSum _ fun i _ => (hY2 i).integrable one_le_two]
    simp [hE]
  have hTV : Var[T; P] = n * ∫ ω, Y 0 ω ^ 2 ∂P := by
    have := IndepFun.variance_sum (X := Y) (s := Finset.range n) (fun i _ => hY2 i)
      (fun i _ j _ hij => (hind h).indepFun hij)
    rw [hTsum] at this
    rw [this, Finset.sum_congr rfl fun i _ => hV i]
    simp
  have hT2int : ∫ ω, T ω ^ 2 ∂P = n * ∫ ω, Y 0 ω ^ 2 ∂P := by
    rw [← variance_of_integral_eq_zero hT2.aemeasurable hTE, hTV]
  have e : ∀ ω, ⟪h, (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, X i ω⟫_ℝ ^ 2 =
      (n : ℝ)⁻¹ * T ω ^ 2 := by
    intro ω
    rw [L1CLT.inner_sum, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal, ← ofReal_integral_eq_lintegral_ofReal]
  · apply ENNReal.ofReal_le_ofReal
    rw [integral_const_mul, hT2int, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  · exact (hY2 0).integrable_sq
  · exact ae_of_all _ fun ω => sq_nonneg _
  · exact hT2.integrable_sq.const_mul _
  · exact ae_of_all _ fun ω => mul_nonneg (by positivity) (sq_nonneg _)

omit [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] in
/-- The scalar central limit theorem for a coordinate. -/
theorem L1CLT.coord_clt (hX2 : MemLp (X 0) 2 P)
    (hind : ∀ h : H, iIndepFun (fun i ω => ⟪h, X i ω⟫_ℝ) P)
    (hid : ∀ h : H, ∀ i, IdentDistrib (fun ω => ⟪h, X i ω⟫_ℝ) (fun ω => ⟪h, X 0 ω⟫_ℝ) P P)
    (hmean : ∀ h : H, ∫ ω, ⟪h, X 0 ω⟫_ℝ ∂P = 0) (h : H) :
    TendstoInDistribution
      (fun (n : ℕ) ω => ⟪h, (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, X i ω⟫_ℝ) atTop id
      (fun _ => P) (gaussianReal 0 (∫ ω, ⟪h, X 0 ω⟫_ℝ ^ 2 ∂P).toNNReal) := by
  have hm := L1CLT.coord_memLp hX2 h
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub (P := P)
    (X := fun i ω => ⟪h, X i ω⟫_ℝ) (Y := id)
    (P' := gaussianReal 0 (Var[fun ω => ⟪h, X 0 ω⟫_ℝ; P]).toNNReal) HasLaw.id hm (hind h)
    (hid h)
  rw [variance_of_integral_eq_zero hm.aemeasurable (hmean h)] at hclt
  convert hclt using 2 with n
  funext ω
  rw [L1CLT.inner_sum, hmean h]
  simp

/-- Uniform approximation of the normalized sums by compact sets. -/
theorem L1CLT.hilbert_tight (hXm : ∀ i, Measurable (X i)) (hX2 : MemLp (X 0) 2 P)
    (hind : ∀ h : H, iIndepFun (fun i ω => ⟪h, X i ω⟫_ℝ) P)
    (hid : ∀ h : H, ∀ i, IdentDistrib (fun ω => ⟪h, X i ω⟫_ℝ) (fun ω => ⟪h, X 0 ω⟫_ℝ) P P)
    (hmean : ∀ h : H, ∫ ω, ⟪h, X 0 ω⟫_ℝ ∂P = 0) :
    ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set H, IsCompact K ∧ ∀ n : ℕ,
      P.map (fun ω => (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, X i ω)
        (Metric.cthickening δ K)ᶜ ≤ ε := by
  classical
  intro δ hδ ε hε
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ H
  have := L1CLT.countable_hilbertBasis b
  set S : ℕ → Ω → H := fun n ω => (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, X i ω with hS
  have hSm : ∀ n, Measurable (S n) := L1CLT.measurable_sum hXm
  set lam : w → ℝ≥0∞ := fun m => ∫⁻ ω, ENNReal.ofReal (⟪b m, X 0 ω⟫_ℝ ^ 2) ∂P with hlam
  have hcoord : ∀ n m, ∫⁻ ω, ENNReal.ofReal (⟪b m, S n ω⟫_ℝ ^ 2) ∂P ≤ lam m :=
    fun n m => L1CLT.coord_sq_le hX2 hind hid hmean (b m) n
  have hmeas : ∀ (y : H) {Y : Ω → H}, Measurable Y →
      Measurable fun ω => ENNReal.ofReal (⟪y, Y ω⟫_ℝ ^ 2) :=
    fun y Y hY => ((L1CLT.measurable_inner y hY).pow_const 2).ennreal_ofReal
  have hC : ∑' m, lam m = ∫⁻ ω, ENNReal.ofReal (‖X 0 ω‖ ^ 2) ∂P := by
    rw [← lintegral_tsum fun m => (hmeas (b m) (hXm 0)).aemeasurable]
    congr 1
    funext ω
    rw [L1CLT.parseval b]
  have hCfin : ∑' m, lam m ≠ ∞ := by
    rw [hC, ← ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq_norm hX2.aestronglyMeasurable).1 hX2)
      (ae_of_all _ fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_ne_top
  have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε.ne').ne'
  have hδ2 : ENNReal.ofReal (δ ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (pow_pos hδ 2)).ne'
  have htail := ENNReal.tendsto_tsum_compl_atTop_zero hCfin
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (δ ^ 2) * (ε / 2) :=
    pos_iff_ne_zero.2 (mul_ne_zero hδ2 hε2)
  obtain ⟨F, hF⟩ := (htail.eventually (gt_mem_nhds hpos)).exists
  have hFeq : (∑' m, if m ∈ F then 0 else lam m) = ∑' m : {x // x ∉ F}, lam m := by
    rw [show (∑' m : {x // x ∉ F}, lam m) = ∑' m : ({x | x ∉ F} : Set w), lam m from rfl,
      tsum_subtype]
    congr 1
    funext m
    by_cases hm : m ∈ F <;> simp [hm]
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top hCfin hε2)
  have hNpos : (N : ℝ≥0∞) ≠ 0 := by
    intro h0
    rw [h0] at hN
    exact not_lt_zero hN
  have hCN : (∑' m, lam m) / N ≤ ε / 2 := by
    rw [ENNReal.div_lt_iff (Or.inl hε2) (Or.inr hCfin)] at hN
    exact ENNReal.div_le_of_le_mul (by rw [mul_comm]; exact hN.le)
  have htl : (∑' m, if m ∈ F then 0 else lam m) / ENNReal.ofReal (δ ^ 2) ≤ ε / 2 := by
    rw [hFeq]
    exact ENNReal.div_le_of_le_mul (by rw [mul_comm]; exact hF.le)
  set PF : H → H := fun x => ∑ j ∈ F, ⟪b j, x⟫_ℝ • b j with hPF
  set R : ℝ := √(N : ℝ) with hR
  set K : Set H := (fun c : F → ℝ => ∑ m : F, c m • b m) '' (univ.pi fun _ => Icc (-R) R)
    with hK
  have hKc : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image
      (continuous_finsetSum _ fun m _ => (continuous_apply m).smul continuous_const)
  have key : ∀ x, x ∉ Metric.cthickening δ K →
      (∃ m ∈ F, (N : ℝ≥0∞) ≤ ENNReal.ofReal (⟪b m, x⟫_ℝ ^ 2)) ∨
        ENNReal.ofReal (δ ^ 2) ≤ ENNReal.ofReal (‖x - PF x‖ ^ 2) := by
    intro x hx
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    apply hx
    refine Metric.mem_cthickening_of_dist_le x (PF x) δ K ⟨fun m => ⟪b m, x⟫_ℝ, ?_, ?_⟩ ?_
    · intro m _
      have hm := h1 m m.2
      rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_lt_ofReal_iff'] at hm
      exact abs_le.1 (Real.abs_le_sqrt hm.1.le)
    · exact Finset.sum_coe_sort F (fun m => ⟪b m, x⟫_ℝ • b m)
    · rw [ENNReal.ofReal_lt_ofReal_iff'] at h2
      rw [dist_eq_norm]
      exact (lt_of_pow_lt_pow_left₀ 2 hδ.le h2.1).le
  have htailn : ∀ n, ∫⁻ ω, ENNReal.ofReal (‖S n ω - PF (S n ω)‖ ^ 2) ∂P ≤
      ∑' m, if m ∈ F then 0 else lam m := by
    intro n
    rw [lintegral_congr fun ω => L1CLT.parseval_proj b F (S n ω)]
    rw [lintegral_tsum fun m => by
      by_cases hm : m ∈ F
      · simp [hm]
      · simpa [hm] using (hmeas (b m) (hSm n)).aemeasurable]
    refine ENNReal.tsum_le_tsum fun m => ?_
    by_cases hm : m ∈ F
    · simp [hm]
    · simpa [hm] using hcoord n m
  refine ⟨K, hKc, fun n => ?_⟩
  rw [Measure.map_apply (hSm n) Metric.isClosed_cthickening.isOpen_compl.measurableSet]
  calc P (S n ⁻¹' (Metric.cthickening δ K)ᶜ)
      ≤ P ((⋃ m ∈ F, {ω | (N : ℝ≥0∞) ≤ ENNReal.ofReal (⟪b m, S n ω⟫_ℝ ^ 2)}) ∪
          {ω | ENNReal.ofReal (δ ^ 2) ≤ ENNReal.ofReal (‖S n ω - PF (S n ω)‖ ^ 2)}) := by
        refine measure_mono fun ω hω => ?_
        rcases key (S n ω) hω with ⟨m, hm, h⟩ | h
        · exact Or.inl (mem_iUnion₂.2 ⟨m, hm, h⟩)
        · exact Or.inr h
    _ ≤ (∑ m ∈ F, P {ω | (N : ℝ≥0∞) ≤ ENNReal.ofReal (⟪b m, S n ω⟫_ℝ ^ 2)}) +
          P {ω | ENNReal.ofReal (δ ^ 2) ≤ ENNReal.ofReal (‖S n ω - PF (S n ω)‖ ^ 2)} :=
        (measure_union_le _ _).trans (add_le_add_left (measure_biUnion_finset_le _ _) _)
    _ ≤ (∑ m ∈ F, lam m * (N : ℝ≥0∞)⁻¹) +
          (∑' m, if m ∈ F then 0 else lam m) / ENNReal.ofReal (δ ^ 2) := by
        refine add_le_add (Finset.sum_le_sum fun m _ => ?_) ?_
        · rw [← div_eq_mul_inv]
          exact (meas_ge_le_lintegral_div (hmeas (b m) (hSm n)).aemeasurable hNpos
            (ENNReal.natCast_ne_top N)).trans (ENNReal.div_le_div_right (hcoord n m) _)
        · refine (meas_ge_le_lintegral_div ?_ hδ2 ENNReal.ofReal_ne_top).trans
            (ENNReal.div_le_div_right (htailn n) _)
          exact (((hSm n).sub ((Finset.measurable_fun_sum _ fun j _ =>
            (L1CLT.measurable_inner (b j) (hSm n)).smul_const (b j)))).norm.pow_const
              2).ennreal_ofReal.aemeasurable
    _ ≤ ε / 2 + ε / 2 := by
        refine add_le_add ?_ htl
        rw [← Finset.sum_mul, ← div_eq_mul_inv]
        exact (ENNReal.div_le_div_right (ENNReal.sum_le_tsum F) _).trans hCN
    _ = ε := ENNReal.add_halves ε

/-- **The central limit theorem in a separable Hilbert space.** If the `X i` are measurable,
`E‖X₀‖² < ∞`, and every coordinate sequence `⟪h, X i⟫` is i.i.d. with mean zero, then the
normalized sums converge in distribution to a centered Gaussian measure. -/
theorem L1CLT.hilbert_clt (hXm : ∀ i, Measurable (X i)) (hX2 : MemLp (X 0) 2 P)
    (hind : ∀ h : H, iIndepFun (fun i ω => ⟪h, X i ω⟫_ℝ) P)
    (hid : ∀ h : H, ∀ i, IdentDistrib (fun ω => ⟪h, X i ω⟫_ℝ) (fun ω => ⟪h, X 0 ω⟫_ℝ) P P)
    (hmean : ∀ h : H, ∫ ω, ⟪h, X 0 ω⟫_ℝ ∂P = 0) :
    ∃ ν : Measure H, ∃ _ : IsGaussian ν, (∀ L : StrongDual ℝ H, ∫ x, L x ∂ν = 0) ∧
      TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, X i ω)
        atTop id (fun _ => P) ν := by
  set S : ℕ → Ω → H := fun n ω => (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, X i ω with hS
  have hSm : ∀ n, Measurable (S n) := L1CLT.measurable_sum hXm
  set ρ : ℕ → ProbabilityMeasure H :=
    fun n => ⟨P.map (S n), inferInstance⟩ with hρ
  have hT : IsTightMeasureSet {((ν : ProbabilityMeasure H) : Measure H) | ν ∈ range ρ} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨K, hK, hKρ⟩ := isTightMeasureSet_of_approx (fun n => P.map (S n))
      (L1CLT.hilbert_tight hXm hX2 hind hid hmean) ε hε
    refine ⟨K, hK, ?_⟩
    rintro _ ⟨ν, ⟨n, rfl⟩, rfl⟩
    exact hKρ n
  set hv : StrongDual ℝ H → H := fun L => (InnerProductSpace.toDual ℝ H).symm L with hhv
  have hLv : ∀ (L : StrongDual ℝ H) (x : H), L x = ⟪hv L, x⟫_ℝ :=
    fun L x => (InnerProductSpace.toDual_symm_apply).symm
  set v : StrongDual ℝ H → ℝ≥0 := fun L => (∫ ω, ⟪hv L, X 0 ω⟫_ℝ ^ 2 ∂P).toNNReal with hvdef
  set γ : StrongDual ℝ H → ProbabilityMeasure ℝ :=
    fun L => ⟨gaussianReal 0 (v L), inferInstance⟩ with hγdef
  have hγ : ∀ L : StrongDual ℝ H, Tendsto (fun n => (ρ n).map L) atTop (𝓝 (γ L)) := by
    intro L
    have hc := (L1CLT.coord_clt hX2 hind hid hmean (hv L)).tendsto
    have e2 : γ L = ⟨(gaussianReal 0 (v L)).map id, inferInstance⟩ :=
      Subtype.ext (by simp [hγdef])
    rw [e2]
    refine Tendsto.congr (fun n => ?_) hc
    apply Subtype.ext
    change P.map _ = Measure.map L (P.map (S n))
    rw [Measure.map_map L.continuous.measurable (hSm n)]
    congr 1
    funext ω
    exact (hLv L _).symm
  obtain ⟨μ₀, hlim, hmap⟩ := exists_tendsto_of_tight_of_dual ρ hT γ hγ
  have hmap' : ∀ L : StrongDual ℝ H, (μ₀ : Measure H).map L = gaussianReal 0 (v L) := by
    intro L
    have h1 : ((μ₀.map L : ProbabilityMeasure ℝ) : Measure ℝ) = (γ L : Measure ℝ) := by
      rw [hmap L]
    rw [ProbabilityMeasure.toMeasure_map] at h1
    exact h1
  have hG : IsGaussian (μ₀ : Measure H) :=
    isGaussian_of_map_eq_gaussianReal fun L => ⟨0, v L, hmap' L⟩
  refine ⟨μ₀, hG, fun L => ?_, ?_⟩
  · have h := integral_map (μ := (μ₀ : Measure H)) (f := fun y : ℝ => y)
      L.continuous.measurable.aemeasurable aestronglyMeasurable_id
    rw [hmap' L, integral_id_gaussianReal] at h
    exact h.symm
  · refine ⟨fun n => (hSm n).aemeasurable, aemeasurable_id, ?_⟩
    have e : (⟨(μ₀ : Measure H).map id, inferInstance⟩ : ProbabilityMeasure H) = μ₀ :=
      Subtype.ext (by simp)
    convert hlim using 2
    rw [e]

end HilbertCLT

/-! ### Integral functionals of i.i.d. kernels -/

section MonteCarlo

/-- The coordinates of an infinite product of a probability measure are i.i.d. -/
theorem L1CLT.coord_iid (R : Measure ℝ) [IsProbabilityMeasure R] :
    iIndepFun (fun i (u : ℕ → ℝ) => u i) (Measure.infinitePi fun _ => R) ∧
      ∀ i, IdentDistrib (fun u : ℕ → ℝ => u i) (fun u => u 0)
        (Measure.infinitePi fun _ => R) (Measure.infinitePi fun _ => R) := by
  refine ⟨iIndepFun_infinitePi (P := fun _ => R) (X := fun _ => id) fun _ => measurable_id,
    fun i => ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable, ?_⟩⟩
  simp only [Measure.infinitePi_map_eval]

/-- **Monte Carlo representation of integral functionals.** For jointly measurable kernels
`g_i`, an integral functional `∫ g_i(ω, s) φ(s) dμ(s)` equals `F(g_i(ω, ·))` almost surely, for a
single measurable `F : (ℝ → ℝ) → ℝ` (product σ-algebra) that does not depend on `i`. The map `F`
averages point evaluations along a sequence of sampling points drawn from a probability measure
equivalent to `μ`; the strong law of large numbers and Fubini's theorem provide such a sequence
that works for every `i`. -/
theorem L1CLT.exists_measurable_integral_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (μ : Measure ℝ) [SigmaFinite μ] (g : ℕ → Ω → ℝ → ℝ)
    (hg : ∀ i, Measurable (Function.uncurry (g i))) (φ : ℝ → ℝ) (hφ : Measurable φ)
    (hint : ∀ i, ∀ᵐ ω ∂P, Integrable (fun s => g i ω s * φ s) μ) :
    ∃ F : (ℝ → ℝ) → ℝ, Measurable F ∧ ∀ i, ∀ᵐ ω ∂P, ∫ s, g i ω s * φ s ∂μ = F (g i ω) := by
  by_cases hμ : μ = 0
  · exact ⟨fun _ => 0, measurable_const, fun i => ae_of_all _ fun ω => by simp [hμ]⟩
  obtain ⟨ρ, hρpos, hρm, hρint⟩ := exists_pos_lintegral_lt_of_sigmaFinite μ (ε := 1) one_ne_zero
  set c : ℝ≥0∞ := ∫⁻ s, ρ s ∂μ with hc
  have hc0 : c ≠ 0 := by
    intro h0
    rw [hc, lintegral_eq_zero_iff hρm.coe_nnreal_ennreal] at h0
    apply hμ
    rw [← Measure.measure_univ_eq_zero]
    have e : {s | ¬ ((ρ s : ℝ≥0∞) = (0 : ℝ → ℝ≥0∞) s)} = univ :=
      eq_univ_of_forall fun s => by simp [(hρpos s).ne']
    rw [← e]
    exact ae_iff.1 h0
  have hctop : c ≠ ∞ := (hρint.trans ENNReal.one_lt_top).ne
  have hcpos : 0 < c.toNNReal := ENNReal.toNNReal_pos hc0 hctop
  set d : ℝ → ℝ≥0 := fun s => ρ s * c.toNNReal⁻¹ with hd
  have hdm : Measurable d := hρm.mul_const _
  have hdpos : ∀ s, (d s : ℝ) ≠ 0 := fun s =>
    NNReal.coe_ne_zero.2 (mul_pos (hρpos s) (inv_pos.2 hcpos)).ne'
  set lam : Measure ℝ := μ.withDensity fun s => (d s : ℝ≥0∞) with hlam
  have hlamP : IsProbabilityMeasure lam := by
    constructor
    rw [hlam, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simp_rw [hd, ENNReal.coe_mul]
    rw [lintegral_mul_const _ hρm.coe_nnreal_ennreal, ← hc, ENNReal.coe_inv hcpos.ne',
      ENNReal.coe_toNNReal hctop, ENNReal.mul_inv_cancel hc0 hctop]
  set w : ℝ → ℝ := fun s => ((d s : ℝ))⁻¹ with hw
  have hwm : Measurable w := (measurable_coe_nnreal_real.comp hdm).inv
  set q : ℕ → Ω → ℝ → ℝ := fun i ω s => g i ω s * φ s * w s with hq
  have hqm : ∀ i, Measurable (Function.uncurry (q i)) := fun i =>
    ((hg i).mul (hφ.comp measurable_snd)).mul (hwm.comp measurable_snd)
  have hqs : ∀ i ω, Measurable (q i ω) := fun i ω => (hqm i).comp measurable_prodMk_left
  have hdq : ∀ i ω s, d s • q i ω s = g i ω s * φ s := by
    intro i ω s
    rw [NNReal.smul_def, smul_eq_mul, hq, hw]
    field_simp [hdpos s]
  have hqint : ∀ i ω, Integrable (fun s => g i ω s * φ s) μ → Integrable (q i ω) lam := by
    intro i ω h
    rw [hlam, integrable_withDensity_iff_integrable_smul hdm]
    exact h.congr (ae_of_all _ fun s => (hdq i ω s).symm)
  have hqeq : ∀ i ω, ∫ s, q i ω s ∂lam = ∫ s, g i ω s * φ s ∂μ := by
    intro i ω
    rw [hlam, integral_withDensity_eq_integral_smul hdm]
    exact integral_congr_ae (ae_of_all _ fun s => hdq i ω s)
  set Λ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => lam with hΛ
  obtain ⟨hindc, hidc⟩ := L1CLT.coord_iid lam
  set A : ℕ → ℕ → Ω × (ℕ → ℝ) → ℝ :=
    fun i k p => (∑ l ∈ Finset.range k, q i p.1 (p.2 l)) / (k : ℝ) with hA
  set Z : ℕ → Ω → ℝ := fun i ω => ∫ s, g i ω s * φ s ∂μ with hZ
  have hZm : ∀ i, Measurable (Z i) := fun i =>
    (StronglyMeasurable.integral_prod_right' (f := fun p : Ω × ℝ => g i p.1 p.2 * φ p.2)
      ((hg i).mul (hφ.comp measurable_snd)).stronglyMeasurable).measurable
  have hAm : ∀ i k, Measurable (A i k) := fun i k =>
    (Finset.measurable_fun_sum _ fun l _ => (hqm i).comp
      (measurable_fst.prodMk ((measurable_pi_apply l).comp measurable_snd))).div_const _
  have hset : ∀ i, MeasurableSet
      {p : Ω × (ℕ → ℝ) | Tendsto (fun k => A i k p) atTop (𝓝 (Z i p.1))} := by
    intro i
    have e : {p : Ω × (ℕ → ℝ) | Tendsto (fun k => A i k p) atTop (𝓝 (Z i p.1))} =
        {p | Tendsto (fun k => A i k p - Z i p.1) atTop (𝓝 0)} := by
      ext p
      exact tendsto_sub_nhds_zero_iff.symm
    rw [e]
    exact measurableSet_tendsto (𝓝 0) fun k => (hAm i k).sub ((hZm i).comp measurable_fst)
  have hslln : ∀ i, ∀ᵐ ω ∂P, ∀ᵐ u ∂Λ, Tendsto (fun k => A i k (ω, u)) atTop (𝓝 (Z i ω)) := by
    intro i
    filter_upwards [hint i] with ω hω
    have hqi := hqint i ω hω
    have hX0 : Integrable (fun u : ℕ → ℝ => q i ω (u 0)) Λ := by
      have h1 : Integrable (q i ω) (Λ.map fun u => u 0) := by
        rw [hΛ, Measure.infinitePi_map_eval]
        exact hqi
      exact h1.comp_measurable (measurable_pi_apply 0)
    have hlaw := strong_law_ae_real (fun l (u : ℕ → ℝ) => q i ω (u l)) hX0
      (fun a b hab => (hindc.comp (fun _ => q i ω) (fun _ => hqs i ω)).indepFun hab)
      (fun l => (hidc l).comp (hqs i ω))
    have hmeanq : ∫ u, q i ω (u 0) ∂Λ = Z i ω := by
      show _ = ∫ s, g i ω s * φ s ∂μ
      rw [← hqeq i ω]
      have h2 := integral_map (μ := Λ) (measurable_pi_apply 0).aemeasurable
        (f := q i ω) (hqs i ω).aestronglyMeasurable
      rw [hΛ, Measure.infinitePi_map_eval] at h2
      exact h2.symm
    filter_upwards [hlaw] with u hu
    rw [hmeanq] at hu
    exact hu
  have hswap : ∀ᵐ u ∂Λ, ∀ i, ∀ᵐ ω ∂P, Tendsto (fun k => A i k (ω, u)) atTop (𝓝 (Z i ω)) := by
    rw [ae_all_iff]
    intro i
    exact (Measure.ae_ae_comm (hset i)).1 (hslln i)
  obtain ⟨u₀, hu₀⟩ := hswap.exists
  refine ⟨fun h => limsup
    (fun k : ℕ => (∑ l ∈ Finset.range k, h (u₀ l) * φ (u₀ l) * w (u₀ l)) / (k : ℝ)) atTop,
    ?_, fun i => ?_⟩
  · exact Measurable.limsup fun k => (Finset.measurable_fun_sum _ fun l _ =>
      ((measurable_pi_apply (u₀ l)).mul_const _).mul_const _).div_const _
  · filter_upwards [hu₀ i] with ω hω
    exact hω.limsup_eq.symm

end MonteCarlo

/-! ### Rescaled kernels as random elements of `L²(μ)` -/

section Kernel

/-- `L²(μ)` with its Borel σ-algebra (local to this file). -/
@[instance_reducible] noncomputable def L1CLT.l2Borel (μ : Measure ℝ) : MeasurableSpace (Lp ℝ 2 μ) :=
  borel _

attribute [local instance] L1CLT.l2Borel

theorem L1CLT.l2BorelSpace (μ : Measure ℝ) : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩

attribute [local instance] L1CLT.l2BorelSpace

theorem L1CLT.fact_two_ne_top : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩

attribute [local instance] L1CLT.fact_two_ne_top

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Second moments `E g_i(·, s)²` of the kernels. -/
noncomputable def L1CLT.secondMoment (P : Measure Ω) (g : ℕ → Ω → ℝ → ℝ) (i : ℕ) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (g i ω s ^ 2) ∂P

/-- The standard deviation `σ(s) = (E g₀(·, s)²)^{1/2}` (`0` where it is infinite). -/
noncomputable def L1CLT.sd (P : Measure Ω) (g : ℕ → Ω → ℝ → ℝ) (s : ℝ) : ℝ :=
  (L1CLT.secondMoment P g 0 s ^ ((1 : ℝ) / 2)).toReal

/-- The rescaled kernels `g_i(ω, s) / σ(s)^{1/2}` (`0` where `σ(s) = 0`). -/
noncomputable def L1CLT.psi0 (P : Measure Ω) (g : ℕ → Ω → ℝ → ℝ) (i : ℕ) (ω : Ω) (s : ℝ) : ℝ :=
  g i ω s / √(L1CLT.sd P g s)

/-- The squared `L²(μ)` norm of `L1CLT.psi0`. -/
noncomputable def L1CLT.psiNormSq (P : Measure Ω) (μ : Measure ℝ) (g : ℕ → Ω → ℝ → ℝ) (i : ℕ)
    (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ t, ENNReal.ofReal (L1CLT.psi0 P g i ω t ^ 2) ∂μ

open scoped Classical in
/-- The rescaled kernels, set to zero off the event where they are square integrable. -/
noncomputable def L1CLT.psi (P : Measure Ω) (μ : Measure ℝ) (g : ℕ → Ω → ℝ → ℝ) (i : ℕ)
    (ω : Ω) (s : ℝ) : ℝ :=
  if L1CLT.psiNormSq P μ g i ω < ∞ then L1CLT.psi0 P g i ω s else 0

open scoped Classical in
/-- The rescaled kernels as elements of `L²(μ)`. -/
noncomputable def L1CLT.psiLp (P : Measure Ω) (μ : Measure ℝ) (g : ℕ → Ω → ℝ → ℝ) (i : ℕ)
    (ω : Ω) : Lp ℝ 2 μ :=
  if h : MemLp (L1CLT.psi P μ g i ω) 2 μ then h.toLp _ else 0

variable {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [SigmaFinite μ]
  {g : ℕ → Ω → ℝ → ℝ}

omit [IsProbabilityMeasure P] in
theorem L1CLT.sd_nonneg (s : ℝ) : 0 ≤ L1CLT.sd P g s := ENNReal.toReal_nonneg

omit [IsProbabilityMeasure P] in
theorem L1CLT.secondMoment_eq (hid : ∀ i, IdentDistrib (g i) (g 0) P P) (i : ℕ) (s : ℝ) :
    L1CLT.secondMoment P g i s = L1CLT.secondMoment P g 0 s :=
  (((hid i).comp (measurable_pi_apply s)).comp
    (show Measurable fun x : ℝ => ENNReal.ofReal (x ^ 2) by fun_prop)).lintegral_eq

theorem L1CLT.measurable_secondMoment (hgm : ∀ i, Measurable (Function.uncurry (g i))) (i : ℕ) :
    Measurable (L1CLT.secondMoment P g i) :=
  Measurable.lintegral_prod_left' (f := fun p : Ω × ℝ => ENNReal.ofReal (g i p.1 p.2 ^ 2))
    ((hgm i).pow_const 2).ennreal_ofReal

theorem L1CLT.measurable_sd (hgm : ∀ i, Measurable (Function.uncurry (g i))) :
    Measurable (L1CLT.sd P g) :=
  ((L1CLT.measurable_secondMoment hgm 0).pow_const _).ennreal_toReal

theorem L1CLT.measurable_psi0 (hgm : ∀ i, Measurable (Function.uncurry (g i))) (i : ℕ) :
    Measurable (Function.uncurry (L1CLT.psi0 P g i)) :=
  (hgm i).div ((L1CLT.measurable_sd hgm).sqrt.comp measurable_snd)

theorem L1CLT.measurable_psiNormSq (hgm : ∀ i, Measurable (Function.uncurry (g i))) (i : ℕ) :
    Measurable (L1CLT.psiNormSq P μ g i) :=
  Measurable.lintegral_prod_right'
    (f := fun p : Ω × ℝ => ENNReal.ofReal (L1CLT.psi0 P g i p.1 p.2 ^ 2))
    ((L1CLT.measurable_psi0 hgm i).pow_const 2).ennreal_ofReal

theorem L1CLT.measurable_psi (hgm : ∀ i, Measurable (Function.uncurry (g i))) (i : ℕ) :
    Measurable (Function.uncurry (L1CLT.psi P μ g i)) := by
  classical
  refine Measurable.ite ?_ (L1CLT.measurable_psi0 hgm i) measurable_const
  exact measurableSet_lt ((L1CLT.measurable_psiNormSq hgm i).comp measurable_fst) measurable_const

omit [IsProbabilityMeasure P] in
/-- `E ψ_i(·, s)² ≤ σ(s)`. -/
theorem L1CLT.lintegral_psi0_sq_le (hid : ∀ i, IdentDistrib (g i) (g 0) P P) (i : ℕ) (s : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (L1CLT.psi0 P g i ω s ^ 2) ∂P ≤ ENNReal.ofReal (L1CLT.sd P g s) := by
  have e : ∀ ω, ENNReal.ofReal (L1CLT.psi0 P g i ω s ^ 2) =
      ENNReal.ofReal (g i ω s ^ 2) * ENNReal.ofReal (L1CLT.sd P g s)⁻¹ := by
    intro ω
    rw [L1CLT.psi0, div_pow, Real.sq_sqrt (L1CLT.sd_nonneg s), div_eq_mul_inv,
      ENNReal.ofReal_mul (sq_nonneg _)]
  simp_rw [e]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  change L1CLT.secondMoment P g i s * _ ≤ _
  rw [L1CLT.secondMoment_eq hid i s]
  rcases (L1CLT.sd_nonneg (P := P) (g := g) s).eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · have hne : L1CLT.secondMoment P g 0 s ^ ((1 : ℝ) / 2) ≠ ∞ :=
      (ENNReal.toReal_pos_iff.1 hpos).2.ne
    have ha : L1CLT.secondMoment P g 0 s = ENNReal.ofReal (L1CLT.sd P g s) ^ 2 := by
      rw [L1CLT.sd, ENNReal.ofReal_toReal hne, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rw [ha, ← ENNReal.ofReal_pow hpos.le, ← ENNReal.ofReal_mul (by positivity)]
    apply le_of_eq
    congr 1
    field_simp

omit [IsProbabilityMeasure P] [SigmaFinite μ] in
theorem L1CLT.lintegral_sd_lt_top
    (hpg : ∫⁻ s, (∫⁻ ω, ENNReal.ofReal (g 0 ω s ^ 2) ∂P) ^ ((1 : ℝ) / 2) ∂μ < ∞) :
    ∫⁻ s, ENNReal.ofReal (L1CLT.sd P g s) ∂μ < ∞ :=
  (lintegral_mono fun _ => ENNReal.ofReal_toReal_le).trans_lt hpg

/-- `E ∫ ψ_i(·, s)² dμ(s) ≤ ∫ σ dμ`. -/
theorem L1CLT.lintegral_psiNormSq_le (hgm : ∀ i, Measurable (Function.uncurry (g i)))
    (hid : ∀ i, IdentDistrib (g i) (g 0) P P) (i : ℕ) :
    ∫⁻ ω, L1CLT.psiNormSq P μ g i ω ∂P ≤ ∫⁻ s, ENNReal.ofReal (L1CLT.sd P g s) ∂μ := by
  unfold L1CLT.psiNormSq
  rw [lintegral_lintegral_swap
    (((L1CLT.measurable_psi0 hgm i).pow_const 2).ennreal_ofReal.aemeasurable)]
  exact lintegral_mono fun s => L1CLT.lintegral_psi0_sq_le hid i s

theorem L1CLT.ae_psiNormSq_lt_top (hgm : ∀ i, Measurable (Function.uncurry (g i)))
    (hid : ∀ i, IdentDistrib (g i) (g 0) P P)
    (hpg : ∫⁻ s, (∫⁻ ω, ENNReal.ofReal (g 0 ω s ^ 2) ∂P) ^ ((1 : ℝ) / 2) ∂μ < ∞) (i : ℕ) :
    ∀ᵐ ω ∂P, L1CLT.psiNormSq P μ g i ω < ∞ :=
  ae_lt_top (L1CLT.measurable_psiNormSq hgm i)
    ((L1CLT.lintegral_psiNormSq_le hgm hid i).trans_lt (L1CLT.lintegral_sd_lt_top hpg)).ne

omit [IsProbabilityMeasure P] [SigmaFinite μ] in
theorem L1CLT.psi_of_lt_top {i : ℕ} {ω : Ω} (h : L1CLT.psiNormSq P μ g i ω < ∞) :
    L1CLT.psi P μ g i ω = L1CLT.psi0 P g i ω := by
  funext s
  simp [L1CLT.psi, h]

omit [IsProbabilityMeasure P] [SigmaFinite μ] in
theorem L1CLT.psi_sq_le (i : ℕ) (ω : Ω) (s : ℝ) :
    L1CLT.psi P μ g i ω s ^ 2 ≤ L1CLT.psi0 P g i ω s ^ 2 := by
  classical
  unfold L1CLT.psi
  split_ifs
  · exact le_rfl
  · simp [sq_nonneg]

theorem L1CLT.integrable_of_lintegral {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (h : ∫⁻ x, ENNReal.ofReal (f x) ∂ν < ∞) : Integrable f ν := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  simp_rw [HasFiniteIntegral, Real.enorm_eq_ofReal (h0 _)]
  exact h

theorem L1CLT.memLp_psi (hgm : ∀ i, Measurable (Function.uncurry (g i))) (i : ℕ) (ω : Ω) :
    MemLp (L1CLT.psi P μ g i ω) 2 μ := by
  have hm : Measurable (L1CLT.psi P μ g i ω) :=
    (L1CLT.measurable_psi hgm i).comp measurable_prodMk_left
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  refine L1CLT.integrable_of_lintegral (hm.pow_const 2) (fun s => sq_nonneg _) ?_
  by_cases h : L1CLT.psiNormSq P μ g i ω < ∞
  · rw [L1CLT.psi_of_lt_top h]
    exact h
  · simp [L1CLT.psi, h]

theorem L1CLT.psiLp_eq (hgm : ∀ i, Measurable (Function.uncurry (g i))) (i : ℕ) (ω : Ω) :
    L1CLT.psiLp P μ g i ω = (L1CLT.memLp_psi (P := P) (μ := μ) hgm i ω).toLp _ := by
  simp [L1CLT.psiLp, L1CLT.memLp_psi hgm i ω]

theorem L1CLT.inner_psiLp (hgm : ∀ i, Measurable (Function.uncurry (g i))) (e : Lp ℝ 2 μ)
    (i : ℕ) (ω : Ω) :
    ⟪e, L1CLT.psiLp P μ g i ω⟫_ℝ = ∫ s, e s * L1CLT.psi P μ g i ω s ∂μ := by
  rw [L1CLT.psiLp_eq hgm, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (L1CLT.memLp_psi (P := P) hgm i ω)] with s hs
  rw [hs]
  simp [mul_comm]

theorem L1CLT.measurable_psiLp (hgm : ∀ i, Measurable (Function.uncurry (g i))) (i : ℕ) :
    Measurable (L1CLT.psiLp P μ g i) := by
  refine L1CLT.measurable_of_inner fun e => ?_
  simp_rw [L1CLT.inner_psiLp hgm]
  exact (StronglyMeasurable.integral_prod_right'
    (f := fun p : Ω × ℝ => e p.2 * L1CLT.psi P μ g i p.1 p.2)
    (((Lp.stronglyMeasurable e).measurable.comp measurable_snd).mul
      (L1CLT.measurable_psi hgm i)).stronglyMeasurable).measurable

theorem L1CLT.coeFn_psiLp (hgm : ∀ i, Measurable (Function.uncurry (g i))) (i : ℕ) (ω : Ω) :
    (L1CLT.psiLp P μ g i ω : ℝ → ℝ) =ᵐ[μ] L1CLT.psi P μ g i ω := by
  rw [L1CLT.psiLp_eq hgm]
  exact MemLp.coeFn_toLp _

theorem L1CLT.lintegral_psi_sq_lt_top (hgm : ∀ i, Measurable (Function.uncurry (g i)))
    (hid : ∀ i, IdentDistrib (g i) (g 0) P P)
    (hpg : ∫⁻ s, (∫⁻ ω, ENNReal.ofReal (g 0 ω s ^ 2) ∂P) ^ ((1 : ℝ) / 2) ∂μ < ∞) (i : ℕ) :
    ∫⁻ ω, ∫⁻ s, ENNReal.ofReal (L1CLT.psi P μ g i ω s ^ 2) ∂μ ∂P < ∞ :=
  (lintegral_mono fun ω => lintegral_mono fun s =>
    ENNReal.ofReal_le_ofReal (L1CLT.psi_sq_le i ω s)).trans_lt
      ((L1CLT.lintegral_psiNormSq_le hgm hid i).trans_lt (L1CLT.lintegral_sd_lt_top hpg))

theorem L1CLT.norm_psiLp_sq (hgm : ∀ i, Measurable (Function.uncurry (g i))) (i : ℕ) (ω : Ω) :
    ‖L1CLT.psiLp P μ g i ω‖ ^ 2 = ∫ s, L1CLT.psi P μ g i ω s ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L1CLT.inner_psiLp hgm]
  refine integral_congr_ae ?_
  filter_upwards [L1CLT.coeFn_psiLp (P := P) hgm i ω] with s hs
  rw [hs, sq]

/-- `E‖Ψ_i‖² < ∞`. -/
theorem L1CLT.memLp_psiLp (hgm : ∀ i, Measurable (Function.uncurry (g i)))
    (hid : ∀ i, IdentDistrib (g i) (g 0) P P)
    (hpg : ∫⁻ s, (∫⁻ ω, ENNReal.ofReal (g 0 ω s ^ 2) ∂P) ^ ((1 : ℝ) / 2) ∂μ < ∞) (i : ℕ) :
    MemLp (L1CLT.psiLp P μ g i) 2 P := by
  have hm := L1CLT.measurable_psiLp (P := P) (μ := μ) hgm i
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  refine L1CLT.integrable_of_lintegral (hm.norm.pow_const 2) (fun _ => sq_nonneg _) ?_
  simp_rw [L1CLT.norm_psiLp_sq hgm]
  refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) (L1CLT.lintegral_psi_sq_lt_top hgm hid hpg i)
  rw [ofReal_integral_eq_lintegral_ofReal (L1CLT.memLp_psi (P := P) hgm i ω).integrable_sq
    (ae_of_all _ fun _ => sq_nonneg _)]

theorem L1CLT.inner_ae_eq (hgm : ∀ i, Measurable (Function.uncurry (g i)))
    (hid : ∀ i, IdentDistrib (g i) (g 0) P P)
    (hpg : ∫⁻ s, (∫⁻ ω, ENNReal.ofReal (g 0 ω s ^ 2) ∂P) ^ ((1 : ℝ) / 2) ∂μ < ∞)
    (h : Lp ℝ 2 μ) (i : ℕ) :
    ∀ᵐ ω ∂P, ⟪h, L1CLT.psiLp P μ g i ω⟫_ℝ = ∫ s, g i ω s * (h s / √(L1CLT.sd P g s)) ∂μ := by
  filter_upwards [L1CLT.ae_psiNormSq_lt_top hgm hid hpg i] with ω hω
  rw [L1CLT.inner_psiLp hgm, L1CLT.psi_of_lt_top hω]
  congr 1
  funext s
  simp only [L1CLT.psi0]
  ring

theorem L1CLT.integrable_kernel_mul (hgm : ∀ i, Measurable (Function.uncurry (g i)))
    (hid : ∀ i, IdentDistrib (g i) (g 0) P P)
    (hpg : ∫⁻ s, (∫⁻ ω, ENNReal.ofReal (g 0 ω s ^ 2) ∂P) ^ ((1 : ℝ) / 2) ∂μ < ∞)
    (h : Lp ℝ 2 μ) (i : ℕ) :
    ∀ᵐ ω ∂P, Integrable (fun s => g i ω s * (h s / √(L1CLT.sd P g s))) μ := by
  filter_upwards [L1CLT.ae_psiNormSq_lt_top hgm hid hpg i] with ω hω
  have hi := (Lp.memLp h).integrable_mul (L1CLT.memLp_psi (P := P) hgm i ω)
  rw [L1CLT.psi_of_lt_top hω] at hi
  refine hi.congr (ae_of_all _ fun s => ?_)
  simp only [Pi.mul_apply, L1CLT.psi0]
  ring

/-- The coordinates `⟪h, Ψ_i⟫` are i.i.d. -/
theorem L1CLT.psi_coord (hgm : ∀ i, Measurable (Function.uncurry (g i))) (hind : iIndepFun g P)
    (hid : ∀ i, IdentDistrib (g i) (g 0) P P)
    (hpg : ∫⁻ s, (∫⁻ ω, ENNReal.ofReal (g 0 ω s ^ 2) ∂P) ^ ((1 : ℝ) / 2) ∂μ < ∞)
    (h : Lp ℝ 2 μ) :
    iIndepFun (fun i ω => ⟪h, L1CLT.psiLp P μ g i ω⟫_ℝ) P ∧
      ∀ i, IdentDistrib (fun ω => ⟪h, L1CLT.psiLp P μ g i ω⟫_ℝ)
        (fun ω => ⟪h, L1CLT.psiLp P μ g 0 ω⟫_ℝ) P P := by
  have hφm : Measurable fun s => h s / √(L1CLT.sd P g s) :=
    (Lp.stronglyMeasurable h).measurable.div (L1CLT.measurable_sd hgm).sqrt
  obtain ⟨F, hF, hFeq⟩ := L1CLT.exists_measurable_integral_eq P μ g hgm _ hφm
    (L1CLT.integrable_kernel_mul hgm hid hpg h)
  have hae : ∀ i, (fun ω => F (g i ω)) =ᵐ[P] fun ω => ⟪h, L1CLT.psiLp P μ g i ω⟫_ℝ := by
    intro i
    filter_upwards [hFeq i, L1CLT.inner_ae_eq hgm hid hpg h i] with ω h1 h2
    rw [h2, h1]
  have hmi : ∀ j, Measurable fun ω => ⟪h, L1CLT.psiLp P μ g j ω⟫_ℝ :=
    fun j => L1CLT.measurable_inner h (L1CLT.measurable_psiLp hgm j)
  refine ⟨(hind.comp (fun _ => F) (fun _ => hF)).congr hae, fun i => ?_⟩
  exact ((IdentDistrib.of_ae_eq (hmi i).aemeasurable (hae i).symm).trans
    ((hid i).comp hF)).trans
      (IdentDistrib.of_ae_eq (hF.comp_aemeasurable (hid 0).aemeasurable_fst) (hae 0))

/-- The coordinates `⟪h, Ψ₀⟫` have mean zero. -/
theorem L1CLT.psi_mean (hgm : ∀ i, Measurable (Function.uncurry (g i)))
    (hid : ∀ i, IdentDistrib (g i) (g 0) P P)
    (hmean : ∀ᵐ s ∂μ, Integrable (fun ω => g 0 ω s) P ∧ ∫ ω, g 0 ω s ∂P = 0)
    (hpg : ∫⁻ s, (∫⁻ ω, ENNReal.ofReal (g 0 ω s ^ 2) ∂P) ^ ((1 : ℝ) / 2) ∂μ < ∞)
    (h : Lp ℝ 2 μ) :
    ∫ ω, ⟪h, L1CLT.psiLp P μ g 0 ω⟫_ℝ ∂P = 0 := by
  have hhm : Measurable (h : ℝ → ℝ) := (Lp.stronglyMeasurable h).measurable
  have hpm := L1CLT.measurable_psi (P := P) (μ := μ) hgm 0
  have hint1 : Integrable (fun p : Ω × ℝ => h p.2 ^ 2) (P.prod μ) := by
    refine L1CLT.integrable_of_lintegral ((hhm.comp measurable_snd).pow_const 2)
      (fun _ => sq_nonneg _) ?_
    rw [lintegral_prod (fun p : Ω × ℝ => ENNReal.ofReal (h p.2 ^ 2))
      ((hhm.comp measurable_snd).pow_const 2).ennreal_ofReal.aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
    exact (Lp.memLp h).integrable_sq.lintegral_lt_top
  have hint2 : Integrable (fun p : Ω × ℝ => L1CLT.psi P μ g 0 p.1 p.2 ^ 2) (P.prod μ) := by
    refine L1CLT.integrable_of_lintegral (hpm.pow_const 2) (fun _ => sq_nonneg _) ?_
    rw [lintegral_prod (fun p : Ω × ℝ => ENNReal.ofReal (L1CLT.psi P μ g 0 p.1 p.2 ^ 2))
      (hpm.pow_const 2).ennreal_ofReal.aemeasurable]
    exact L1CLT.lintegral_psi_sq_lt_top hgm hid hpg 0
  have hint : Integrable (Function.uncurry fun ω s => h s * L1CLT.psi P μ g 0 ω s) (P.prod μ) := by
    refine (hint1.add hint2).mono' ((hhm.comp measurable_snd).mul hpm).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [Pi.add_apply, Real.norm_eq_abs]
    change |h p.2 * L1CLT.psi P μ g 0 p.1 p.2| ≤ h p.2 ^ 2 + L1CLT.psi P μ g 0 p.1 p.2 ^ 2
    rw [abs_mul]
    nlinarith [sq_nonneg (|h p.2| - |L1CLT.psi P μ g 0 p.1 p.2|), abs_nonneg (h p.2),
      abs_nonneg (L1CLT.psi P μ g 0 p.1 p.2), sq_abs (h p.2), sq_abs (L1CLT.psi P μ g 0 p.1 p.2)]
  simp_rw [L1CLT.inner_psiLp hgm]
  rw [integral_integral_swap hint]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hmean] with s hs
  have e : ∫ ω, h s * L1CLT.psi P μ g 0 ω s ∂P = ∫ ω, h s / √(L1CLT.sd P g s) * g 0 ω s ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [L1CLT.ae_psiNormSq_lt_top hgm hid hpg 0] with ω hω
    rw [L1CLT.psi_of_lt_top hω, L1CLT.psi0]
    ring
  rw [e, integral_const_mul, hs.2, mul_zero]
  rfl

omit [SigmaFinite μ] in
theorem L1CLT.memLp_sqrt_sd (hgm : ∀ i, Measurable (Function.uncurry (g i)))
    (hpg : ∫⁻ s, (∫⁻ ω, ENNReal.ofReal (g 0 ω s ^ 2) ∂P) ^ ((1 : ℝ) / 2) ∂μ < ∞) :
    MemLp (fun s => √(L1CLT.sd P g s)) 2 μ := by
  have hm : Measurable fun s => √(L1CLT.sd P g s) := (L1CLT.measurable_sd hgm).sqrt
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  simp_rw [Real.sq_sqrt (L1CLT.sd_nonneg _)]
  exact L1CLT.integrable_of_lintegral (L1CLT.measurable_sd hgm) (fun _ => L1CLT.sd_nonneg _)
    (L1CLT.lintegral_sd_lt_top hpg)

omit [SigmaFinite μ] in
theorem L1CLT.coeFn_mul (f₂ f : Lp ℝ 2 μ) :
    (((ContinuousLinearMap.mul ℝ ℝ).holderL μ (2 : ℝ≥0∞) (2 : ℝ≥0∞) (1 : ℝ≥0∞) f₂ f :
      Lp ℝ 1 μ) : ℝ → ℝ) =ᵐ[μ]
      fun s => f₂ s * f s := by
  rw [ContinuousLinearMap.holderL_apply_apply]
  filter_upwards [ContinuousLinearMap.coeFn_holder (r := 1) (ContinuousLinearMap.mul ℝ ℝ) f₂ f]
    with s hs
  rw [hs]
  simp

/-- `ξ_i = σ^{1/2} Ψ_i` in `L¹(μ)` almost surely. -/
theorem L1CLT.toLp_eq (hgm : ∀ i, Measurable (Function.uncurry (g i)))
    (hid : ∀ i, IdentDistrib (g i) (g 0) P P)
    (hpg : ∫⁻ s, (∫⁻ ω, ENNReal.ofReal (g 0 ω s ^ 2) ∂P) ^ ((1 : ℝ) / 2) ∂μ < ∞)
    (hg : ∀ i ω, MemLp (g i ω) 1 μ) (i : ℕ) :
    ∀ᵐ ω ∂P, (hg i ω).toLp (g i ω) = (ContinuousLinearMap.mul ℝ ℝ).holderL μ 2 2 1
      ((L1CLT.memLp_sqrt_sd hgm hpg).toLp _) (L1CLT.psiLp P μ g i ω) := by
  have hM2fin : ∀ᵐ s ∂μ, L1CLT.secondMoment P g 0 s < ∞ := by
    have h1 := ae_lt_top ((L1CLT.measurable_secondMoment (P := P) hgm 0).pow_const ((1 : ℝ) / 2)) hpg.ne
    filter_upwards [h1] with s hs
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 hs
  have hzero : ∀ᵐ s ∂μ, ∀ᵐ ω ∂P, L1CLT.sd P g s = 0 → g i ω s = 0 := by
    filter_upwards [hM2fin] with s hs
    by_cases h0 : L1CLT.sd P g s = 0
    · have hM : L1CLT.secondMoment P g i s = 0 := by
        rw [L1CLT.secondMoment_eq hid]
        rw [L1CLT.sd, ENNReal.toReal_eq_zero_iff] at h0
        rcases h0 with h0 | h0
        · rcases ENNReal.rpow_eq_zero_iff.1 h0 with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact h1
          · norm_num at h2
        · exact absurd h0 (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hs.ne)
      have hms : Measurable fun ω => ENNReal.ofReal (g i ω s ^ 2) :=
        (((hgm i).comp measurable_prodMk_right).pow_const 2).ennreal_ofReal
      rw [L1CLT.secondMoment, lintegral_eq_zero_iff hms] at hM
      filter_upwards [hM] with ω hω _
      have h2 : g i ω s ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.1 hω
      nlinarith [sq_nonneg (g i ω s)]
    · exact ae_of_all _ fun ω h => absurd h h0
  have hset : MeasurableSet {p : ℝ × Ω | L1CLT.sd P g p.1 = 0 → g i p.2 p.1 = 0} := by
    have e : {p : ℝ × Ω | L1CLT.sd P g p.1 = 0 → g i p.2 p.1 = 0} =
        {p | L1CLT.sd P g p.1 = 0}ᶜ ∪ {p | g i p.2 p.1 = 0} := by
      ext p
      simp [imp_iff_not_or]
    rw [e]
    exact (measurableSet_eq_fun ((L1CLT.measurable_sd hgm).comp measurable_fst)
      measurable_const).compl.union
        (measurableSet_eq_fun ((hgm i).comp measurable_swap) measurable_const)
  have hzero' := (Measure.ae_ae_comm hset).1 hzero
  filter_upwards [hzero', L1CLT.ae_psiNormSq_lt_top hgm hid hpg i] with ω hω hG
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp (hg i ω), L1CLT.coeFn_mul _ (L1CLT.psiLp P μ g i ω),
    MemLp.coeFn_toLp (L1CLT.memLp_sqrt_sd hgm hpg), L1CLT.coeFn_psiLp (P := P) hgm i ω, hω]
    with s h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, L1CLT.psi_of_lt_top hG]
  simp only [L1CLT.psi0]
  by_cases h0 : L1CLT.sd P g s = 0
  · rw [h5 h0, h0]
    simp
  · have hne : √(L1CLT.sd P g s) ≠ 0 :=
      Real.sqrt_ne_zero'.2 (lt_of_le_of_ne (L1CLT.sd_nonneg s) (Ne.symm h0))
    field_simp

/-- **The central limit theorem in `L¹(μ)` for pregaussian kernels.** -/
theorem l1PregaussianCLT : L1PregaussianCLT := by
  intro Ω _ P _ μ _ g hgm hind hid hmean hpg hg
  set Ψ : ℕ → Ω → Lp ℝ 2 μ := fun i => L1CLT.psiLp P μ g i with hΨ
  have hcoord := fun h => L1CLT.psi_coord hgm hind hid hpg h
  obtain ⟨ν, hG, hc, hconv⟩ := L1CLT.hilbert_clt (X := Ψ) (P := P)
    (fun i => L1CLT.measurable_psiLp hgm i) (L1CLT.memLp_psiLp hgm hid hpg 0)
    (fun h => (hcoord h).1) (fun h => (hcoord h).2) (fun h => L1CLT.psi_mean hgm hid hmean hpg h)
  set M : Lp ℝ 2 μ →L[ℝ] Lp ℝ 1 μ := (ContinuousLinearMap.mul ℝ ℝ).holderL μ 2 2 1
    ((L1CLT.memLp_sqrt_sd hgm hpg).toLp _) with hM
  have hMm : Measurable M := M.continuous.measurable
  refine ⟨ν.map M, inferInstance, fun L => ?_, ?_⟩
  · rw [integral_map hMm.aemeasurable L.continuous.aestronglyMeasurable]
    exact hc (L.comp M)
  · have h1 := hconv.continuous_comp M.continuous
    have hae : ∀ᵐ ω ∂P, ∀ i, (hg i ω).toLp (g i ω) = M (Ψ i ω) :=
      ae_all_iff.2 fun i => L1CLT.toLp_eq hgm hid hpg hg i
    have h2 : ∀ n : ℕ, (M ∘ fun ω => (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω) =ᵐ[P]
        fun ω => (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, (hg i ω).toLp (g i ω) := by
      intro n
      filter_upwards [hae] with ω hω
      simp only [Function.comp_apply, map_smul, map_sum, hω]
    have h3 := h1.congr h2 (ae_of_all _ fun _ => rfl)
    exact tendstoInDistribution_id_of (by rw [Function.comp_id]) h3

end Kernel

end QuantileProcess.Core
