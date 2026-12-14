/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.QuantileCLT
import QuantileProcess.IntegratedQuantile.TailsDecomp
import QuantileProcess.IntegratedQuantile.TailsConditions
import Mathlib.Probability.StrongLaw

/-!
# A Glivenko–Cantelli property in `A`

If `E|X₁| < ∞`, then `‖F̃_n - F̃‖_A ≤ ∫_ℝ |F_n - F| → 0` almost surely. In the primitive
representation, `‖F̃_n - F̃‖_A = ‖J F̃_n - J F̃‖_∞` with `J F̃ = prim F`.

Proof: `J(F̃_n - F̃)(x) = ∫_{-∞}^x (F_n - F)` gives the inequality (`norm_prim_sub_le`). Almost
surely `F_n(q) → F(q)` for every rational `q` (strong law), hence, by monotonicity, `F_n(t) → F(t)`
at every continuity point of `F`, so for almost every `t`. On `(-∞, 0]` the nonnegative functions
`F_n` converge almost everywhere to `F` and `∫_{-∞}^0 F_n = n⁻¹ ∑ (-X_i)₊ → E(-X₁)₊ = ∫_{-∞}^0 F`
(strong law), so `∫_{-∞}^0 |F_n - F| → 0` (Scheffé's lemma); on `(0, ∞)` the same argument
applies to `1 - F_n` and `1 - F`, with `∫_0^∞ (1 - F_n) = n⁻¹ ∑ (X_i)₊ → E(X₁)₊ = ∫_0^∞ (1 - F)`.

* `ae_tendsto_integral_abs_empCdf_sub`: `∫ |F_n - F| → 0` almost surely.
* `ae_tendsto_primEmb_admEmpCdf`: `J F̃_n → J F̃` almost surely in `C(EReal, ℝ)`.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

/-! ### Deterministic lemmas -/

/-- Scheffé's lemma: nonnegative integrable `g_n → f` almost everywhere with `∫ g_n → ∫ f`
implies `∫ |g_n - f| → 0`. -/
theorem tendsto_integral_abs_sub_of_tendsto_integral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : ℕ → α → ℝ} {f : α → ℝ} (hg : ∀ᶠ n in atTop, Integrable (g n) μ)
    (hf : Integrable f μ) (hg0 : ∀ n, 0 ≤ᵐ[μ] g n) (hf0 : 0 ≤ᵐ[μ] f)
    (hlim : ∀ᵐ a ∂μ, Tendsto (fun n => g n a) atTop (𝓝 (f a)))
    (hint : Tendsto (fun n => ∫ a, g n a ∂μ) atTop (𝓝 (∫ a, f a ∂μ))) :
    Tendsto (fun n => ∫ a, |g n a - f a| ∂μ) atTop (𝓝 0) := by
  have hbd : ∀ n, ∀ᵐ a ∂μ, ‖min (g n a) (f a)‖ ≤ f a := fun n => by
    filter_upwards [hg0 n, hf0] with a h1 h2
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min h1 h2)]
    exact min_le_right _ _
  have hmin : Tendsto (fun n => ∫ a, min (g n a) (f a) ∂μ) atTop (𝓝 (∫ a, f a ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence f
      (hg.mono fun n hn => (hn.aemeasurable.min hf.aemeasurable).aestronglyMeasurable)
      (Eventually.of_forall hbd) hf ?_
    filter_upwards [hlim] with a ha
    simpa using ha.min (tendsto_const_nhds (x := f a))
  have heq : ∀ᶠ n in atTop, ∫ a, g n a ∂μ + ∫ a, f a ∂μ - 2 * ∫ a, min (g n a) (f a) ∂μ =
      ∫ a, |g n a - f a| ∂μ := by
    filter_upwards [hg] with n hn
    have hm : Integrable (fun a => min (g n a) (f a)) μ :=
      hf.mono' (hn.aemeasurable.min hf.aemeasurable).aestronglyMeasurable (hbd n)
    have e : (fun a => |g n a - f a|) = fun a => (g n a + f a) - 2 * min (g n a) (f a) := by
      funext a
      rcases le_total (g n a) (f a) with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
    rw [e, integral_sub (f := fun a => g n a + f a) (hn.add hf) (hm.const_mul 2),
      integral_add hn hf, integral_const_mul]
  have h := (hint.add (tendsto_const_nhds (x := ∫ a, f a ∂μ))).sub (hmin.const_mul 2)
  rw [show ∫ a, f a ∂μ + ∫ a, f a ∂μ - 2 * ∫ a, f a ∂μ = 0 by ring] at h
  exact h.congr' heq

/-- Monotone functions converging on the rationals converge at every continuity point of the
limit. -/
theorem tendsto_of_monotone_of_tendsto_rat {G : ℕ → ℝ → ℝ} {F : ℝ → ℝ}
    (hG : ∀ n, Monotone (G n)) (hq : ∀ q : ℚ, Tendsto (fun n => G n q) atTop (𝓝 (F q)))
    {t : ℝ} (ht : ContinuousAt F t) :
    Tendsto (fun n => G n t) atTop (𝓝 (F t)) := by
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp (ht.eventually (lt_mem_nhds ha))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t - ε < t by linarith)
    have hFq : a < F q := h (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    filter_upwards [(hq q).eventually (lt_mem_nhds hFq)] with n hn
    exact hn.trans_le (hG n hq2.le)
  · obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp (ht.eventually (gt_mem_nhds hb))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < t + ε by linarith)
    have hFq : F q < b := h (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    filter_upwards [(hq q).eventually (gt_mem_nhds hFq)] with n hn
    exact (hG n hq1.le).trans_lt hn

theorem integral_Iic_empCdf (x : ℕ → ℝ) (n : ℕ) (c : ℝ) :
    ∫ t in Iic c, empCdf x n t = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, max (c - x i) 0 := by
  unfold empCdf
  rw [integral_const_mul, integral_finsetSum _ fun i _ => integrableOn_Iic_indicator c (x i)]
  simp only [integral_Iic_indicator]

theorem one_sub_empCdf_eq (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (t : ℝ) :
    1 - empCdf x n t = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (if t < x i then (1 : ℝ) else 0) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hs : ∑ i ∈ Finset.range n, (if t < x i then (1 : ℝ) else 0) =
      n - ∑ i ∈ Finset.range n, (if x i ≤ t then (1 : ℝ) else 0) := by
    rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl fun i _ => (show (if t < x i then (1 : ℝ) else 0) +
        (if x i ≤ t then 1 else 0) = 1 by split_ifs <;> first | (exfalso; linarith) | norm_num)]
    simp
  rw [empCdf, hs, mul_sub, inv_mul_cancel₀ hn']

theorem integral_Ioi_ite_lt (d : ℝ) :
    ∫ t in Ioi (0 : ℝ), (if t < d then (1 : ℝ) else 0) = max d 0 := by
  have : (fun t : ℝ => if t < d then (1 : ℝ) else 0) = (Iio d).indicator fun _ => 1 := by
    funext t; simp [Set.indicator, mem_Iio]
  rw [this, integral_indicator_const _ measurableSet_Iio,
    measureReal_restrict_apply measurableSet_Iio, Iio_inter_Ioi, Real.volume_real_Ioo,
    smul_eq_mul, mul_one, sub_zero]

theorem integral_Ioi_one_sub_empCdf (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    ∫ t in Ioi (0 : ℝ), (1 - empCdf x n t) = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, max (x i) 0 := by
  simp_rw [one_sub_empCdf_eq x hn]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => integrableOn_ite_lt_Ioi 0 (x i)]
  simp only [integral_Ioi_ite_lt]

/-- `‖J G̃ - J F̃‖_∞ ≤ ∫ |G - F|`. -/
theorem norm_prim_sub_le {F G : ℝ → ℝ} (hF : IsIntegrableCDF F) (hG : IsIntegrableCDF G)
    (hint : Integrable fun t => |G t - F t|) :
    ‖prim G - prim F‖ ≤ ∫ t, |G t - F t| := by
  have hC : 0 ≤ ∫ t, |G t - F t| := integral_nonneg fun t => abs_nonneg _
  have hcoe : ∀ x : ℝ, ‖(prim G - prim F) x‖ ≤ ∫ t, |G t - F t| := by
    intro x
    obtain ⟨hGi, hGe⟩ := prim_coe hG x
    obtain ⟨hFi, hFe⟩ := prim_coe hF x
    have hdiff : (prim G - prim F) x = ∫ t in Iic x, (G t - F t) := by
      simp only [modCdf] at hGe hFe
      rw [ContinuousMap.sub_apply, hGe, hFe, integral_sub hGi (integrableOn_Iic_indicator x 0),
        integral_sub hFi (integrableOn_Iic_indicator x 0), integral_sub hGi hFi]
      ring
    rw [hdiff, Real.norm_eq_abs]
    calc |∫ t in Iic x, (G t - F t)| ≤ ∫ t in Iic x, |G t - F t| := abs_integral_le_integral_abs
      _ ≤ ∫ t, |G t - F t| := setIntegral_le_integral hint (ae_of_all _ fun t => abs_nonneg _)
  refine (ContinuousMap.norm_le _ hC).mpr fun x => ?_
  induction x using EReal.rec with
  | bot => simp [hC]
  | coe x => exact hcoe x
  | top =>
    have ht : Tendsto (fun x : ℝ => (prim G - prim F) x) atTop
        (𝓝 ((prim G - prim F) ⊤)) :=
      ((prim G - prim F).continuous.tendsto ⊤).comp EReal.tendsto_coe_atTop
    exact le_of_tendsto ht.norm (Eventually.of_forall hcoe)

/-! ### Probabilistic lemmas -/

section Prob

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ} {X₀ : Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- The strong law for `g(X_i)`. -/
theorem ae_tendsto_avg_comp {μ : Measure ℝ} {g : ℝ → ℝ} (hg : Measurable g)
    (hX : IIDSample μ P X) (hgi : Integrable (fun ω => g (X 0 ω)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (X i ω)) atTop
      (𝓝 (∫ ω, g (X 0 ω) ∂P)) := by
  have h := strong_law_ae (μ := P) (fun i ω => g (X i ω)) hgi
    (fun i j hij => (hX.indep.comp (fun _ => g) (fun _ => hg)).indepFun hij)
    (fun i => (hX.identDistrib i).comp hg)
  simpa only [smul_eq_mul] using h

theorem integrable_ite_le_and_integral_eq (hm : Measurable X₀) (q : ℝ) :
    Integrable (fun ω => if X₀ ω ≤ q then (1 : ℝ) else 0) P ∧
      ∫ ω, (if X₀ ω ≤ q then (1 : ℝ) else 0) ∂P = cdf (P.map X₀) q := by
  have hs : MeasurableSet {ω | X₀ ω ≤ q} := measurableSet_le hm measurable_const
  have e : (fun ω => if X₀ ω ≤ q then (1 : ℝ) else 0) = {ω | X₀ ω ≤ q}.indicator 1 := by
    funext ω; simp [Set.indicator]
  rw [e, cdf_map_eq_measureReal hm]
  exact ⟨(integrable_const (1 : ℝ)).indicator hs, integral_indicator_one hs⟩

/-- `∫_0^∞ (1 - F) = E X₊`, both finite, when `E|X| < ∞`. -/
theorem integrableOn_one_sub_cdf_Ioi_and_integral_eq (hm : Measurable X₀)
    (hX₀ : Integrable X₀ P) :
    IntegrableOn (fun t => 1 - cdf (P.map X₀) t) (Ioi 0) ∧
      ∫ t in Ioi 0, (1 - cdf (P.map X₀) t) = ∫ ω, max (X₀ ω) 0 ∂P := by
  have hF : IsCDF (cdf (P.map X₀)) := isCDF_cdf _
  have hL := lintegral_rpow_pos_part (P := P) hm one_pos
  simp only [Real.rpow_one, sub_self, Real.rpow_zero, one_mul, ENNReal.ofReal_one] at hL
  have hpos : Integrable (fun ω => max (X₀ ω) 0) P := hX₀.pos_part
  have h0 : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t => 1 - cdf (P.map X₀) t :=
    ae_of_all _ hF.fbar_nonneg
  have hfin : ∫⁻ t in Ioi 0, ENNReal.ofReal (1 - cdf (P.map X₀) t) < ∞ := by
    rw [← hL]; exact hpos.lintegral_lt_top
  have hI : IntegrableOn (fun t => 1 - cdf (P.map X₀) t) (Ioi 0) :=
    ⟨hF.measurable_fbar.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal h0).mpr hfin⟩
  refine ⟨hI, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h0 hF.measurable_fbar.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (f := fun ω => max (X₀ ω) 0)
      (ae_of_all _ fun ω => le_max_right _ _) hpos.aestronglyMeasurable, hL]

end Prob

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} {X : ℕ → Ω → ℝ}

/-- **Glivenko–Cantelli in `L¹`**: `∫ |F_n - F| → 0` almost surely, the integrals being finite
for `n ≥ 1`. -/
theorem ae_tendsto_integral_abs_empCdf_sub (hX : IIDSample μ P X) (hX₀ : Integrable (X 0) P) :
    ∀ᵐ ω ∂P, (∀ n, 0 < n → Integrable fun t => |empCdf (fun i => X i ω) n t - cdf μ t|) ∧
      Tendsto (fun n => ∫ t, |empCdf (fun i => X i ω) n t - cdf μ t|) atTop (𝓝 0) := by
  have hmap := hX.map_eq
  subst hmap
  have hXm := hX.measurable
  have hF : IsCDF (cdf (P.map (X 0))) := isCDF_cdf _
  obtain ⟨hLF, hLFe⟩ := integral_Iic_cdf hX₀ (hXm 0) 0
  have hcdf : (fun t => P.real {ω | X 0 ω ≤ t}) = cdf (P.map (X 0)) :=
    funext fun t => (cdf_map_eq_measureReal (hXm 0) t).symm
  rw [hcdf] at hLF hLFe
  have hLF' : IntegrableOn (cdf (P.map (X 0))) (Iic 0) := hLF
  obtain ⟨hRF, hRFe⟩ := integrableOn_one_sub_cdf_Ioi_and_integral_eq (P := P) (hXm 0) hX₀
  -- the strong law at the rationals and for the two half-line integrals
  have hE1 : ∀ᵐ ω ∂P, ∀ q : ℚ,
      Tendsto (fun n => empCdf (fun i => X i ω) n q) atTop (𝓝 (cdf (P.map (X 0)) q)) := by
    rw [ae_all_iff]
    intro q
    obtain ⟨hqi, hqe⟩ := integrable_ite_le_and_integral_eq (P := P) (hXm 0) (q : ℝ)
    have h := ae_tendsto_avg_comp (g := fun x : ℝ => if x ≤ (q : ℝ) then (1 : ℝ) else 0)
      (Measurable.ite measurableSet_Iic measurable_const measurable_const) hX hqi
    rw [hqe] at h
    exact h
  have hE2 := ae_tendsto_avg_comp (g := fun x : ℝ => max (0 - x) 0)
    ((measurable_const.sub measurable_id).max measurable_const) hX
    ((integrable_const (0 : ℝ)).sub hX₀).pos_part
  have hE3 := ae_tendsto_avg_comp (g := fun x : ℝ => max x 0)
    (measurable_id.max measurable_const) hX hX₀.pos_part
  -- almost every `t` is a continuity point of `F`
  have hcont : ∀ᵐ t ∂(volume : Measure ℝ), ContinuousAt (cdf (P.map (X 0))) t := by
    filter_upwards [hF.mono.countable_not_continuousAt.ae_notMem volume] with t ht
    simpa using ht
  filter_upwards [hE1, hE2, hE3] with ω h1 h2 h3
  set x : ℕ → ℝ := fun i => X i ω with hx
  have hpt : ∀ᵐ t ∂(volume : Measure ℝ),
      Tendsto (fun n => empCdf x n t) atTop (𝓝 (cdf (P.map (X 0)) t)) :=
    hcont.mono fun t ht => tendsto_of_monotone_of_tendsto_rat (fun n => monotone_empCdf x n) h1 ht
  have hLn : ∀ n, IntegrableOn (empCdf x n) (Iic 0) := fun n => integrableOn_empCdf_Iic x n 0
  have hRn : ∀ n, 0 < n → IntegrableOn (fun t => 1 - empCdf x n t) (Ioi 0) :=
    fun n hn => integrableOn_one_sub_empCdf_Ioi x hn 0
  have hR_eq : ∀ n t, |empCdf x n t - cdf (P.map (X 0)) t| =
      |(1 - empCdf x n t) - (1 - cdf (P.map (X 0)) t)| := fun n t => by
    rw [abs_sub_comm]; congr 1; ring
  have hint : ∀ n, 0 < n → Integrable fun t => |empCdf x n t - cdf (P.map (X 0)) t| := by
    intro n hn
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    refine IntegrableOn.union ((hLn n).sub hLF').abs ?_
    exact IntegrableOn.congr_fun ((hRn n hn).sub hRF).abs (fun t _ => (hR_eq n t).symm)
      measurableSet_Ioi
  refine ⟨hint, ?_⟩
  have hsplit : ∀ n, 0 < n → (∫ t in Iic 0, |empCdf x n t - cdf (P.map (X 0)) t|) +
      ∫ t in Ioi 0, |(1 - empCdf x n t) - (1 - cdf (P.map (X 0)) t)| =
      ∫ t, |empCdf x n t - cdf (P.map (X 0)) t| := by
    intro n hn
    have hI := hint n hn
    conv_rhs => rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hI.integrableOn
        hI.integrableOn]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => (hR_eq n t).symm
  -- the left half-line
  have hL : Tendsto (fun n => ∫ t in Iic 0, |empCdf x n t - cdf (P.map (X 0)) t|) atTop
      (𝓝 0) := by
    refine tendsto_integral_abs_sub_of_tendsto_integral (Eventually.of_forall hLn) hLF'
      (fun n => ae_of_all _ (Core.empCdf_nonneg x n)) (ae_of_all _ hF.nonneg)
      (ae_restrict_of_ae hpt) ?_
    rw [hLFe]
    refine h2.congr fun n => ?_
    rw [integral_Iic_empCdf x n 0]
  -- the right half-line
  have hR : Tendsto (fun n => ∫ t in Ioi 0, |(1 - empCdf x n t) - (1 - cdf (P.map (X 0)) t)|)
      atTop (𝓝 0) := by
    refine tendsto_integral_abs_sub_of_tendsto_integral (g := fun n t => 1 - empCdf x n t)
      (f := fun t => 1 - cdf (P.map (X 0)) t)
      ((eventually_gt_atTop 0).mono fun n hn => hRn n hn) hRF
      (fun n => ae_of_all _ fun t => sub_nonneg.mpr (Core.empCdf_le_one x n t))
      (ae_of_all _ hF.fbar_nonneg)
      (ae_restrict_of_ae (hpt.mono fun t ht => tendsto_const_nhds.sub ht)) ?_
    rw [hRFe]
    refine h3.congr' ((eventually_gt_atTop 0).mono fun n hn => ?_)
    dsimp only
    rw [integral_Ioi_one_sub_empCdf x hn]
  have h := hL.add hR
  rw [add_zero] at h
  exact h.congr' ((eventually_gt_atTop 0).mono fun n hn => hsplit n hn)

/-- **Glivenko–Cantelli in `A`**: `J F̃_n → J F̃` almost surely, for the empirical cdf as an
element of `𝔻¹_F` (`admEmpCdf`). -/
theorem ae_tendsto_primEmb_admEmpCdf [IsProbabilityMeasure μ] (hX : IIDSample μ P X)
    (hμ : Integrable id μ) :
    ∀ᵐ ω ∂P, Tendsto (fun n => primEmb _ (admEmpCdf (isIntegrableCDF_cdf hμ) (fun i => X i ω) n))
      atTop (𝓝 (primEmb _ ⟨cdf μ, (isIntegrableCDF_cdf hμ).isAdmissibleCDF_self⟩)) := by
  have hX₀ : Integrable (X 0) P := by
    have h := hμ
    rw [← hX.map_eq] at h
    exact (integrable_map_measure aestronglyMeasurable_id (hX.measurable 0).aemeasurable).mp h
  filter_upwards [ae_all_inSupport hX hμ, ae_tendsto_integral_abs_empCdf_sub hX hX₀]
    with ω hω hgc
  obtain ⟨hI, hT⟩ := hgc
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hT
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [admEmpCdf_of_good _ hn hω]
  exact norm_prim_sub_le (isIntegrableCDF_cdf hμ) (isAdmissibleCDF_empCdf hω hn).1 (hI n hn)

end QuantileProcess.IntegratedQuantile
