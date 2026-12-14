/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.Core.Empirical.VC
import QuantileProcess.Core.CLT.L1Pregaussian
import QuantileProcess.External.DonskerVCEquicontinuous
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.PartitionOfUnity

/-!
# The Donsker theorem in `C(EReal, ℝ)` from asymptotic equicontinuity

`DonskerVCContinuous` (`Core/Empirical/VC.lean`) is derived here from a single literature
statement, `External.DonskerVCEquicontinuous`: the asymptotic equicontinuity condition (2.1.8)
of van der Vaart and Wellner (2023) for a pointwise separable VC-subgraph class with
square-integrable envelope.

* `DonskerCont.measurable_of_eval`: a map into `C(EReal, ℝ)` is Borel measurable once its
  evaluations are (`C(EReal, ℝ)` is Polish, and evaluation on a countable dense set is a
  continuous injection into `ℝ^ℕ`).
* `DonskerCont.pointwise_separable`: the class `{h_t}` is pointwise separable, through a
  countable dense subset of `EReal`, continuity in the index, and `L²(P)`-continuity of
  `t ↦ h_t` (dominated convergence).
* `DonskerCont.approx`: asymptotic equicontinuity gives uniform tightness in `C(EReal, ℝ)`,
  through a finite cover of `EReal` by `L²(P)`-balls and a subordinate partition of unity.
* `donskerVCContinuous_of_equicontinuous`: with the scalar central limit theorem for every
  continuous linear functional, Prokhorov's theorem and uniqueness of laws with given
  one-dimensional projections, the normalized sums converge in distribution to a centered
  Gaussian measure with the given covariance.
-/

namespace QuantileProcess.Core

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.External
open scoped ENNReal NNReal

/-! ### Measurability in `C(EReal, ℝ)` -/

/-- A map into `C(EReal, ℝ)` is measurable once all its evaluations are. -/
theorem DonskerCont.measurable_of_eval {α : Type*} [MeasurableSpace α] {Φ : α → C(EReal, ℝ)}
    (h : ∀ t, Measurable fun a => Φ a t) : Measurable Φ := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense EReal
  have := hDc.to_subtype
  have hT : MeasurableEmbedding (fun f : C(EReal, ℝ) => fun d : D => f d) := by
    refine Continuous.measurableEmbedding ?_ ?_
    · exact continuous_pi fun d => continuous_eval_const (d : EReal)
    · intro f g hfg
      have hEq : Set.EqOn f g D := fun d hd => congrFun hfg ⟨d, hd⟩
      exact ContinuousMap.ext fun t => congrFun (Continuous.ext_on hD f.continuous g.continuous hEq) t
  rw [← hT.measurable_comp_iff]
  exact measurable_pi_iff.2 fun d => h d

/-! ### The setting -/

section Setting

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ} {h : EReal → ℝ → ℝ} {E : ℝ → ℝ}

/-- `u ↦ h_·(u)` as a map into `C(EReal, ℝ)`. -/
noncomputable def DonskerCont.phi (h : EReal → ℝ → ℝ) (hc : ∀ u, Continuous fun t => h t u) (u : ℝ) :
    C(EReal, ℝ) :=
  ⟨fun t => h t u, hc u⟩

omit [IsProbabilityMeasure P] in
theorem DonskerCont.memLp (hX0 : Measurable (X 0)) (hm : ∀ t, Measurable (h t))
    (hE : ∀ t u, |h t u| ≤ E u) (hE2 : MemLp (fun ω => E (X 0 ω)) 2 P) (t : EReal) :
    MemLp (fun ω => h t (X 0 ω)) 2 P :=
  hE2.of_le ((hm t).comp hX0).aestronglyMeasurable (ae_of_all _ fun _ => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact (hE t _).trans (le_abs_self _))

theorem DonskerCont.integrable (hX0 : Measurable (X 0)) (hm : ∀ t, Measurable (h t))
    (hE : ∀ t u, |h t u| ≤ E u) (hE2 : MemLp (fun ω => E (X 0 ω)) 2 P) (t : EReal) :
    Integrable (fun ω => h t (X 0 ω)) P :=
  (DonskerCont.memLp hX0 hm hE hE2 t).integrable one_le_two

theorem DonskerCont.measurable_phi (hc : ∀ u, Continuous fun t => h t u)
    (hm : ∀ t, Measurable (h t)) : Measurable (DonskerCont.phi h hc) :=
  DonskerCont.measurable_of_eval hm

theorem DonskerCont.norm_phi_le (hc : ∀ u, Continuous fun t => h t u) (hE : ∀ t u, |h t u| ≤ E u)
    (u : ℝ) : ‖DonskerCont.phi h hc u‖ ≤ E u :=
  (ContinuousMap.norm_le _ ((abs_nonneg _).trans (hE ⊤ u))).2 fun t => by
    rw [Real.norm_eq_abs]
    exact hE t u

theorem DonskerCont.integrable_phi (hc : ∀ u, Continuous fun t => h t u) (hX0 : Measurable (X 0))
    (hm : ∀ t, Measurable (h t)) (hE : ∀ t u, |h t u| ≤ E u)
    (hE2 : MemLp (fun ω => E (X 0 ω)) 2 P) :
    Integrable (fun ω => DonskerCont.phi h hc (X 0 ω)) P :=
  Integrable.mono' (hE2.integrable one_le_two)
    ((DonskerCont.measurable_phi hc hm).comp hX0).aestronglyMeasurable
    (ae_of_all _ fun _ => DonskerCont.norm_phi_le hc hE _)

theorem DonskerCont.integral_phi_apply (hc : ∀ u, Continuous fun t => h t u)
    (hX0 : Measurable (X 0)) (hm : ∀ t, Measurable (h t)) (hE : ∀ t u, |h t u| ≤ E u)
    (hE2 : MemLp (fun ω => E (X 0 ω)) 2 P) (t : EReal) :
    (∫ ω, DonskerCont.phi h hc (X 0 ω) ∂P) t = ∫ ω, h t (X 0 ω) ∂P := by
  have := (ContinuousMap.evalCLM ℝ t).integral_comp_comm
    (DonskerCont.integrable_phi hc hX0 hm hE hE2)
  rw [ContinuousMap.evalCLM_apply] at this
  exact this.symm

/-- The normalized sums in terms of `DonskerCont.phi`. -/
theorem DonskerCont.Y_eq (hc : ∀ u, Continuous fun t => h t u) (hX0 : Measurable (X 0))
    (hm : ∀ t, Measurable (h t)) (hE : ∀ t u, |h t u| ≤ E u)
    (hE2 : MemLp (fun ω => E (X 0 ω)) 2 P) {Y : ℕ → Ω → C(EReal, ℝ)}
    (hY : ∀ n ω t, Y n ω t =
      (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (h t (X i ω) - ∫ ω', h t (X 0 ω') ∂P))
    (n : ℕ) (ω : Ω) :
    Y n ω = (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n,
      (DonskerCont.phi h hc (X i ω) - ∫ ω', DonskerCont.phi h hc (X 0 ω') ∂P) := by
  ext t
  rw [hY]
  simp only [ContinuousMap.smul_apply, ContinuousMap.coe_sum, Finset.sum_apply,
    ContinuousMap.sub_apply, smul_eq_mul, DonskerCont.integral_phi_apply hc hX0 hm hE hE2]
  rfl

omit [IsProbabilityMeasure P] in
theorem DonskerCont.measurable_Y {Y : ℕ → Ω → C(EReal, ℝ)} (hX : ∀ i, Measurable (X i))
    (hm : ∀ t, Measurable (h t))
    (hY : ∀ n ω t, Y n ω t =
      (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (h t (X i ω) - ∫ ω', h t (X 0 ω') ∂P))
    (n : ℕ) : Measurable (Y n) := by
  refine DonskerCont.measurable_of_eval fun t => ?_
  have e : (fun ω => Y n ω t) = fun ω =>
      (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (h t (X i ω) - ∫ ω', h t (X 0 ω') ∂P) := by
    funext ω; exact hY n ω t
  rw [e]
  exact (Finset.measurable_sum _ fun i _ => ((hm t).comp (hX i)).sub_const _).const_mul _

/-- The scalar central limit theorem for a continuous linear functional of the sums. -/
theorem DonskerCont.clt_dual (hc : ∀ u, Continuous fun t => h t u) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hm : ∀ t, Measurable (h t)) (hE : ∀ t u, |h t u| ≤ E u)
    (hE2 : MemLp (fun ω => E (X 0 ω)) 2 P) {Y : ℕ → Ω → C(EReal, ℝ)}
    (hY : ∀ n ω t, Y n ω t =
      (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (h t (X i ω) - ∫ ω', h t (X 0 ω') ∂P))
    (L : StrongDual ℝ C(EReal, ℝ)) :
    TendstoInDistribution (fun n ω => L (Y n ω)) atTop id (fun _ => P)
      (gaussianReal 0 (Var[fun ω => L (DonskerCont.phi h hc (X 0 ω)); P]).toNNReal) := by
  have hΦ := DonskerCont.measurable_phi hc hm
  have hLΦ : Measurable fun u => L (DonskerCont.phi h hc u) := L.continuous.measurable.comp hΦ
  set Z : ℕ → Ω → ℝ := fun i ω => L (DonskerCont.phi h hc (X i ω)) with hZ
  have hindZ : iIndepFun Z P := hind.comp (fun _ u => L (DonskerCont.phi h hc u)) fun _ => hLΦ
  have hidZ : ∀ i, IdentDistrib (Z i) (Z 0) P P := fun i => (hid i).comp hLΦ
  have hmem : MemLp (Z 0) 2 P := by
    refine (hE2.const_mul ‖L‖).of_le (hLΦ.comp (hX 0)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    calc |L (DonskerCont.phi h hc (X 0 ω))| ≤ ‖L‖ * ‖DonskerCont.phi h hc (X 0 ω)‖ := by
          rw [← Real.norm_eq_abs]; exact L.le_opNorm _
      _ ≤ ‖L‖ * E (X 0 ω) := mul_le_mul_of_nonneg_left (DonskerCont.norm_phi_le hc hE _)
          (norm_nonneg L)
      _ ≤ |‖L‖ * E (X 0 ω)| := le_abs_self _
  have hmean : ∫ ω, Z 0 ω ∂P = L (∫ ω, DonskerCont.phi h hc (X 0 ω) ∂P) :=
    L.integral_comp_comm (DonskerCont.integrable_phi hc (hX 0) hm hE hE2)
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub (P := P) (X := Z) (Y := id)
    (P' := gaussianReal 0 (Var[Z 0; P]).toNNReal) HasLaw.id hmem hindZ hidZ
  convert hclt using 2 with n
  funext ω
  rw [DonskerCont.Y_eq hc (hX 0) hm hE hE2 hY n ω, map_smul, map_sum, smul_eq_mul]
  simp only [map_sub]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hmean]

omit [IsProbabilityMeasure P] in
/-- `t ↦ h_t` is continuous into `L²(P)`, jointly in the form `(s, t) ↦ E (h_s - h_t)(X₀)²`. -/
theorem DonskerCont.continuous_d (hc : ∀ u, Continuous fun t => h t u) (hX0 : Measurable (X 0))
    (hm : ∀ t, Measurable (h t)) (hE : ∀ t u, |h t u| ≤ E u)
    (hE2 : MemLp (fun ω => E (X 0 ω)) 2 P) :
    Continuous fun p : EReal × EReal => ∫ ω, (h p.1 (X 0 ω) - h p.2 (X 0 ω)) ^ 2 ∂P := by
  refine continuous_of_dominated (bound := fun ω => 4 * E (X 0 ω) ^ 2)
    (fun p => ((((hm p.1).comp hX0).sub ((hm p.2).comp hX0)).pow_const 2).aestronglyMeasurable)
    (fun p => ae_of_all _ fun ω => ?_) (hE2.integrable_sq.const_mul 4)
    (ae_of_all _ fun ω => ((hc (X 0 ω)).comp continuous_fst |>.sub
      ((hc (X 0 ω)).comp continuous_snd)).pow 2)
  rw [Real.norm_eq_abs, abs_pow]
  have h1 := hE p.1 (X 0 ω)
  have h2 := hE p.2 (X 0 ω)
  have h3 : |h p.1 (X 0 ω) - h p.2 (X 0 ω)| ≤ 2 * E (X 0 ω) := by
    have := abs_sub (h p.1 (X 0 ω)) (h p.2 (X 0 ω))
    linarith
  have h4 : 0 ≤ |h p.1 (X 0 ω) - h p.2 (X 0 ω)| := abs_nonneg _
  nlinarith

omit [IsProbabilityMeasure P] in
/-- The class `{h_t}` is pointwise separable. -/
theorem DonskerCont.pointwise_separable (hc : ∀ u, Continuous fun t => h t u)
    (hX0 : Measurable (X 0)) (hm : ∀ t, Measurable (h t)) (hE : ∀ t u, |h t u| ≤ E u)
    (hE2 : MemLp (fun ω => E (X 0 ω)) 2 P) :
    ∃ 𝓖 ⊆ range h, 𝓖.Countable ∧ ∀ f ∈ range h, ∃ g : ℕ → ℝ → ℝ, (∀ m, g m ∈ 𝓖) ∧
      Tendsto (fun m => ∫ ω, (g m (X 0 ω) - f (X 0 ω)) ^ 2 ∂P) atTop (𝓝 0) ∧
      ∀ u, Tendsto (fun m => g m u) atTop (𝓝 (f u)) := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense EReal
  refine ⟨h '' D, image_subset_range _ _, hDc.image _, ?_⟩
  rintro _ ⟨t, rfl⟩
  obtain ⟨s, hsD, hst⟩ := mem_closure_iff_seq_limit.1 (hD.closure_eq ▸ mem_univ t)
  refine ⟨fun m => h (s m), fun m => mem_image_of_mem _ (hsD m), ?_,
    fun u => ((hc u).tendsto t).comp hst⟩
  have hd := ((DonskerCont.continuous_d hc hX0 hm hE hE2).tendsto (t, t)).comp
    (hst.prodMk_nhds tendsto_const_nhds)
  simpa [Function.comp_def] using hd

/-- A finite family of laws on a Polish space is uniformly tight. -/
theorem DonskerCont.exists_isCompact_finite {F : Type*} [MetricSpace F] [CompleteSpace F]
    [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] (ρ : ℕ → Measure F)
    [∀ n, IsProbabilityMeasure (ρ n)] (N : ℕ) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ K : Set F, IsCompact K ∧ ∀ n < N, ρ n Kᶜ ≤ ε := by
  set μ : ℕ → ProbabilityMeasure F := fun n => ⟨ρ n, inferInstance⟩ with hμ
  have hS : IsCompact (μ '' Iio N) := ((finite_Iio N).image μ).isCompact
  have htight := isTightMeasureSet_of_isCompact_closure (hS.isClosed.closure_eq ▸ hS)
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight
  obtain ⟨K, hK, hKμ⟩ := htight ε hε
  exact ⟨K, hK, fun n hn => hKμ (ρ n) ⟨μ n, mem_image_of_mem _ hn, rfl⟩⟩

/-- **Uniform tightness from asymptotic equicontinuity.** -/
theorem DonskerCont.approx (hDon : DonskerVCEquicontinuous) (hc : ∀ u, Continuous fun t => h t u)
    (hm : ∀ t, Measurable (h t)) (hVC : IsVCSubgraph (range h)) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (hEm : Measurable E)
    (hE : ∀ t u, |h t u| ≤ E u) (hE2 : MemLp (fun ω => E (X 0 ω)) 2 P)
    {Y : ℕ → Ω → C(EReal, ℝ)}
    (hY : ∀ n ω t, Y n ω t =
      (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (h t (X i ω) - ∫ ω', h t (X 0 ω') ∂P)) :
    ∀ r : ℝ, 0 < r → ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set C(EReal, ℝ), IsCompact K ∧
      ∀ n, P.map (Y n) (Metric.cthickening r K)ᶜ ≤ ε := by
  intro r hr ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have hYm := DonskerCont.measurable_Y hX hm hY
  -- asymptotic equicontinuity
  obtain ⟨δ, hδ, hev⟩ := hDon (range h) (isVCClass_subgraphLT hVC)
    (by rintro _ ⟨t, rfl⟩; exact hm t) P (P.map (X 0)) X ⟨hX, hind, hid, rfl⟩
    ⟨E, hEm, by rintro _ ⟨t, rfl⟩ u; exact hE t u, hE2⟩
    (DonskerCont.pointwise_separable hc (hX 0) hm hE hE2) r hr (ε / 2) hε2
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  -- a finite cover of `EReal` by `L²`-balls and a subordinate partition of unity
  set d : EReal → EReal → ℝ := fun s t => ∫ ω, (h s (X 0 ω) - h t (X 0 ω)) ^ 2 ∂P with hd
  have hdc := DonskerCont.continuous_d hc (hX 0) hm hE hE2
  set U : EReal → Set EReal := fun t => {s | d s t < δ ^ 2} with hU
  have hUo : ∀ t, IsOpen (U t) := fun t =>
    isOpen_lt (hdc.comp (continuous_id.prodMk continuous_const)) continuous_const
  have hUt : ∀ t, t ∈ U t := fun t => by
    show d t t < δ ^ 2
    simp only [hd, sub_self]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
    positivity
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover U hUo
    (fun s _ => mem_iUnion.2 ⟨s, hUt s⟩)
  obtain ⟨ψ, hψ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : T => U i) (fun i => hUo i) (by
      intro s _
      obtain ⟨i, hi, hs⟩ := mem_iUnion₂.1 (hT (mem_univ s))
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hs⟩)
  -- compact sets for the values at the nodes
  obtain ⟨η₂, -, hη₂0, hη₂⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε2
  have hη₂pos : 0 < η₂ := ENNReal.ofReal_pos.1 hη₂0
  set η₁ : ℝ := η₂ / ((T.card : ℝ) + 1) with hη₁
  have hη₁pos : 0 < η₁ := by positivity
  have hnode : ∀ i : T, ∃ C : Set ℝ, IsCompact C ∧ ∀ n, P.real {ω | Y n ω i ∉ C} ≤ η₁ := by
    intro i
    have hconv := DonskerCont.clt_dual hc hX hind hid hm hE hE2 hY (ContinuousMap.evalCLM ℝ (i : EReal))
    exact exists_isCompact_of_tendstoInDistribution
      (fun n => (ContinuousMap.evalCLM ℝ (i : EReal)).continuous.measurable.comp (hYm n))
      hconv η₁ hη₁pos
  choose C hCc hCP using hnode
  set K : Set C(EReal, ℝ) := (fun c : T → ℝ => ∑ i, c i • (ψ i : C(EReal, ℝ))) ''
    Set.pi univ fun i => C i with hK
  have hKc : IsCompact K :=
    (isCompact_univ_pi fun i => hCc i).image
      (continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const)
  obtain ⟨K₀, hK₀c, hK₀⟩ := DonskerCont.exists_isCompact_finite (fun n => P.map (Y n)) N ε hε
  refine ⟨K ∪ K₀, hKc.union hK₀c, fun n => ?_⟩
  have hmeas : MeasurableSet (Metric.cthickening r (K ∪ K₀))ᶜ :=
    Metric.isClosed_cthickening.isOpen_compl.measurableSet
  rcases lt_or_ge n N with hn | hn
  · refine (measure_mono ?_).trans (hK₀ n hn)
    exact compl_subset_compl.2 (subset_union_right.trans (Metric.self_subset_cthickening _))
  -- the good event
  set Bad : Set Ω := {ω | ∃ f ∈ range h, ∃ g ∈ range h,
    ∫ ω', (f (X 0 ω') - g (X 0 ω')) ^ 2 ∂P < δ ^ 2 ∧ r < |classEmpProc P X n (f - g) ω|} with hBad
  set Nodes : Set Ω := ⋃ i ∈ (Finset.univ : Finset T), {ω | Y n ω i ∉ C i} with hNodes
  have hsub : Y n ⁻¹' (Metric.cthickening r (K ∪ K₀))ᶜ ⊆ Bad ∪ Nodes := by
    intro ω hω
    by_contra hgood
    rw [mem_union, not_or] at hgood
    obtain ⟨hgB, hgN⟩ := hgood
    have hval : ∀ i : T, Y n ω i ∈ C i := fun i => by
      by_contra hi
      exact hgN (mem_iUnion₂.2 ⟨i, Finset.mem_univ _, hi⟩)
    have hosc : ∀ s t, d s t < δ ^ 2 → |Y n ω s - Y n ω t| ≤ r := by
      intro s t hst
      by_contra hlt
      refine hgB ⟨h s, mem_range_self s, h t, mem_range_self t, hst, ?_⟩
      have heq : classEmpProc P X n (h s - h t) ω = Y n ω s - Y n ω t := by
        rw [hY, hY, classEmpProc, ← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.sub_apply]
        rw [integral_sub (DonskerCont.integrable (hX 0) hm hE hE2 s)
          (DonskerCont.integrable (hX 0) hm hE hE2 t)]
        ring
      rw [heq]
      exact not_le.1 hlt
    set g : C(EReal, ℝ) := ∑ i : T, Y n ω (i : EReal) • (ψ i : C(EReal, ℝ)) with hg
    have hgK : g ∈ K := ⟨fun i : T => Y n ω (i : EReal), fun i _ => hval i, rfl⟩
    have hdist : dist (Y n ω) g ≤ r := by
      refine (ContinuousMap.dist_le hr.le).2 fun s => ?_
      have hsum : ∑ i : T, ψ i s = 1 := by
        rw [← finsum_eq_sum_of_fintype]
        exact ψ.sum_eq_one (mem_univ s)
      have hgs : g s = ∑ i : T, Y n ω (i : EReal) * ψ i s := by
        simp [hg, ContinuousMap.coe_sum, Finset.sum_apply]
      have hdiff : Y n ω s - g s = ∑ i : T, ψ i s * (Y n ω s - Y n ω (i : EReal)) := by
        rw [hgs]
        have : Y n ω s = ∑ i : T, ψ i s * Y n ω s := by rw [← Finset.sum_mul, hsum, one_mul]
        conv_lhs => rw [this]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [Real.dist_eq, hdiff]
      calc |∑ i : T, ψ i s * (Y n ω s - Y n ω (i : EReal))|
            ≤ ∑ i : T, |ψ i s * (Y n ω s - Y n ω (i : EReal))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : T, ψ i s * r := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul, abs_of_nonneg (ψ.nonneg i s)]
            by_cases h0 : ψ i s = 0
            · rw [h0, zero_mul, zero_mul]
            · refine mul_le_mul_of_nonneg_left (hosc s i ?_) (ψ.nonneg i s)
              exact hψ i (subset_tsupport _ h0)
        _ = r := by rw [← Finset.sum_mul, hsum, one_mul]
    exact hω (Metric.mem_cthickening_of_dist_le _ _ _ _ (mem_union_left _ hgK) hdist)
  have hNodesP : P Nodes ≤ ε / 2 := by
    have h1 : P.real Nodes ≤ η₂ := by
      calc P.real Nodes ≤ ∑ i ∈ (Finset.univ : Finset T), P.real {ω | Y n ω i ∉ C i} :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _i ∈ (Finset.univ : Finset T), η₁ := Finset.sum_le_sum fun i _ => hCP i n
        _ = (T.card : ℝ) * η₁ := by simp
        _ ≤ η₂ := by
            rw [hη₁, mul_div_assoc']
            rw [div_le_iff₀ (by positivity)]
            nlinarith
    rw [← ofReal_measureReal (measure_ne_top P _)]
    exact (ENNReal.ofReal_le_ofReal h1).trans hη₂.le
  calc P.map (Y n) (Metric.cthickening r (K ∪ K₀))ᶜ
        = P (Y n ⁻¹' (Metric.cthickening r (K ∪ K₀))ᶜ) := Measure.map_apply (hYm n) hmeas
    _ ≤ P (Bad ∪ Nodes) := measure_mono hsub
    _ ≤ P Bad + P Nodes := measure_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (hN n hn) hNodesP
    _ = ε := ENNReal.add_halves ε

end Setting

/-! ### The derivation -/

/-- **`DonskerVCContinuous` from asymptotic equicontinuity.** The literature content of
`DonskerVCContinuous` is `DonskerVCEquicontinuous`; the measurability, pointwise separability
and `L²`-continuity steps, the tightness in `C(EReal, ℝ)`, the identification of the limit as a
centered Gaussian measure and its covariance are proved here. -/
theorem donskerVCContinuous_of_equicontinuous (hDon : DonskerVCEquicontinuous) :
    DonskerVCContinuous := by
  intro h hc hm hVC Ω _ P _ μ X hS henv Y hY
  obtain ⟨hX, hind, hid, -⟩ := hS
  obtain ⟨E, hEm, hE, hE2⟩ := henv
  have hYm := DonskerCont.measurable_Y hX hm hY
  set ρ : ℕ → ProbabilityMeasure C(EReal, ℝ) := fun n => ⟨P.map (Y n), inferInstance⟩ with hρ
  have hT : IsTightMeasureSet
      {((ν : ProbabilityMeasure C(EReal, ℝ)) : Measure C(EReal, ℝ)) | ν ∈ range ρ} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨K, hK, hKρ⟩ := isTightMeasureSet_of_approx (fun n => P.map (Y n))
      (DonskerCont.approx hDon hc hm hVC hX hind hid hEm hE hE2 hY) ε hε
    refine ⟨K, hK, ?_⟩
    rintro _ ⟨ν, ⟨n, rfl⟩, rfl⟩
    exact hKρ n
  set v : StrongDual ℝ C(EReal, ℝ) → ℝ≥0 :=
    fun L => (Var[fun ω => L (DonskerCont.phi h hc (X 0 ω)); P]).toNNReal with hvdef
  set γ : StrongDual ℝ C(EReal, ℝ) → ProbabilityMeasure ℝ :=
    fun L => ⟨gaussianReal 0 (v L), inferInstance⟩ with hγdef
  have hγ : ∀ L : StrongDual ℝ C(EReal, ℝ), Tendsto (fun n => (ρ n).map L) atTop (𝓝 (γ L)) := by
    intro L
    have hc' := (DonskerCont.clt_dual hc hX hind hid hm hE hE2 hY L).tendsto
    have e2 : γ L = ⟨(gaussianReal 0 (v L)).map id, inferInstance⟩ :=
      Subtype.ext (by simp [hγdef])
    rw [e2]
    refine Tendsto.congr (fun n => ?_) hc'
    apply Subtype.ext
    change P.map _ = Measure.map L (P.map (Y n))
    rw [Measure.map_map L.continuous.measurable (hYm n)]
    rfl
  obtain ⟨μ₀, hlim, hmap⟩ := exists_tendsto_of_tight_of_dual ρ hT γ hγ
  have hmap' : ∀ L : StrongDual ℝ C(EReal, ℝ),
      (μ₀ : Measure C(EReal, ℝ)).map L = gaussianReal 0 (v L) := by
    intro L
    have h1 : ((μ₀.map L : ProbabilityMeasure ℝ) : Measure ℝ) = (γ L : Measure ℝ) := by
      rw [hmap L]
    rw [ProbabilityMeasure.toMeasure_map] at h1
    exact h1
  have hG : IsGaussian (μ₀ : Measure C(EReal, ℝ)) :=
    isGaussian_of_map_eq_gaussianReal fun L => ⟨0, v L, hmap' L⟩
  -- second moments of the limit
  have hsq : ∀ L : StrongDual ℝ C(EReal, ℝ),
      ∫ f, L f ^ 2 ∂(μ₀ : Measure C(EReal, ℝ)) = v L := by
    intro L
    have h := integral_map (μ := (μ₀ : Measure C(EReal, ℝ))) (f := fun y : ℝ => y ^ 2)
      L.continuous.measurable.aemeasurable (by fun_prop)
    rw [hmap' L] at h
    rw [← h]
    have hv := variance_id_gaussianReal (μ := 0) (v := v L)
    rw [variance_eq_integral aemeasurable_id] at hv
    simp only [id, integral_id_gaussianReal, sub_zero] at hv
    exact hv
  have hv_eq : ∀ L : StrongDual ℝ C(EReal, ℝ),
      (v L : ℝ) = Var[fun ω => L (DonskerCont.phi h hc (X 0 ω)); P] := fun L =>
    Real.coe_toNNReal _ (variance_nonneg _ _)
  have hmem2 : ∀ L : StrongDual ℝ C(EReal, ℝ), MemLp (fun f => L f) 2 (μ₀ : Measure C(EReal, ℝ)) :=
    fun L => IsGaussian.memLp_dual _ L 2 (by norm_num)
  refine ⟨μ₀, hG, fun t => ?_, fun s t => ?_, ?_⟩
  · have h' := integral_map (μ := (μ₀ : Measure C(EReal, ℝ))) (f := fun y : ℝ => y)
      (ContinuousMap.evalCLM ℝ t).continuous.measurable.aemeasurable aestronglyMeasurable_id
    rw [hmap' _, integral_id_gaussianReal] at h'
    exact h'.symm
  · set a : StrongDual ℝ C(EReal, ℝ) := ContinuousMap.evalCLM ℝ s with ha
    set b : StrongDual ℝ C(EReal, ℝ) := ContinuousMap.evalCLM ℝ t with hb
    have hpt : ∀ f : C(EReal, ℝ), f s * f t = ((a + b) f ^ 2 - a f ^ 2 - b f ^ 2) / 2 := by
      intro f
      simp only [ha, hb, add_apply, ContinuousMap.evalCLM_apply]
      ring
    simp_rw [hpt]
    have i1 : Integrable (fun f => (a + b) f ^ 2) (μ₀ : Measure C(EReal, ℝ)) :=
      (hmem2 (a + b)).integrable_sq
    have i2 : Integrable (fun f => a f ^ 2) (μ₀ : Measure C(EReal, ℝ)) := (hmem2 a).integrable_sq
    have i3 : Integrable (fun f => b f ^ 2) (μ₀ : Measure C(EReal, ℝ)) := (hmem2 b).integrable_sq
    have i12 : Integrable (fun f => (a + b) f ^ 2 - a f ^ 2) (μ₀ : Measure C(EReal, ℝ)) :=
      i1.sub i2
    rw [integral_div, integral_sub i12 i3, integral_sub i1 i2, hsq, hsq, hsq, hv_eq, hv_eq,
      hv_eq]
    have hms := DonskerCont.memLp (hX 0) hm hE hE2 s
    have hmt := DonskerCont.memLp (hX 0) hm hE hE2 t
    have hadd := variance_add hms hmt
    have e1 : (fun ω => (a + b) (DonskerCont.phi h hc (X 0 ω))) =
        (fun ω => h s (X 0 ω)) + fun ω => h t (X 0 ω) := by
      funext ω; rfl
    have e2 : (fun ω => a (DonskerCont.phi h hc (X 0 ω))) = fun ω => h s (X 0 ω) := rfl
    have e3 : (fun ω => b (DonskerCont.phi h hc (X 0 ω))) = fun ω => h t (X 0 ω) := rfl
    rw [e1, e2, e3, hadd]
    ring
  · refine ⟨fun n => (hYm n).aemeasurable, aemeasurable_id, ?_⟩
    have e : (⟨(μ₀ : Measure C(EReal, ℝ)).map id, inferInstance⟩ :
        ProbabilityMeasure C(EReal, ℝ)) = μ₀ := Subtype.ext (by simp)
    convert hlim using 2
    rw [e]

end QuantileProcess.Core
