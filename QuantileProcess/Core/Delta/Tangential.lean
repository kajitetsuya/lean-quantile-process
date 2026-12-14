/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.Core.Delta.FunctionalDelta

/-!
# The functional delta method tangentially to a subset

* `HadamardDiffAtTangent ι φ s₀ φ' D₀`: Hadamard differentiability of `φ` at `s₀` tangentially to
  `D₀ ⊆ 𝔻`: the limit direction is required to lie in `D₀`.
* `functionalDeltaMethod_tangent`: the functional delta method (van der Vaart and Wellner 2023,
  *Weak Convergence and Empirical Processes*, 2nd ed., Thm 3.10.4, p. 520; van der Vaart 1998,
  *Asymptotic Statistics*, Thm 20.8, p. 297) for a limit `Z` with `Z ∈ D₀` almost surely.

The proof goes through the closed sets `A_k` (`deltaClosure`), which decrease to a set whose
intersection with `D₀` lies in `φ'⁻¹(F)`, and uses `Z ∈ D₀` almost surely. `D₀` need not be
measurable, and no separability of `𝔻` or of the law of `Z` is assumed.
-/

namespace QuantileProcess.Core

open Set Filter Topology MeasureTheory ProbabilityTheory

section

variable {S 𝔻 𝔼 : Type*} [NormedAddCommGroup 𝔻] [NormedSpace ℝ 𝔻]
  [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼]

/-- `φ : S → 𝔼`, defined on `ι '' S ⊆ 𝔻`, is Hadamard differentiable at `s₀` tangentially to
`D₀ ⊆ 𝔻` with derivative `φ'`: for `t_n > 0`, `t_n → 0`, `h_n → h ∈ D₀` and `s_n ∈ S` with
`ι s_n = ι s₀ + t_n h_n`, `(φ(s_n) - φ(s₀)) / t_n → φ'(h)`. -/
def HadamardDiffAtTangent (ι : S → 𝔻) (φ : S → 𝔼) (s₀ : S) (φ' : 𝔻 →L[ℝ] 𝔼) (D₀ : Set 𝔻) :
    Prop :=
  ∀ (t : ℕ → ℝ) (h : ℕ → 𝔻) (hlim : 𝔻) (s : ℕ → S), (∀ n, 0 < t n) →
    Tendsto t atTop (𝓝 0) → Tendsto h atTop (𝓝 hlim) → hlim ∈ D₀ →
    (∀ n, ι (s n) = ι s₀ + t n • h n) →
    Tendsto (fun n => (t n)⁻¹ • (φ (s n) - φ s₀)) atTop (𝓝 (φ' hlim))

theorem HadamardDiffAt.tangent {ι : S → 𝔻} {φ : S → 𝔼} {s₀ : S} {φ' : 𝔻 →L[ℝ] 𝔼}
    (hφ : HadamardDiffAt ι φ s₀ φ') (D₀ : Set 𝔻) : HadamardDiffAtTangent ι φ s₀ φ' D₀ :=
  fun t h hlim s ht ht0 hh _ hs => hφ t h hlim s ht ht0 hh hs

/-- **Key inclusion**, tangential form: `(⋂_k A_k) ∩ D₀ ⊆ φ'⁻¹(F)` for closed `F`. -/
theorem iInter_deltaClosure_inter_subset {ι : S → 𝔻} {φ : S → 𝔼} {s₀ : S} {φ' : 𝔻 →L[ℝ] 𝔼}
    {D₀ : Set 𝔻} (hφ : HadamardDiffAtTangent ι φ s₀ φ' D₀) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hr_lim : Tendsto r atTop atTop) {F : Set 𝔼} (hF : IsClosed F) :
    (⋂ k, deltaClosure ι φ s₀ r F k) ∩ D₀ ⊆ φ' ⁻¹' F := by
  intro x ⟨hx, hxD⟩
  rw [mem_iInter] at hx
  have hpt : ∀ k : ℕ, ∃ m, k ≤ m ∧ ∃ y, dist x y < 1 / ((k : ℝ) + 1) ∧
      ∃ s, ι s = ι s₀ + (r m)⁻¹ • y ∧ r m • (φ s - φ s₀) ∈ F := by
    intro k
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp (hx k) (1 / ((k : ℝ) + 1))
      (by positivity)
    simp only [mem_iUnion] at hy
    obtain ⟨m, hm, s, hs, hsF⟩ := hy
    exact ⟨m, hm, y, hxy, s, hs, hsF⟩
  choose m hm y hy s hs hsF using hpt
  have hm_lim : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
  have hrm : Tendsto (fun k => r (m k)) atTop atTop := hr_lim.comp hm_lim
  have ht : Tendsto (fun k => (r (m k))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hrm
  have hy_lim : Tendsto y atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [dist_comm]
    exact (hy k).le
  have hlim := hφ (fun k => (r (m k))⁻¹) y x s (fun k => inv_pos.mpr (hr _)) ht hy_lim hxD hs
  simp only [inv_inv] at hlim
  exact hF.mem_of_tendsto hlim (Eventually.of_forall hsF)

end

/-- **Functional delta method, tangential form** (van der Vaart and Wellner 2023, Thm 3.10.4,
p. 520; van der Vaart 1998, Thm 20.8, p. 297), proved. Let `φ` be defined on `ι '' S` and
Hadamard differentiable at `ι s₀` tangentially to `D₀`, with continuous linear derivative `φ'`.
If `r_n > 0`, `r_n → ∞`, `r_n (ι T_n - ι s₀) → Z` in distribution, and `Z ∈ D₀` almost surely,
then `r_n (φ(T_n) - φ(s₀)) → φ'(Z)` in distribution. The spaces are normed with Borel
σ-algebras; no separability, completeness or measurability of `D₀` is needed. -/
theorem functionalDeltaMethod_tangent {S 𝔻 𝔼 : Type*} [NormedAddCommGroup 𝔻] [NormedSpace ℝ 𝔻]
    [MeasurableSpace 𝔻] [BorelSpace 𝔻] [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼]
    [MeasurableSpace 𝔼] [BorelSpace 𝔼] (ι : S → 𝔻) (φ : S → 𝔼) (s₀ : S) (φ' : 𝔻 →L[ℝ] 𝔼)
    (D₀ : Set 𝔻) (hφ : HadamardDiffAtTangent ι φ s₀ φ' D₀)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : ℕ → Ω → S) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hr_lim : Tendsto r atTop atTop)
    (hφT : ∀ n, Measurable fun ω => φ (T n ω))
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (Z : Ω' → 𝔻) (hD₀ : ∀ᵐ ω' ∂P', Z ω' ∈ D₀)
    (hZ : TendstoInDistribution (fun n ω => r n • (ι (T n ω) - ι s₀)) atTop Z
      (fun _ => P) P') :
    TendstoInDistribution (fun n ω => r n • (φ (T n ω) - φ s₀)) atTop (φ' ∘ Z)
      (fun _ => P) P' := by
  set X : ℕ → Ω → 𝔻 := fun n ω => r n • (ι (T n ω) - ι s₀) with hX_def
  set Y : ℕ → Ω → 𝔼 := fun n ω => r n • (φ (T n ω) - φ s₀) with hY_def
  have hYm : ∀ n, Measurable (Y n) := fun n =>
    ((hφT n).sub_const _).const_smul (r n)
  have hZm : AEMeasurable Z P' := hZ.aemeasurable_limit
  have hφZ : AEMeasurable (φ' ∘ Z) P' := φ'.continuous.measurable.comp_aemeasurable hZm
  refine ⟨fun n => (hYm n).aemeasurable, hφZ, ?_⟩
  refine MeasureTheory.tendsto_of_forall_isClosed_limsup_le' fun F hF => ?_
  change limsup (fun n => P.map (Y n) F) atTop ≤ P'.map (φ' ∘ Z) F
  set A := deltaClosure ι φ s₀ r F with hA_def
  have hAc : ∀ k, IsClosed (A k) := fun _ => isClosed_closure
  have key : ∀ k, limsup (fun n => P.map (Y n) F) atTop ≤ P'.map Z (A k) := by
    intro k
    calc limsup (fun n => P.map (Y n) F) atTop
        ≤ limsup (fun n => P.map (X n) (A k)) atTop := by
          refine limsup_le_limsup (eventually_atTop.2 ⟨k, fun n hn => ?_⟩)
          rw [Measure.map_apply (hYm n) hF.measurableSet,
            Measure.map_apply_of_aemeasurable (hZ.forall_aemeasurable n) (hAc k).measurableSet]
          refine measure_mono fun ω hω => subset_closure ?_
          simp only [mem_iUnion]
          refine ⟨n, hn, T n ω, ?_, hω⟩
          rw [inv_smul_smul₀ (hr n).ne', add_sub_cancel]
      _ ≤ P'.map Z (A k) :=
          ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hZ.tendsto (hAc k)
  have hinter : P'.map Z (⋂ k, A k) = ⨅ k, P'.map Z (A k) :=
    (deltaClosure_antitone ι φ s₀ r F).measure_iInter
      (fun k => (hAc k).measurableSet.nullMeasurableSet) ⟨0, measure_ne_top _ _⟩
  calc limsup (fun n => P.map (Y n) F) atTop ≤ ⨅ k, P'.map Z (A k) := le_iInf key
    _ = P'.map Z (⋂ k, A k) := hinter.symm
    _ ≤ P'.map (φ' ∘ Z) F := by
      rw [Measure.map_apply_of_aemeasurable hZm
          (MeasurableSet.iInter fun k => (hAc k).measurableSet),
        Measure.map_apply_of_aemeasurable hφZ hF.measurableSet]
      exact measure_mono_ae (hD₀.mono fun ω hω h1 =>
        iInter_deltaClosure_inter_subset hφ hr hr_lim hF ⟨h1, hω⟩)

/-- Convergence in distribution to a constant implies convergence in probability. -/
theorem tendstoInMeasure_of_tendstoInDistribution_const {E : Type*} [PseudoEMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : ℕ → Ω → E} {Ω' : Type*} [MeasurableSpace Ω']
    (P' : Measure Ω') [IsProbabilityMeasure P'] (c : E)
    (h : TendstoInDistribution X atTop (fun _ : Ω' => c) (fun _ => P) P') :
    TendstoInMeasure P X atTop (fun _ => c) := by
  intro ε hε
  set F : Set E := {x | ε ≤ edist x c} with hFdef
  have hF : IsClosed F := isClosed_le continuous_const (continuous_id.edist continuous_const)
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hF
  have h0 : (P'.map (fun _ : Ω' => c)) F = 0 := by
    rw [Measure.map_apply measurable_const hF.measurableSet]
    convert measure_empty (μ := P')
    ext ω
    simp only [mem_preimage, hFdef, mem_ofPred_eq, edist_self, mem_empty_iff_false, iff_false,
      not_le]
    exact hε
  have hmap : ∀ n, P.map (X n) F = P {ω | ε ≤ edist (X n ω) c} := fun n =>
    Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) hF.measurableSet
  simp only [ProbabilityMeasure.coe_mk, h0, hmap] at hlim
  refine tendsto_order.2 ⟨fun a ha => absurd ha (not_lt_zero), fun a ha => ?_⟩
  exact eventually_lt_of_limsup_lt (hlim.trans_lt ha)

/-- **The delta-method remainder is negligible.** Under the hypotheses of
`functionalDeltaMethod_tangent`, with `𝔻` and `𝔼` second countable and `ι ∘ T_n` measurable,
`r_n (φ(T_n) - φ(s₀)) - φ'(r_n (ι T_n - ι s₀)) → 0` in probability. The proof applies the delta
method to `s ↦ (ι s, φ s)` and the continuous mapping theorem to `(a, b) ↦ b - φ' a`. -/
theorem tendstoInMeasure_delta_remainder {S 𝔻 𝔼 : Type*} [NormedAddCommGroup 𝔻]
    [NormedSpace ℝ 𝔻] [MeasurableSpace 𝔻] [BorelSpace 𝔻] [SecondCountableTopology 𝔻]
    [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼] [MeasurableSpace 𝔼] [BorelSpace 𝔼]
    [SecondCountableTopology 𝔼] (ι : S → 𝔻) (φ : S → 𝔼) (s₀ : S) (φ' : 𝔻 →L[ℝ] 𝔼)
    (D₀ : Set 𝔻) (hφ : HadamardDiffAtTangent ι φ s₀ φ' D₀)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : ℕ → Ω → S) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hr_lim : Tendsto r atTop atTop)
    (hιT : ∀ n, Measurable fun ω => ι (T n ω)) (hφT : ∀ n, Measurable fun ω => φ (T n ω))
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (Z : Ω' → 𝔻) (hD₀ : ∀ᵐ ω' ∂P', Z ω' ∈ D₀)
    (hZ : TendstoInDistribution (fun n ω => r n • (ι (T n ω) - ι s₀)) atTop Z
      (fun _ => P) P') :
    TendstoInMeasure P (fun n ω => r n • (φ (T n ω) - φ s₀) - φ' (r n • (ι (T n ω) - ι s₀)))
      atTop (fun _ => 0) := by
  set Ψ : S → 𝔻 × 𝔼 := fun s => (ι s, φ s) with hΨdef
  set Ψ' : 𝔻 →L[ℝ] 𝔻 × 𝔼 := (ContinuousLinearMap.id ℝ 𝔻).prod φ' with hΨ'def
  have hΨ : HadamardDiffAtTangent ι Ψ s₀ Ψ' D₀ := by
    intro t h hlim s ht ht0 hh hD hs
    have h1 : Tendsto (fun n => (t n)⁻¹ • (ι (s n) - ι s₀)) atTop (𝓝 hlim) :=
      hh.congr fun n => by rw [hs n, add_sub_cancel_left, inv_smul_smul₀ (ht n).ne']
    exact h1.prodMk_nhds (hφ t h hlim s ht ht0 hh hD hs)
  have hd := functionalDeltaMethod_tangent ι Ψ s₀ Ψ' D₀ hΨ P T r hr hr_lim
    (fun n => (hιT n).prodMk (hφT n)) P' Z hD₀ hZ
  have hg : Continuous fun p : 𝔻 × 𝔼 => p.2 - φ' p.1 :=
    continuous_snd.sub (φ'.continuous.comp continuous_fst)
  have hc := (hd.continuous_comp hg).congr (fun _ => ae_of_all _ fun _ => rfl)
    (ae_of_all _ fun ω' => show (Ψ' (Z ω')).2 - φ' (Ψ' (Z ω')).1 = (0 : 𝔼) from sub_self _)
  refine tendstoInMeasure_of_tendstoInDistribution_const P P' 0 ?_
  convert hc using 2 with n
  funext ω
  simp only [Function.comp_apply, hΨdef, Prod.smul_mk, Prod.mk_sub_mk]

end QuantileProcess.Core
