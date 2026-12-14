/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.QuantileL1.Hadamard
import QuantileProcess.Core.Delta.Tangential
import QuantileProcess.Core.Spaces.Defs

/-!
# The quantile map between `L¹` spaces and its Hadamard derivative

Fix a cdf `F` with quantile function `Q`. The quantile map is set up for the delta method.

* `pertDom F`: cdfs `G` with `G = 0` below `α_F`, `G = 1` from `β_F` on, and `G - F ∈ L¹(ℝ)`.
* `pertEmb F G = [G - F] ∈ L¹(ℝ)` and `quantMap F G = [G⁻¹ - Q] ∈ L¹(0, 1)`. Centring at `F`
  replaces the paper's modification (5) of cdfs: both give the same differences
  `G - F` and `G⁻¹ - Q`, and centring does not require `Q ∈ L¹(0, 1)`.
* `lintegral_quantileFn_sub_le`: `∫_0^1 |G⁻¹ - H⁻¹| ≤ ∫ |G - H|` for cdfs `G`, `H` (in fact an
  equality, not needed here).
* `derivMap hF hQ hq : L¹(ℝ) →L L¹(0, 1)`, `h ↦ -(h ∘ Q) q`, of norm at most one (Lemma 2.1).
* `hadamardDiffAtTangent_quantMap`: Theorem 2.1 in the form used by the delta method:
  Hadamard differentiability at `F` tangentially to `tangentL1 F`, the classes of `T_F`.
-/

namespace QuantileProcess.QuantileL1

open Set Filter Topology MeasureTheory QuantileProcess.Core
open scoped ENNReal

variable {F G H q : ℝ → ℝ}

/-! ### The `L¹` distance between quantile functions -/

/-- `|G⁻¹(u) - H⁻¹(u)| = ∫ |1(u ≤ G(x)) - 1(u ≤ H(x))| dx` for `u ∈ (0, 1)`. -/
theorem ofReal_abs_quantileFn_sub (hG : IsCDF G) (hH : IsCDF H) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ENNReal.ofReal |quantileFn G u - quantileFn H u| =
      ∫⁻ x, ‖(if u ≤ G x then (1 : ℝ) else 0) - (if u ≤ H x then 1 else 0)‖ₑ := by
  set a := quantileFn G u
  set b := quantileFn H u
  have hpt : ∀ x, ‖(if u ≤ G x then (1 : ℝ) else 0) - (if u ≤ H x then 1 else 0)‖ₑ =
      (Ico (min a b) (max a b)).indicator 1 x := by
    intro x
    have e1 : u ≤ G x ↔ a ≤ x := hG.le_apply_iff_quantileFn_le hu
    have e2 : u ≤ H x ↔ b ≤ x := hH.le_apply_iff_quantileFn_le hu
    simp only [e1, e2]
    by_cases h1 : a ≤ x <;> by_cases h2 : b ≤ x
    · have : x ∉ Ico (min a b) (max a b) := fun h => absurd h.2 (not_lt.mpr (max_le h1 h2))
      simp [h1, h2, this]
    · have : x ∈ Ico (min a b) (max a b) :=
        ⟨(min_le_left _ _).trans h1, lt_max_of_lt_right (not_le.mp h2)⟩
      simp [h1, h2, this]
    · have : x ∈ Ico (min a b) (max a b) :=
        ⟨(min_le_right _ _).trans h2, lt_max_of_lt_left (not_le.mp h1)⟩
      simp [h1, h2, this]
    · have : x ∉ Ico (min a b) (max a b) := fun h =>
        absurd h.1 (not_le.mpr (lt_min (not_le.mp h1) (not_le.mp h2)))
      simp [h1, h2, this]
  rw [lintegral_congr hpt, lintegral_indicator_one measurableSet_Ico, Real.volume_Ico,
    max_sub_min_eq_abs, abs_sub_comm]

/-- `∫_0^1 |G⁻¹ - H⁻¹| ≤ ∫ |G - H|` for cdfs `G` and `H`. -/
theorem lintegral_quantileFn_sub_le (hG : IsCDF G) (hH : IsCDF H) :
    ∫⁻ u in Ioo 0 1, ‖quantileFn G u - quantileFn H u‖ₑ ≤ ∫⁻ x, ‖G x - H x‖ₑ := by
  have hjoint : Measurable (Function.uncurry fun u x =>
      ‖(if u ≤ G x then (1 : ℝ) else 0) - (if u ≤ H x then 1 else 0)‖ₑ) := by
    refine Measurable.enorm (Measurable.sub ?_ ?_) <;>
      refine Measurable.ite (measurableSet_le measurable_fst ?_) measurable_const measurable_const
    · exact hG.measurable.comp measurable_snd
    · exact hH.measurable.comp measurable_snd
  calc ∫⁻ u in Ioo 0 1, ‖quantileFn G u - quantileFn H u‖ₑ
      = ∫⁻ u in Ioo 0 1, ∫⁻ x,
          ‖(if u ≤ G x then (1 : ℝ) else 0) - (if u ≤ H x then 1 else 0)‖ₑ := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
        rw [Real.enorm_eq_ofReal_abs, ofReal_abs_quantileFn_sub hG hH hu]
    _ = ∫⁻ x, ∫⁻ u in Ioo 0 1,
          ‖(if u ≤ G x then (1 : ℝ) else 0) - (if u ≤ H x then 1 else 0)‖ₑ :=
        lintegral_lintegral_swap hjoint.aemeasurable
    _ ≤ ∫⁻ x, ‖G x - H x‖ₑ := lintegral_mono fun x => by
        rw [Real.enorm_eq_ofReal_abs]
        exact lintegral_Ioo_ite_sub_le (G x) (H x)

/-! ### Support endpoints -/

/-! ### The domain and the two embeddings -/

/-- The domain of the quantile map at `F`: cdfs `G` with `G = 0` below `α_F`, `G = 1` from
`β_F` on, and `G - F ∈ L¹(ℝ)`. -/
def pertDom (F : ℝ → ℝ) : Set (ℝ → ℝ) :=
  {G | IsCDF G ∧ (∀ x : ℝ, (x : EReal) < lowerEnd F → G x = 0) ∧
    (∀ x : ℝ, upperEnd F ≤ (x : EReal) → G x = 1) ∧ Integrable fun x => G x - F x}

theorem self_mem_pertDom (hF : IsCDF F) : F ∈ pertDom F :=
  ⟨hF, fun _ hx => hF.eq_zero_of_lt_lowerEnd hx, fun _ hx => hF.eq_one_of_upperEnd_le hx,
    by simp only [sub_self]; exact integrable_zero _ _ _⟩

/-- `G ↦ [G - F] ∈ L¹(ℝ)`. -/
noncomputable def pertEmb (F : ℝ → ℝ) (G : pertDom F) : L1Real :=
  G.2.2.2.2.toL1 _

theorem integrableOn_quantileFn_sub (hF : IsCDF F) (G : pertDom F) :
    Integrable (fun u => quantileFn G u - quantileFn F u) unifP := by
  refine ⟨((G.2.1.measurable_quantileFn.sub hF.measurable_quantileFn)).aestronglyMeasurable, ?_⟩
  exact (lintegral_quantileFn_sub_le G.2.1 hF).trans_lt G.2.2.2.2.2

open Classical in
/-- `G ↦ [G⁻¹ - Q] ∈ L¹(0, 1)` (junk `0` unless `F` is a cdf). -/
noncomputable def quantMap (F : ℝ → ℝ) (G : pertDom F) : L1Unit :=
  if hF : IsCDF F then (integrableOn_quantileFn_sub hF G).toL1 _ else 0

theorem quantMap_eq (hF : IsCDF F) (G : pertDom F) :
    quantMap F G = (integrableOn_quantileFn_sub hF G).toL1 _ := by
  rw [quantMap, dite_eq_left hF]

theorem pertEmb_self (hF : IsCDF F) : pertEmb F ⟨F, self_mem_pertDom hF⟩ = 0 := by
  have h0 : Integrable (0 : ℝ → ℝ) volume := integrable_zero ℝ ℝ volume
  have := (Integrable.toL1_eq_toL1_iff (fun x => F x - F x) 0 (self_mem_pertDom hF).2.2.2 h0).mpr
    (ae_of_all _ fun x => sub_self (F x))
  rw [Integrable.toL1_zero] at this
  exact this

theorem quantMap_self (hF : IsCDF F) : quantMap F ⟨F, self_mem_pertDom hF⟩ = 0 := by
  have h0 : Integrable (0 : ℝ → ℝ) unifP := integrable_zero ℝ ℝ unifP
  have := (Integrable.toL1_eq_toL1_iff (fun u => quantileFn F u - quantileFn F u) 0
    (integrableOn_quantileFn_sub hF ⟨F, self_mem_pertDom hF⟩) h0).mpr
    (ae_of_all _ fun u => sub_self _)
  rw [Integrable.toL1_zero] at this
  rw [quantMap_eq hF]
  exact this

/-- The quantile map is `1`-Lipschitz from `L¹(ℝ)` into `L¹(0, 1)`. -/
theorem edist_quantMap_le (hF : IsCDF F) (G H : pertDom F) :
    edist (quantMap F G) (quantMap F H) ≤ edist (pertEmb F G) (pertEmb F H) := by
  rw [quantMap_eq hF, quantMap_eq hF, pertEmb, pertEmb, Integrable.edist_toL1_toL1,
    Integrable.edist_toL1_toL1]
  simp_rw [edist_eq_enorm_sub]
  calc ∫⁻ u in Ioo 0 1, ‖quantileFn G u - quantileFn F u - (quantileFn H u - quantileFn F u)‖ₑ
      = ∫⁻ u in Ioo 0 1, ‖quantileFn G u - quantileFn H u‖ₑ := by
        congr 1; funext u; congr 1; ring
    _ ≤ ∫⁻ x, ‖G.1 x - H.1 x‖ₑ := lintegral_quantileFn_sub_le G.2.1 H.2.1
    _ = ∫⁻ x, ‖G.1 x - F x - (H.1 x - F x)‖ₑ := by congr 1; funext x; congr 1; ring

/-! ### The derivative -/

section Deriv

variable (hF : IsCDF F) (hQ : LocallyAbsCont (quantileFn F))
  (hq : IsQuantileDensity (quantileFn F) q)

include hF hQ hq in
/-- `∫_0^1 |h(Q(u)) q(u)| du ≤ ∫ |h|`, display (7). -/
theorem lintegral_enorm_comp_mul_le {h : ℝ → ℝ} (hh : Measurable h) :
    ∫⁻ u in Ioo 0 1, ‖h (quantileFn F u) * q u‖ₑ ≤ ∫⁻ x, ‖h x‖ₑ := by
  rw [lintegral_congr_ae (enorm_comp_quantileFn_mul_density_ae hF hq),
    lintegral_comp_quantileFn_mul_density hF hQ hq hh]
  exact setLIntegral_le_lintegral _ _

include hF hQ hq in
/-- If `h₁ = h₂` almost everywhere, then `(h₁ ∘ Q) q = (h₂ ∘ Q) q` almost everywhere on
`(0, 1)`. -/
theorem comp_mul_ae_eq {h₁ h₂ : ℝ → ℝ} (hm₁ : Measurable h₁) (hm₂ : Measurable h₂)
    (h : h₁ =ᵐ[volume] h₂) :
    (fun u => h₁ (quantileFn F u) * q u) =ᵐ[unifP] fun u => h₂ (quantileFn F u) * q u := by
  have hz : ∫⁻ u in Ioo 0 1, ‖(fun x => h₁ x - h₂ x) (quantileFn F u) * q u‖ₑ = 0 := by
    refine le_antisymm ((lintegral_enorm_comp_mul_le hF hQ hq (hm₁.sub hm₂)).trans
      (le_of_eq ?_)) (zero_le)
    rw [lintegral_eq_zero_iff (hm₁.sub hm₂).enorm]
    filter_upwards [h] with x hx
    simp [hx]
  have hm : AEMeasurable (fun u => ‖(fun x => h₁ x - h₂ x) (quantileFn F u) * q u‖ₑ) unifP :=
    ((((hm₁.sub hm₂).comp hF.measurable_quantileFn).aemeasurable).mul
      hq.aestronglyMeasurable.aemeasurable).enorm
  filter_upwards [(lintegral_eq_zero_iff' hm).mp hz] with u hu
  have := enorm_eq_zero.mp hu
  simp only [sub_mul] at this
  exact sub_eq_zero.mp this

include hF hQ hq in
theorem integrable_derivFun (z : L1Real) :
    Integrable (fun u => -((z : ℝ → ℝ) (quantileFn F u) * q u)) unifP :=
  (integrableOn_comp_quantileFn_mul_density hF hQ hq (Lp.stronglyMeasurable z).measurable
    (L1.integrable_coeFn z)).1.neg

/-- The Hadamard derivative `h ↦ -(h ∘ Q) q`, a continuous linear map `L¹(ℝ) → L¹(0, 1)` of
norm at most one (Lemma 2.1). -/
noncomputable def derivMap : L1Real →L[ℝ] L1Unit :=
  LinearMap.mkContinuous
    { toFun := fun z => (integrable_derivFun hF hQ hq z).toL1 _
      map_add' := fun z w => by
        rw [← Integrable.toL1_add, Integrable.toL1_eq_toL1_iff]
        have hzw := comp_mul_ae_eq hF hQ hq (Lp.stronglyMeasurable (z + w)).measurable
          ((Lp.stronglyMeasurable z).measurable.add (Lp.stronglyMeasurable w).measurable)
          (Lp.coeFn_add z w)
        filter_upwards [hzw] with u hu
        simp only [Pi.add_apply] at hu ⊢
        rw [hu]; ring
      map_smul' := fun c z => by
        rw [RingHom.id_apply, ← Integrable.toL1_smul', Integrable.toL1_eq_toL1_iff]
        have hcz := comp_mul_ae_eq hF hQ hq (Lp.stronglyMeasurable (c • z)).measurable
          ((Lp.stronglyMeasurable z).measurable.const_smul c) (Lp.coeFn_smul c z)
        filter_upwards [hcz] with u hu
        simp only [Pi.smul_apply, smul_eq_mul] at hu ⊢
        rw [hu]; ring }
    1 fun z => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      rw [Integrable.norm_toL1_eq_lintegral_enorm, L1.norm_def]
      refine ENNReal.toReal_mono (L1.integrable_coeFn z).2.ne ?_
      simp only [enorm_neg]
      exact lintegral_enorm_comp_mul_le hF hQ hq (Lp.stronglyMeasurable z).measurable

theorem derivMap_apply (z : L1Real) :
    derivMap hF hQ hq z = (integrable_derivFun hF hQ hq z).toL1 _ := rfl

end Deriv

/-! ### Hadamard differentiability tangentially to `T_F` -/

/-- The classes in `L¹(ℝ)` of the tangent set `T_F`. -/
def tangentL1 (F : ℝ → ℝ) : Set L1Real :=
  {z | ∃ h : ℝ → ℝ, ∃ hT : h ∈ tangentSet F, z = hT.1.toL1 h}

/-- **Theorem 2.1**, delta-method form: the quantile map is Hadamard differentiable at `F`
tangentially to `T_F`, with derivative `h ↦ -(h ∘ Q) q`. -/
theorem hadamardDiffAtTangent_quantMap (hF : IsCDF F) (hQ : LocallyAbsCont (quantileFn F))
    (hq : IsQuantileDensity (quantileFn F) q) :
    HadamardDiffAtTangent (pertEmb F) (quantMap F) ⟨F, self_mem_pertDom hF⟩
      (derivMap hF hQ hq) (tangentL1 F) := by
  intro t z zlim s ht ht0 hz hzlim hs
  obtain ⟨h₀, hT, rfl⟩ := hzlim
  -- the perturbations `k_n = (G_n - F) / t_n`
  set k : ℕ → ℝ → ℝ := fun n x => (t n)⁻¹ * ((s n).1 x - F x) with hkdef
  have hkm : ∀ n, Measurable (k n) := fun n =>
    measurable_const.mul ((s n).2.1.measurable.sub hF.measurable)
  have hki : ∀ n, Integrable (k n) := fun n => ((s n).2.2.2.2).const_mul _
  have hGk : ∀ n, (fun x => F x + t n * k n x) = (s n).1 := fun n => by
    funext x
    simp only [hkdef]
    field_simp [(ht n).ne']
    ring
  -- `k_n = z_n` almost everywhere
  have hkz : ∀ n, k n =ᵐ[volume] (z n : ℝ → ℝ) := by
    intro n
    have h1 := hs n
    rw [pertEmb_self hF, zero_add, pertEmb] at h1
    have h2 : (s n).2.2.2.2.toL1 (fun x => (s n).1 x - F x) =ᵐ[volume] (t n • z n : L1Real) := by
      rw [h1]
    filter_upwards [h2, Integrable.coeFn_toL1 (s n).2.2.2.2, Lp.coeFn_smul (t n) (z n)]
      with x hx1 hx2 hx3
    have e : (s n).1 x - F x = t n * z n x := by
      have := hx2.symm.trans (hx1.trans hx3)
      simpa using this
    show (t n)⁻¹ * ((s n).1 x - F x) = z n x
    rw [e]
    field_simp [(ht n).ne']
  have hconv : Tendsto (fun n => ∫⁻ x, ‖k n x - h₀ x‖ₑ) atTop (𝓝 0) := by
    have he := (tendsto_iff_edist_tendsto_0.mp hz)
    refine he.congr fun n => ?_
    rw [Lp.edist_def, eLpNorm_one_eq_lintegral_enorm ((Lp.aestronglyMeasurable _).sub
      (Lp.aestronglyMeasurable _))]
    refine lintegral_congr_ae ?_
    filter_upwards [hkz n, Integrable.coeFn_toL1 hT.1] with x h1 h3
    rw [Pi.sub_apply, h3, ← h1]
  have hthm := tendsto_lintegral_quantile_perturbation hF hQ hq hT
    (tendsto_nhdsWithin_iff.mpr ⟨ht0, Eventually.of_forall ht⟩) hkm hki hconv
    (fun n => by rw [hGk n]; exact (s n).2.1)
    (fun n x hx => by rw [show F x + t n * k n x = (s n).1 x from congrFun (hGk n) x];
                      exact (s n).2.2.1 x hx)
    (fun n x hx => by rw [show F x + t n * k n x = (s n).1 x from congrFun (hGk n) x];
                      exact (s n).2.2.2.1 x hx)
  simp only [hGk] at hthm
  -- convert to convergence in `L¹(0, 1)`
  rw [quantMap_self hF, tendsto_iff_edist_tendsto_0]
  have hh₀m : Measurable h₀ := measurable_of_mem_tangentSet hF hT
  refine hthm.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [sub_zero, quantMap_eq hF, derivMap_apply, ← Integrable.toL1_smul,
    Integrable.edist_toL1_toL1]
  refine lintegral_congr_ae ?_
  filter_upwards [comp_mul_ae_eq hF hQ hq (Lp.stronglyMeasurable _).measurable hh₀m
    (Integrable.coeFn_toL1 hT.1)] with u hu
  rw [edist_eq_enorm_sub, hu, smul_eq_mul, sub_neg_eq_add]

end QuantileProcess.QuantileL1
