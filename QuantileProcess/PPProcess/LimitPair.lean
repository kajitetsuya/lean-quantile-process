/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.QuantileL1.BridgeExists
import QuantileProcess.External.TiedDownSheet

/-!
# Pairs of Brownian bridges with a given cross-covariance

The limit of the P–P process is built from two processes `B₁, B₂` on `[0, 1]`. `IsLimitPair C B₁
B₂ P` records what the identification of the limit uses: both processes are centered, have the
covariance `s ∧ t - s t` of a Brownian bridge and continuous paths on `[0, 1]`, finite linear
combinations of their values are Gaussian, and the cross-covariance is
`E B₁(s) B₂(t) = C(s, t) - s t`.

* `isLimitPair_of_sheet`: the marginals `B₁(u) = S(u, 1)`, `B₂(v) = S(1, v)` of a tied-down
  Brownian sheet with intensity a copula `C`.
* `isLimitPair_prod`: two independent Brownian bridges (on a product space), with the product
  copula `C(u, v) = u v`.
-/

namespace QuantileProcess.PPProcess

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
  QuantileProcess.QuantileL1
open scoped ENNReal

/-- Two processes on `[0, 1]` with Brownian-bridge covariances, Gaussian finite linear
combinations, continuous paths, and cross-covariance `C(s, t) - s t`. -/
structure IsLimitPair {Ω : Type*} [MeasurableSpace Ω] (C : ℝ → ℝ → ℝ) (B₁ B₂ : ℝ → Ω → ℝ)
    (P : Measure Ω) : Prop where
  measurable₁ : ∀ t, Measurable (B₁ t)
  measurable₂ : ∀ t, Measurable (B₂ t)
  gaussian : ∀ (k : ℕ) (α β p s : Fin k → ℝ), (∀ j, p j ∈ Icc (0 : ℝ) 1) →
    (∀ j, s j ∈ Icc (0 : ℝ) 1) →
    HasGaussianLaw (fun ω => ∑ j, (α j * B₁ (p j) ω + β j * B₂ (s j) ω)) P
  integral₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∫ ω, B₁ t ω ∂P = 0
  integral₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∫ ω, B₂ t ω ∂P = 0
  mul₁₁ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∫ ω, B₁ s ω * B₁ t ω ∂P = min s t - s * t
  mul₂₂ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∫ ω, B₂ s ω * B₂ t ω ∂P = min s t - s * t
  mul₁₂ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∫ ω, B₁ s ω * B₂ t ω ∂P = C s t - s * t
  continuousOn₁ : ∀ ω, ContinuousOn (fun t => B₁ t ω) (Icc 0 1)
  continuousOn₂ : ∀ ω, ContinuousOn (fun t => B₂ t ω) (Icc 0 1)

/-! ### Copulas -/

theorem unif_real_Iic {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (volume.restrict (Ioo (0 : ℝ) 1)).real (Iic u) = u := by
  rw [measureReal_def, Measure.restrict_apply measurableSet_Iic]
  rcases eq_or_lt_of_le hu.1 with h0 | h0
  · subst h0
    have : Iic (0 : ℝ) ∩ Ioo 0 1 = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_empty_iff_false, iff_false]
      intro h; linarith [h.1, h.2.1]
    simp [this]
  rcases eq_or_lt_of_le hu.2 with h1 | h1
  · subst h1
    have e : Iic (1 : ℝ) ∩ Ioo 0 1 = Ioo 0 1 := inter_eq_right.mpr fun x hx => (hx.2.le : x ≤ 1)
    rw [e, Real.volume_Ioo]; simp
  · have e : Iic u ∩ Ioo 0 1 = Ioc 0 u := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2.1, h1⟩
      · rintro ⟨hx0, hxu⟩; exact ⟨hxu, hx0, hxu.trans_lt h1⟩
    rw [e, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal h0.le]

theorem unif_Ioi_one : volume.restrict (Ioo (0 : ℝ) 1) (Ioi 1) = 0 := by
  rw [Measure.restrict_apply measurableSet_Ioi]
  have : Ioi (1 : ℝ) ∩ Ioo 0 1 = ∅ := by
    ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioo, mem_empty_iff_false, iff_false]
    intro h; linarith [h.1, h.2.2]
  rw [this, measure_empty]

theorem isCopula_apply_one_right {C : ℝ → ℝ → ℝ} (hC : External.IsCopula C) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : C u 1 = u := by
  obtain ⟨κ, hκ, h1, h2, hCκ⟩ := hC
  rw [hCκ]
  have hnull : κ (Prod.snd ⁻¹' Ioi 1) = 0 := by
    rw [← Measure.map_apply measurable_snd measurableSet_Ioi, h2, unif_Ioi_one]
  have hs : κ (Iic u ×ˢ Iic 1) = κ (Prod.fst ⁻¹' Iic u) := by
    refine le_antisymm (measure_mono fun p hp => hp.1) ?_
    calc κ (Prod.fst ⁻¹' Iic u) ≤ κ ((Iic u ×ˢ Iic 1) ∪ (Prod.snd ⁻¹' Ioi 1)) :=
          measure_mono fun p hp => by
            by_cases h : p.2 ≤ 1
            · exact Or.inl ⟨hp, h⟩
            · exact Or.inr (not_le.mp h)
      _ ≤ κ (Iic u ×ˢ Iic 1) + κ (Prod.snd ⁻¹' Ioi 1) := measure_union_le _ _
      _ = κ (Iic u ×ˢ Iic 1) := by rw [hnull, add_zero]
  rw [measureReal_def, hs, ← Measure.map_apply measurable_fst measurableSet_Iic, h1,
    ← measureReal_def, unif_real_Iic hu]

theorem isCopula_apply_one_left {C : ℝ → ℝ → ℝ} (hC : External.IsCopula C) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) : C 1 v = v := by
  obtain ⟨κ, hκ, h1, h2, hCκ⟩ := hC
  rw [hCκ]
  have hnull : κ (Prod.fst ⁻¹' Ioi 1) = 0 := by
    rw [← Measure.map_apply measurable_fst measurableSet_Ioi, h1, unif_Ioi_one]
  have hs : κ (Iic 1 ×ˢ Iic v) = κ (Prod.snd ⁻¹' Iic v) := by
    refine le_antisymm (measure_mono fun p hp => hp.2) ?_
    calc κ (Prod.snd ⁻¹' Iic v) ≤ κ ((Iic 1 ×ˢ Iic v) ∪ (Prod.fst ⁻¹' Ioi 1)) :=
          measure_mono fun p hp => by
            by_cases h : p.1 ≤ 1
            · exact Or.inl ⟨h, hp⟩
            · exact Or.inr (not_le.mp h)
      _ ≤ κ (Iic 1 ×ˢ Iic v) + κ (Prod.fst ⁻¹' Ioi 1) := measure_union_le _ _
      _ = κ (Iic 1 ×ˢ Iic v) := by rw [hnull, add_zero]
  rw [measureReal_def, hs, ← Measure.map_apply measurable_snd measurableSet_Iic, h2,
    ← measureReal_def, unif_real_Iic hv]

/-! ### The marginals of a tied-down Brownian sheet -/

theorem isLimitPair_of_sheet {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {C : ℝ → ℝ → ℝ} (hC : External.IsCopula C) {S : ℝ → ℝ → Ω → ℝ}
    (hS : External.IsTiedDownSheet C S P) :
    IsLimitPair C (fun u => S u 1) (fun v => S 1 v) P := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨fun t => hS.measurable t 1, fun t => hS.measurable 1 t, ?_, fun t ht =>
    hS.integral_eq_zero t ht 1 h1, fun t ht => hS.integral_eq_zero 1 h1 t ht, ?_, ?_, ?_,
    fun ω => ?_, fun ω => ?_⟩
  · intro k α β p s hp hs
    set pt : Fin k ⊕ Fin k → Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 := fun i => Sum.elim
      (fun j => ((⟨p j, hp j⟩ : Icc (0 : ℝ) 1), (⟨1, h1⟩ : Icc (0 : ℝ) 1)))
      (fun j => ((⟨1, h1⟩ : Icc (0 : ℝ) 1), (⟨s j, hs j⟩ : Icc (0 : ℝ) 1))) i
    set c : Fin k ⊕ Fin k → ℝ := Sum.elim α β
    have hY := (hS.gaussian.comp_right pt).smul c
    have := hY.hasGaussianLaw_fun_sum (I := Finset.univ)
    convert this using 2 with ω
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    rfl
  · intro u hu v hv
    rw [hS.integral_mul u hu 1 h1 v hv 1 h1, min_self,
      isCopula_apply_one_right hC ⟨le_min hu.1 hv.1, (min_le_left _ _).trans hu.2⟩,
      isCopula_apply_one_right hC hu, isCopula_apply_one_right hC hv]
  · intro u hu v hv
    rw [hS.integral_mul 1 h1 u hu 1 h1 v hv, min_self,
      isCopula_apply_one_left hC ⟨le_min hu.1 hv.1, (min_le_left _ _).trans hu.2⟩,
      isCopula_apply_one_left hC hu, isCopula_apply_one_left hC hv]
  · intro u hu v hv
    rw [hS.integral_mul u hu 1 h1 1 h1 v hv, min_eq_left hu.2, min_eq_right hv.2,
      isCopula_apply_one_right hC hu, isCopula_apply_one_left hC hv]
  · exact (hS.continuousOn ω).comp (continuous_id.prodMk continuous_const).continuousOn
      fun t ht => ⟨ht, h1⟩
  · exact (hS.continuousOn ω).comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht => ⟨h1, ht⟩

/-! ### Two independent Brownian bridges -/

section Prod

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁}
  {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]

omit [IsProbabilityMeasure P₁] in
theorem integral_prod_comp_fst {f : Ω₁ → ℝ} (hf : Measurable f) :
    ∫ ω, f ω.1 ∂(P₁.prod P₂) = ∫ ω, f ω ∂P₁ := by
  rw [← integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable, Measure.map_fst_prod,
    measure_univ, one_smul]

theorem integral_prod_comp_snd {f : Ω₂ → ℝ} (hf : Measurable f) :
    ∫ ω, f ω.2 ∂(P₁.prod P₂) = ∫ ω, f ω ∂P₂ := by
  rw [← integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable, Measure.map_snd_prod,
    measure_univ, one_smul]

omit [IsProbabilityMeasure P₁] in
theorem hasGaussianLaw_comp_fst {f : Ω₁ → ℝ} (hf : Measurable f) (h : HasGaussianLaw f P₁) :
    HasGaussianLaw (fun ω : Ω₁ × Ω₂ => f ω.1) (P₁.prod P₂) where
  aemeasurable := (hf.comp measurable_fst).aemeasurable
  isGaussian_map := by
    have e : (P₁.prod P₂).map (fun ω : Ω₁ × Ω₂ => f ω.1) = P₁.map f := by
      rw [show (fun ω : Ω₁ × Ω₂ => f ω.1) = f ∘ Prod.fst from rfl, ← Measure.map_map hf
        measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
    rw [e]; exact h.isGaussian_map

theorem hasGaussianLaw_comp_snd {f : Ω₂ → ℝ} (hf : Measurable f) (h : HasGaussianLaw f P₂) :
    HasGaussianLaw (fun ω : Ω₁ × Ω₂ => f ω.2) (P₁.prod P₂) where
  aemeasurable := (hf.comp measurable_snd).aemeasurable
  isGaussian_map := by
    have e : (P₁.prod P₂).map (fun ω : Ω₁ × Ω₂ => f ω.2) = P₂.map f := by
      rw [show (fun ω : Ω₁ × Ω₂ => f ω.2) = f ∘ Prod.snd from rfl, ← Measure.map_map hf
        measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
    rw [e]; exact h.isGaussian_map

theorem hasGaussianLaw_sum_bridge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ → Ω → ℝ} (hB : IsBrownianBridge B P) {k : ℕ} (α p : Fin k → ℝ)
    (hp : ∀ j, p j ∈ Icc (0 : ℝ) 1) :
    HasGaussianLaw (fun ω => ∑ j, α j * B (p j) ω) P := by
  have hY := (hB.gaussian.comp_right fun j : Fin k => (⟨p j, hp j⟩ : Icc (0 : ℝ) 1)).smul α
  simpa using hY.hasGaussianLaw_fun_sum (I := Finset.univ)

/-- Two independent Brownian bridges form a limit pair for the product copula `C(u, v) = u v`. -/
theorem isLimitPair_prod {B₁ : ℝ → Ω₁ → ℝ} {B₂ : ℝ → Ω₂ → ℝ} (h₁ : IsBrownianBridge B₁ P₁)
    (h₂ : IsBrownianBridge B₂ P₂) :
    IsLimitPair (fun u v => u * v) (fun t ω => B₁ t ω.1) (fun t ω => B₂ t ω.2) (P₁.prod P₂) := by
  refine ⟨fun t => (h₁.measurable t).comp measurable_fst,
    fun t => (h₂.measurable t).comp measurable_snd, ?_, fun t ht => ?_, fun t ht => ?_,
    fun s hs t ht => ?_, fun s hs t ht => ?_, fun s hs t ht => ?_, fun ω => h₁.continuousOn ω.1,
    fun ω => h₂.continuousOn ω.2⟩
  · intro k α β p s hp hs
    have m1 : Measurable fun ω => ∑ j, α j * B₁ (p j) ω :=
      Finset.measurable_sum _ fun j _ => measurable_const.mul (h₁.measurable _)
    have m2 : Measurable fun ω => ∑ j, β j * B₂ (s j) ω :=
      Finset.measurable_sum _ fun j _ => measurable_const.mul (h₂.measurable _)
    have g1 := hasGaussianLaw_comp_fst (P₂ := P₂) m1 (hasGaussianLaw_sum_bridge h₁ α p hp)
    have g2 := hasGaussianLaw_comp_snd (P₁ := P₁) m2 (hasGaussianLaw_sum_bridge h₂ β s hs)
    have := iIndepFun.hasGaussianLaw_fun_add g1 g2 (indepFun_prod m1 m2)
    simpa only [Finset.sum_add_distrib] using this
  · rw [integral_prod_comp_fst (h₁.measurable t)]; exact h₁.integral_eq_zero t ht
  · rw [integral_prod_comp_snd (h₂.measurable t)]; exact h₂.integral_eq_zero t ht
  · rw [integral_prod_comp_fst (f := fun ω => B₁ s ω * B₁ t ω) ((h₁.measurable s).mul (h₁.measurable t))]
    exact h₁.integral_mul s hs t ht
  · rw [integral_prod_comp_snd (f := fun ω => B₂ s ω * B₂ t ω) ((h₂.measurable s).mul (h₂.measurable t))]
    exact h₂.integral_mul s hs t ht
  · rw [integral_prod_mul (f := B₁ s) (g := B₂ t), h₁.integral_eq_zero s hs,
      h₂.integral_eq_zero t ht]
    ring

end Prod

end QuantileProcess.PPProcess
