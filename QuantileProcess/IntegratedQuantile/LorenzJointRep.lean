/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.LorenzJoint
import QuantileProcess.IntegratedQuantile.EmpiricalCe

/-!
# The joint limit as `(-Z ∘ Q, -Z(∞))`

For a law `μ` with quantile function `Q`, the map `v ↦ (-v ∘ Q, -v(∞))` is continuous and linear
from `C_e` to `L¹(0, 1) × ℝ`, whether or not `Q` is continuous (`jointRepMap`). It sends the
primitive `J𝔽_n` of the empirical process to the linear part `(n^{-1/2} ∑ ψ_{X_i}, V_n)` of
`(W_n, V_n)` (`jointRepMap_empPrimCe`), for all data, with no sign condition. Hence, if
`J𝔽_n ⇝ ν` in `C_e`, the joint limit of `(W_n, V_n) = (√n (GL_n - GL), √n (X̄_n - E X))` in
`L¹(0, 1) × ℝ` is the image `ν ∘ (jointRepMap μ)⁻¹`, i.e. the law of `(W, V) = (-Z ∘ Q, -Z(∞))`
for any `C_e`-valued `Z` with law `ν`.

* `compQuantileL1 μ : C(EReal, ℝ) →L[ℝ] L¹(0, 1)`, `v ↦ v ∘ Q`.
* `jointRepMap μ : C_e →L[ℝ] L¹(0, 1) × ℝ`, `v ↦ (-v ∘ Q, -v(∞))`.
* `jointRepMap_empPrimCe`: `jointRepMap μ (J𝔽_n) = (n^{-1/2} ∑ ψ_{x_i}, n^{-1/2} ∑ (x_i - E X))`
  under `E|X| < ∞`.
* `lorenz_joint_l1_rep`: under `E X² < ∞`, if `J𝔽_n ⇝ ν` in `C_e`, then `(W_n, V_n)` and its
  linear part converge to `ν ∘ (jointRepMap μ)⁻¹`, which is the Gaussian joint limit of
  `lorenz_joint_l1` (same marginals).
* `lorenz_joint_l1_rep_var`: the same with the limit written as the random element
  `(-Z ∘ Q, -Z(∞))` for any `Z` with law `ν`.
* `lorenz_joint_l1_rep_clt`: with `ν` the Gaussian limit of `J𝔽_n` from `empirical_clt_Ce`.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

/-! ### The map `v ↦ (-v ∘ Q, -v(∞))` -/

section Map

variable {μ : Measure ℝ}

/-- `u ↦ Q(u)` on `(0, 1)` (`0` elsewhere), with values in `EReal`. -/
noncomputable def quantileE (μ : Measure ℝ) (u : ℝ) : EReal :=
  ((quantileOn (cdf μ) u : ℝ) : EReal)

theorem measurable_quantileE (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Measurable (quantileE μ) :=
  measurable_coe_real_ereal.comp (measurable_quantileOn (qGalois_cdf μ))

open Classical in
/-- `v ↦ v ∘ Q` from `C(EReal, ℝ)` to `L¹(0, 1)`, through the image of the uniform law under
`Q` (junk `0` if `Q` is not measurable, which does not happen for a probability measure). -/
noncomputable def compQuantileL1 (μ : Measure ℝ) : C(EReal, ℝ) →L[ℝ] Lp ℝ 1 unifP :=
  if h : Measurable (quantileE μ) then
    (Lp.compMeasurePreservingₗᵢ ℝ (quantileE μ)
      (⟨h, rfl⟩ : MeasurePreserving (quantileE μ) unifP (unifP.map (quantileE μ)))
      ).toContinuousLinearMap.comp (ContinuousMap.toLp 1 (unifP.map (quantileE μ)) ℝ)
  else 0

theorem compQuantileL1_ae [IsProbabilityMeasure μ] (v : C(EReal, ℝ)) :
    compQuantileL1 μ v =ᵐ[unifP] fun u => v (quantileFn (cdf μ) u) := by
  have h := measurable_quantileE μ
  have hmp : MeasurePreserving (quantileE μ) unifP (unifP.map (quantileE μ)) := ⟨h, rfl⟩
  rw [compQuantileL1, dite_eq_left h]
  filter_upwards [Lp.coeFn_compMeasurePreserving
      (ContinuousMap.toLp (E := ℝ) 1 (unifP.map (quantileE μ)) ℝ v) hmp,
    hmp.quasiMeasurePreserving.ae_eq_comp
      (ContinuousMap.coeFn_toLp (E := ℝ) (p := 1) (𝕜 := ℝ) (unifP.map (quantileE μ)) v),
    ae_restrict_mem measurableSet_Ioo] with u h1 h2 hu
  have hq : quantileE μ u = ((quantileFn (cdf μ) u : ℝ) : EReal) := by
    simp only [quantileE, quantileOn, hu, ↓reduceIte]
  exact h1.trans (h2.trans (by rw [Function.comp_apply, hq]))

/-- **The representation map** `v ↦ (-v ∘ Q, -v(∞))`, continuous and linear from `C_e` to
`L¹(0, 1) × ℝ` for every law (no continuity of `Q`, no moment condition). -/
noncomputable def jointRepMap (μ : Measure ℝ) : Ce →L[ℝ] Lp ℝ 1 unifP × ℝ :=
  (-((compQuantileL1 μ).comp Ce.subtypeL)).prod
    (-((ContinuousMap.evalCLM ℝ (⊤ : EReal)).comp Ce.subtypeL))

theorem jointRepMap_fst (v : Ce) :
    (jointRepMap μ v).1 = -compQuantileL1 μ (v : C(EReal, ℝ)) := rfl

theorem jointRepMap_snd (v : Ce) : (jointRepMap μ v).2 = -(v : C(EReal, ℝ)) ⊤ := rfl

theorem jointRepMap_fst_ae [IsProbabilityMeasure μ] (v : Ce) :
    (jointRepMap μ v).1 =ᵐ[unifP] fun u => -(v : C(EReal, ℝ)) (quantileFn (cdf μ) u) := by
  rw [jointRepMap_fst]
  filter_upwards [Lp.coeFn_neg (compQuantileL1 μ (v : C(EReal, ℝ))),
    compQuantileL1_ae (μ := μ) (v : C(EReal, ℝ))] with u h1 h2
  rw [h1, Pi.neg_apply, h2]

end Map

/-! ### `J𝔽_n` is mapped to the linear part -/

section Identity

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- `(h_· (y) - ∫ h_· dμ) ∘ Q = ψ_y` in `L¹(0, 1)`, for every real `y`. -/
theorem compQuantileL1_hC_sub_meanC (hint : Integrable id μ) (y : ℝ) :
    compQuantileL1 μ (hC y - meanC μ) = psiL1 μ y := by
  have hW := condW_of_integrable hint
  rw [psiL1_eq hW]
  refine Lp.ext ?_
  filter_upwards [compQuantileL1_ae (μ := μ) (hC y - meanC μ), (memLp_psiL hW y).coeFn_toLp,
    ae_restrict_mem measurableSet_Ioo] with u h1 h2 hu
  rw [h1, h2, psiL_of_mem hu]
  set q := quantileFn (cdf μ) u
  have hmin : Integrable (fun z : ℝ => min z q) μ := by
    refine (hint.abs.add (integrable_const |q|)).mono'
      (measurable_id.min measurable_const).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    simp only [Real.norm_eq_abs, id, Pi.add_apply]
    rcases le_total z q with h | h
    · rw [min_eq_left h]; linarith [abs_nonneg q]
    · rw [min_eq_right h]; linarith [abs_nonneg z]
  simp only [ContinuousMap.sub_apply, hC_apply, meanC_apply hint, hIdx_coe]
  rw [integral_sub hmin (integrable_const _), integral_const]
  simp only [probReal_univ, one_smul]
  ring

/-- **`J𝔽_n ↦ (n^{-1/2} ∑ ψ_{x_i}, n^{-1/2} ∑ (x_i - E X))`**: for all data (no sign condition)
and a law with `E|X| < ∞`, `jointRepMap μ (J𝔽_n)` is the linear part of `(W_n, V_n)`. -/
theorem jointRepMap_empPrimCe (hint : Integrable id μ) (x : ℕ → ℝ) (n : ℕ) :
    jointRepMap μ (empPrimCe μ x n) =
      (linL1 μ x n, (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (x i - ∫ y, y ∂μ)) := by
  refine Prod.ext ?_ ?_
  · rw [jointRepMap_fst]
    change -compQuantileL1 μ (empPrim μ x n) = _
    rw [empPrim, map_neg, neg_neg, map_smul, map_sum, linL1]
    simp only [compQuantileL1_hC_sub_meanC hint]
  · rw [jointRepMap_snd]
    change -(empPrim μ x n ⊤) = _
    rw [empPrim_top hint, neg_neg]

/-- The sample form of `jointRepMap_empPrimCe`: `jointRepMap μ (J𝔽_n) = (linL1, V_n)`. -/
theorem jointRepMap_empPrimCe_sample {Ω : Type*} (hint : Integrable id μ) (X : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    jointRepMap μ (empPrimCe μ (fun i => X i ω) n) =
      (linL1 μ (fun i => X i ω) n, normSum X (∫ x, x ∂μ) n ω) :=
  jointRepMap_empPrimCe hint _ n

end Identity

/-! ### The joint limit -/

section Limit

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} {X : ℕ → Ω → ℝ}

/-- **The joint limit is `ν ∘ (jointRepMap μ)⁻¹`**, with no sign condition. Under `E X² < ∞`, if
`J𝔽_n ⇝ ν` in `C_e`, then `(W_n, V_n)` and its linear part `(n^{-1/2} ∑ ψ_{X_i}, V_n)` converge in
distribution in `L¹(0, 1) × ℝ` to the Gaussian law `ρ = ν ∘ (jointRepMap μ)⁻¹`, the law of
`(-Z ∘ Q, -Z(∞))` for `Z ∼ ν`; `ρ` has the one-dimensional marginals of `lorenz_joint_l1`, and every
limit law of `(W_n, V_n)` equals `ρ`. -/
theorem lorenz_joint_l1_rep (hX : IIDSample μ P X) (h2 : MemLp id 2 μ) {ν : Measure Ce}
    [IsProbabilityMeasure ν]
    (hν : TendstoInDistribution (fun n ω => empPrimCe μ (fun i => X i ω) n) atTop id
      (fun _ => P) ν) :
    ∃ ρ : Measure (Lp ℝ 1 unifP × ℝ), ∃ _ : IsGaussian ρ, ρ = ν.map (jointRepMap μ) ∧
      TendstoInDistribution (fun n ω => (linL1 μ (fun i => X i ω) n,
        normSum X (∫ x, x ∂μ) n ω)) atTop id (fun _ => P) ρ ∧
      TendstoInDistribution (fun n ω => (iqProcL1 μ (fun i => X i ω) n,
        normSum X (∫ x, x ∂μ) n ω)) atTop id (fun _ => P) ρ ∧
      (∀ (Λ : StrongDual ℝ (Lp ℝ 1 unifP)) (c : ℝ),
        ρ.map (fun p => Λ p.1 + c * p.2) = gaussianReal 0
          (Var[fun y => Λ (psiL1 μ y) + c * (y - ∫ x, x ∂μ); μ]).toNNReal) ∧
      ∀ ρ' : Measure (Lp ℝ 1 unifP × ℝ), ∀ _ : IsProbabilityMeasure ρ',
        TendstoInDistribution (fun n ω => (iqProcL1 μ (fun i => X i ω) n,
          normSum X (∫ x, x ∂μ) n ω)) atTop id (fun _ => P) ρ' → ρ' = ρ := by
  have := hX.isProbabilityMeasure
  have hint : Integrable id μ := h2.integrable one_le_two
  obtain ⟨ρ, hG, hlin, hiq, hmarg⟩ := lorenz_joint_l1 hX h2
  set J := jointRepMap μ with hJdef
  have : IsProbabilityMeasure (ν.map J) :=
    (Measure.isProbabilityMeasure_map_iff J.continuous.measurable.aemeasurable).mpr
      inferInstance
  have hJ : TendstoInDistribution (fun (n : ℕ) ω => J (empPrimCe μ (fun i => X i ω) n)) atTop id
      (fun _ => P) (ν.map J) :=
    tendstoInDistribution_id_of rfl (hν.continuous_comp J.continuous)
  have hlin' : TendstoInDistribution (fun n ω => (linL1 μ (fun i => X i ω) n,
      normSum X (∫ x, x ∂μ) n ω)) atTop id (fun _ => P) (ν.map J) :=
    hJ.congr (fun n => ae_of_all _ fun ω => jointRepMap_empPrimCe_sample hint X n ω)
      (ae_of_all _ fun _ => rfl)
  have e1 := tendsto_nhds_unique hlin.tendsto hlin'.tendsto
  have e : ρ = ν.map J := by simpa [Measure.map_id] using congrArg Subtype.val e1
  refine ⟨ρ, hG, e, hlin, hiq, hmarg, fun ρ' _ h' => ?_⟩
  have e2 := tendsto_nhds_unique h'.tendsto hiq.tendsto
  simpa [Measure.map_id] using congrArg Subtype.val e2

/-- **The joint limit as the random element `(W, V) = (-Z ∘ Q, -Z(∞))`**, with no sign
condition. Under `E X² < ∞`, if `J𝔽_n ⇝ Z` in `C_e` for a `C_e`-valued random element `Z` on
`(Ω', P')`, then `(W_n, V_n) ⇝ jointRepMap μ ∘ Z` in `L¹(0, 1) × ℝ`, and
`jointRepMap μ (Z ω') = (-Z(ω') ∘ Q, -Z(ω')(∞))` (the first coordinate as an element of
`L¹(0, 1)`). -/
theorem lorenz_joint_l1_rep_var (hX : IIDSample μ P X) (h2 : MemLp id 2 μ) {Ω' : Type*}
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → Ce}
    (hν : TendstoInDistribution (fun n ω => empPrimCe μ (fun i => X i ω) n) atTop Z
      (fun _ => P) P') :
    TendstoInDistribution (fun n ω => (iqProcL1 μ (fun i => X i ω) n,
        normSum X (∫ x, x ∂μ) n ω)) atTop (fun ω' => jointRepMap μ (Z ω')) (fun _ => P) P' ∧
      ∀ ω', (jointRepMap μ (Z ω')).1 =ᵐ[unifP]
          (fun u => -(Z ω' : C(EReal, ℝ)) (quantileFn (cdf μ) u)) ∧
        (jointRepMap μ (Z ω')).2 = -(Z ω' : C(EReal, ℝ)) ⊤ := by
  have := hX.isProbabilityMeasure
  have : IsProbabilityMeasure (P'.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hν.aemeasurable_limit).mpr inferInstance
  obtain ⟨ρ, hG, hρ, -, hiq, -, -⟩ :=
    lorenz_joint_l1_rep hX h2 (tendstoInDistribution_id_of rfl hν)
  have hJZ : AEMeasurable (fun ω' => jointRepMap μ (Z ω')) P' :=
    (jointRepMap μ).continuous.measurable.comp_aemeasurable hν.aemeasurable_limit
  refine ⟨⟨hiq.forall_aemeasurable, hJZ, ?_⟩, fun ω' => ⟨jointRepMap_fst_ae (Z ω'), rfl⟩⟩
  have e : (⟨P'.map (fun ω' => jointRepMap μ (Z ω')),
      (Measure.isProbabilityMeasure_map_iff hJZ).mpr inferInstance⟩ :
      ProbabilityMeasure (Lp ℝ 1 unifP × ℝ)) = ⟨ρ.map id, inferInstance⟩ := by
    refine Subtype.ext ?_
    simp only [Measure.map_id, hρ]
    rw [AEMeasurable.map_map_of_aemeasurable
      (jointRepMap μ).continuous.measurable.aemeasurable hν.aemeasurable_limit]
    rfl
  rw [e]
  exact hiq.tendsto

/-- **Joint convergence with the limit `(-Z ∘ Q, -Z(∞))`**, with `ν` the Gaussian limit of
`J𝔽_n` in `C_e` (`empirical_clt_Ce`). Under `E X² < ∞` (no sign condition), `J𝔽_n ⇝ ν` with mean `0`
and covariance `Cov(h_x(X), h_y(X))`, and `(W_n, V_n) ⇝ ν ∘ (jointRepMap μ)⁻¹` in `L¹(0, 1) × ℝ`, a
Gaussian law with the marginals of `lorenz_joint_l1`. -/
theorem lorenz_joint_l1_rep_clt
    (hX : IIDSample μ P X) (h2 : MemLp id 2 μ) :
    ∃ ν : Measure Ce, ∃ _ : IsGaussian ν,
      (∀ x, ∫ f, (f : C(EReal, ℝ)) x ∂ν = 0) ∧
      (∀ x y, ∫ f, (f : C(EReal, ℝ)) x * (f : C(EReal, ℝ)) y ∂ν =
        cov[fun ω => hIdx x (X 0 ω), fun ω => hIdx y (X 0 ω); P]) ∧
      TendstoInDistribution (fun n ω => empPrimCe μ (fun i => X i ω) n) atTop id
        (fun _ => P) ν ∧
      ∃ ρ : Measure (Lp ℝ 1 unifP × ℝ), ∃ _ : IsGaussian ρ, ρ = ν.map (jointRepMap μ) ∧
        TendstoInDistribution (fun n ω => (iqProcL1 μ (fun i => X i ω) n,
          normSum X (∫ x, x ∂μ) n ω)) atTop id (fun _ => P) ρ ∧
        ∀ (Λ : StrongDual ℝ (Lp ℝ 1 unifP)) (c : ℝ),
          ρ.map (fun p => Λ p.1 + c * p.2) = gaussianReal 0
            (Var[fun y => Λ (psiL1 μ y) + c * (y - ∫ x, x ∂μ); μ]).toNNReal := by
  have hm := hX.measurable 0
  have h2P : MemLp (X 0) 2 P := by
    have h : MemLp id 2 (P.map (X 0)) := by rw [hX.map_eq]; exact h2
    exact (memLp_map_measure_iff aestronglyMeasurable_id hm.aemeasurable).mp h
  have hX₀ : Integrable (X 0) P := h2P.integrable one_le_two
  obtain ⟨ν, hGν, hmean, hcov, hconv⟩ := (empirical_clt_Ce hX hX₀).2 h2P
  obtain ⟨ρ, hG, hρ, -, hiq, hmarg, -⟩ := lorenz_joint_l1_rep hX h2 hconv
  exact ⟨ν, hGν, hmean, hcov, hconv, ρ, hG, hρ, hiq, hmarg⟩

end Limit

end QuantileProcess.IntegratedQuantile
