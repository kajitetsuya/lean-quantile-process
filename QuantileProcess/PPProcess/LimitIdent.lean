/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.PPProcess.LimitModel
import QuantileProcess.PPProcess.IntroClaims

/-!
# Identification of the limit with `a B₁ ∘ R - r B₂`

Let `(B₁, B₂)` be a limit pair with cross-covariance given by a copula `C`
(`IsLimitPair C B₁ B₂ P'`), let `π` be a law on `ℝ²` with marginals `μX, μY` and copula `C`, and
let `a ∈ ℝ`. Put `Z = a B₁ ∘ R - r B₂` (`limitL1`), an `L¹(0, 1)`-valued random element.

`charFunDual_limitL1`: for every `L ∈ L¹(0, 1)*`, `E e^{i L(Z)} = e^{-σ²/2}` with
`σ² = E_π L(ψ^a)²`; and `E_π L(ψ^a) = 0` (`integral_dual_psiAL_eq_zero`).

The proof approximates `Z` by `Z_k = ∑_j (a B₁(R(t_j)) 1_{cell j} - B₂(s_j) r 1_{cell j})`
(`limitK`), with the tags of `psiK`.

* `Z_k → Z` in `L¹` for every path, by uniform continuity of the paths on `[0, 1]`.
* `L(Z_k)` is a finite linear combination of values of `B₁, B₂`, so it is centered Gaussian. Its
  variance equals `E_π L(ψ_k^a)²` term by term (`LimitModel`); the `B₂` terms with a nonzero
  coefficient have good tags (`wcellU_eq_zero_of_bad`).
* `ψ_k^a → ψ^a` uniformly (`norm_psiAL_sub_psiK_le`), so `E_π L(ψ_k^a)² → E_π L(ψ^a)²`.
-/

namespace QuantileProcess.PPProcess

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
  QuantileProcess.QuantileL1 Complex
open scoped ENNReal

variable {μX μY : Measure ℝ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
  (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1)

/-! ### Increments of `R` across the cells -/

include hR in
theorem eventually_increment_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, 0 < k ∧ ∀ j : Fin k,
      ppCurve μX μY ((((j : ℕ) : ℝ) + 1) / k) - ppCurve μX μY (((j : ℕ) : ℝ) / k) ≤ ε := by
  have hRu := isCompact_Icc.uniformContinuousOn_of_continuous (continuousOn_ppCurve_of_ac hR)
  rw [Metric.uniformContinuousOn_iff] at hRu
  obtain ⟨δ, hδ, hδR⟩ := hRu ε hε
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hδ
  filter_upwards [eventually_ge_atTop (K + 1)] with k hk
  have hk0 : 0 < k := by omega
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
  refine ⟨hk0, fun j => ?_⟩
  have hj : ((j : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast j.2
  have h0 : ((j : ℕ) : ℝ) / k ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hk'.le, (div_le_one hk').mpr (by linarith)⟩
  have h1 : ((((j : ℕ) : ℝ) + 1) / k) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by positivity) hk'.le, (div_le_one hk').mpr hj⟩
  have hd : dist ((((j : ℕ) : ℝ) + 1) / k) (((j : ℕ) : ℝ) / k) < δ := by
    rw [Real.dist_eq, ← sub_div, add_sub_cancel_left, abs_of_pos (by positivity)]
    calc 1 / (k : ℝ) ≤ 1 / ((K : ℝ) + 1) := by
          gcongr; exact_mod_cast hk
      _ < δ := hK
  have := hδR _ h1 _ h0 hd
  rw [Real.dist_eq] at this
  exact (le_abs_self _).trans this.le

/-! ### The limit and its step approximations -/

section Limit

variable {Ω' : Type*} [MeasurableSpace Ω'] {B₁ B₂ : ℝ → Ω' → ℝ}
  (hc₁ : ∀ ω, ContinuousOn (fun t => B₁ t ω) (Icc 0 1))
  (hc₂ : ∀ ω, ContinuousOn (fun t => B₂ t ω) (Icc 0 1))

variable (μX μY) in
include hc₁ hc₂ in
theorem memLp_limitFn (a : ℝ) (ω : Ω') :
    MemLp (fun u => a * B₁ (ppCurve μX μY u) ω - deriv (ppCurve μX μY) u * B₂ u ω) 1 unifP :=
  memLp_one_iff_integrable.mpr (integrableOn_limitPath μX μY
    (b₁ := fun t => a * B₁ t ω) ((hc₁ ω).const_smul a) (hc₂ ω))

variable (μX μY) in
/-- The limit `a B₁ ∘ R - r B₂` as an `L¹(0, 1)`-valued random element. -/
noncomputable def limitL1 (a : ℝ) (ω : Ω') : L1Unit := (memLp_limitFn μX μY hc₁ hc₂ a ω).toLp _

variable (B₁ B₂) in
/-- The step approximation `Z_k = ∑_j (a B₁(R(t_j)) 1_{cell j} - B₂(s_j) r 1_{cell j})`. -/
noncomputable def limitK (a : ℝ) (k : ℕ) (ω : Ω') : L1Unit :=
  ∑ j : Fin k, ((a * B₁ (ppCurve μX μY (tagB k j)) ω) • cellU k j -
    B₂ (tagY μX μY k j) ω • wcellU hR k j)

theorem measurable_limitK (hm₁ : ∀ t, Measurable (B₁ t)) (hm₂ : ∀ t, Measurable (B₂ t))
    (a : ℝ) (k : ℕ) : Measurable (limitK hR B₁ B₂ a k) := by
  unfold limitK
  exact Finset.measurable_sum _ fun j _ =>
    ((measurable_const.mul (hm₁ _)).smul_const _).sub ((hm₂ _).smul_const _)

include hc₁ hc₂ in
/-- `Z_k → Z` in `L¹(0, 1)` for every path. -/
theorem tendsto_limitK (a : ℝ) (ω : Ω') :
    Tendsto (fun k => limitK hR B₁ B₂ a k ω) atTop (𝓝 (limitL1 μX μY hc₁ hc₂ a ω)) := by
  set R := ppCurve μX μY with hRdef
  set r := deriv R
  have hRc := continuousOn_ppCurve_of_ac hR
  have hf₁ : ContinuousOn (fun u => B₁ (R u) ω) (Icc 0 1) :=
    (hc₁ ω).comp hRc fun u _ => ppCurve_mem_Icc μX μY u
  have hu₁ := isCompact_Icc.uniformContinuousOn_of_continuous hf₁
  have hu₂ := isCompact_Icc.uniformContinuousOn_of_continuous (hc₂ ω)
  rw [Metric.uniformContinuousOn_iff] at hu₁ hu₂
  have hr0 : ∀ u, 0 ≤ r u := fun u => deriv_ppCurve_nonneg u
  have hrint : Integrable r unifP := integrableOn_deriv_ppCurve hR
  have hrI : ∫ u, r u ∂unifP ≤ 1 := by
    have h := hR.integral_deriv_eq_sub
    rw [intervalIntegral.integral_of_le zero_le_one] at h
    show ∫ u in Ioo 0 1, r u ≤ 1
    rw [← integral_Ioc_eq_integral_Ioo, h]
    have := ppCurve_mem_Icc μX μY 1; have := ppCurve_mem_Icc μX μY 0
    simp only [mem_Icc] at *; linarith
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  set η := ε / (2 * (|a| + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨δ₁, hδ₁, h₁⟩ := hu₁ η hη0
  obtain ⟨δ₂, hδ₂, h₂⟩ := hu₂ η hη0
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt (lt_min hδ₁ hδ₂)
  refine ⟨K + 1, fun k hk => ?_⟩
  have hk0 : 0 < k := by omega
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
  have hkδ : 1 / (k : ℝ) < min δ₁ δ₂ :=
    lt_of_le_of_lt (by gcongr; exact_mod_cast hk) hK
  set c : Fin k → ℝ := fun j => a * B₁ (R (tagB k j)) ω
  set d : Fin k → ℝ := fun j => B₂ (tagY μX μY k j) ω
  have hK' : limitK hR B₁ B₂ a k ω = ∑ j : Fin k, (c j • cellU k j - d j • wcellU hR k j) := rfl
  -- the pointwise bound
  have hpt : ∀ᵐ u ∂unifP, ‖((limitK hR B₁ B₂ a k ω - limitL1 μX μY hc₁ hc₂ a ω : L1Unit) : ℝ → ℝ) u‖ ≤
      |a| * η + r u * η := by
    filter_upwards [Lp.coeFn_sub (limitK hR B₁ B₂ a k ω) (limitL1 μX μY hc₁ hc₂ a ω),
      hK' ▸ coeFn_step hR k c d, MemLp.coeFn_toLp (memLp_limitFn μX μY hc₁ hc₂ a ω),
      ae_restrict_mem measurableSet_Ioo] with u e1 e2 e3 hu
    have hu' : u ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hu
    set j0 := cellIdx hk0 u hu'
    have hmem := cell_subset_Icc k j0 (mem_cell_cellIdx hk0 hu')
    have hB := Ioo_subset_Icc_self (tagB_mem (j := (j0 : ℕ)) hk0)
    have hY := Ioo_subset_Icc_self (tagY_mem (μX := μX) (μY := μY) (j := (j0 : ℕ)) hk0)
    have hdist : ∀ v ∈ Icc (((j0 : ℕ) : ℝ) / k) ((((j0 : ℕ) : ℝ) + 1) / k),
        dist u v < min δ₁ δ₂ := fun v hv => by
      rw [Real.dist_eq]
      refine lt_of_le_of_lt ?_ hkδ
      rw [abs_le]
      have e : (((j0 : ℕ) : ℝ) + 1) / k - ((j0 : ℕ) : ℝ) / k = 1 / k := by field_simp; ring
      constructor <;> linarith [hmem.1, hmem.2, hv.1, hv.2]
    have hjk : ((j0 : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast j0.2
    have hIcc : Icc (((j0 : ℕ) : ℝ) / k) ((((j0 : ℕ) : ℝ) + 1) / k) ⊆ Icc 0 1 :=
      Icc_subset_Icc (div_nonneg (Nat.cast_nonneg _) hk'.le) ((div_le_one hk').mpr hjk)
    have hb₁ := h₁ u (Ioo_subset_Icc_self hu) _ (hIcc hB)
      ((hdist _ hB).trans_le (min_le_left _ _))
    have hb₂ := h₂ u (Ioo_subset_Icc_self hu) _ (hIcc hY)
      ((hdist _ hY).trans_le (min_le_right _ _))
    rw [Real.dist_eq] at hb₁ hb₂
    have e3' : ((limitL1 μX μY hc₁ hc₂ a ω : L1Unit) : ℝ → ℝ) u =
        a * B₁ (R u) ω - r u * B₂ u ω := e3
    rw [e1, Pi.sub_apply, e2, e3', sum_cell_indicator_fin hk0 _ hu',
      sum_cell_indicator_fin hk0 _ hu', Real.norm_eq_abs]
    have hid : c j0 - r u * d j0 - (a * B₁ (R u) ω - r u * B₂ u ω) =
        a * (B₁ (R (tagB k j0)) ω - B₁ (R u) ω) - r u * (B₂ (tagY μX μY k j0) ω - B₂ u ω) := by
      simp only [c, d]; ring
    rw [hid]
    calc _ ≤ |a * (B₁ (R (tagB k j0)) ω - B₁ (R u) ω)| +
          |r u * (B₂ (tagY μX μY k j0) ω - B₂ u ω)| := abs_sub _ _
      _ ≤ |a| * η + r u * η := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hr0 u), abs_sub_comm (B₁ _ ω),
            abs_sub_comm (B₂ _ ω)]
          have := hr0 u
          gcongr
  rw [dist_zero_right, norm_norm]
  calc ‖limitK hR B₁ B₂ a k ω - limitL1 μX μY hc₁ hc₂ a ω‖
      ≤ ∫ u, (|a| * η + r u * η) ∂unifP := by
        rw [L1.norm_eq_integral_norm]
        exact integral_mono_ae (L1.integrable_coeFn _).norm
          ((integrable_const _).add (hrint.mul_const _)) hpt
    _ = |a| * η + (∫ u, r u ∂unifP) * η := by
        rw [integral_add (integrable_const _) (hrint.mul_const _), integral_const, integral_mul_const,
          probReal_univ, smul_eq_mul, one_mul]
    _ ≤ |a| * η + 1 * η := by gcongr
    _ < ε := by
        rw [hη]
        have h2 : 0 < 2 * (|a| + 1) := by positivity
        rw [← add_mul, mul_div_assoc', div_lt_iff₀ h2]
        nlinarith [abs_nonneg a]

include hR hc₁ hc₂ in
theorem measurable_limitL1 (hm₁ : ∀ t, Measurable (B₁ t)) (hm₂ : ∀ t, Measurable (B₂ t))
    (a : ℝ) : Measurable (limitL1 μX μY hc₁ hc₂ a) :=
  measurable_of_tendsto_metrizable (measurable_limitK hR hm₁ hm₂ a)
    (tendsto_pi_nhds.mpr fun ω => tendsto_limitK hR hc₁ hc₂ a ω)

end Limit

/-! ### One-dimensional projections of the step approximations -/

theorem IsLimitPair.memLp₁ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {C : ℝ → ℝ → ℝ}
    {B₁ B₂ : ℝ → Ω' → ℝ} (hP : IsLimitPair C B₁ B₂ P') {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    MemLp (B₁ t) 2 P' := by
  have h := (hP.gaussian 1 (fun _ => 1) (fun _ => 0) (fun _ => t) (fun _ => 0) (fun _ => ht)
    (fun _ => ⟨le_rfl, zero_le_one⟩)).memLp_two
  convert h using 1
  funext ω; simp

theorem IsLimitPair.memLp₂ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {C : ℝ → ℝ → ℝ}
    {B₁ B₂ : ℝ → Ω' → ℝ} (hP : IsLimitPair C B₁ B₂ P') {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    MemLp (B₂ t) 2 P' := by
  have h := (hP.gaussian 1 (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => t)
    (fun _ => ⟨le_rfl, zero_le_one⟩) (fun _ => ht)).memLp_two
  convert h using 1
  funext ω; simp

include hR in
theorem integral_deriv_ppCurve_le_one :
    ∫ u, deriv (ppCurve μX μY) u ∂unifP ≤ 1 := by
  have h := hR.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le zero_le_one] at h
  show ∫ u in Ioo 0 1, deriv (ppCurve μX μY) u ≤ 1
  rw [← integral_Ioc_eq_integral_Ioo, h]
  have := ppCurve_mem_Icc μX μY 1; have := ppCurve_mem_Icc μX μY 0
  simp only [mem_Icc] at *; linarith

include hR in
theorem norm_psiAL_le (a : ℝ) (q : ℝ × ℝ) : ‖psiAL hR a q‖ ≤ |a| + 1 := by
  rw [psiAL, L1.norm_eq_integral_norm]
  calc ∫ u, ‖((memLp_psiA hR a q.1 q.2).toLp _ : ℝ → ℝ) u‖ ∂unifP
      ≤ ∫ u, (|a| + deriv (ppCurve μX μY) u) ∂unifP := by
        refine integral_mono_ae (L1.integrable_coeFn _).norm
          ((integrable_const _).add (integrableOn_deriv_ppCurve hR)) ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_psiA hR a q.1 q.2)] with u hu
        rw [hu, Real.norm_eq_abs]
        have := abs_psiA_le μX μY a q.1 q.2 u
        rwa [abs_of_nonneg (deriv_ppCurve_nonneg u)] at this
    _ = |a| + ∫ u, deriv (ppCurve μX μY) u ∂unifP := by
        rw [integral_add (integrable_const _) (integrableOn_deriv_ppCurve hR), integral_const,
          probReal_univ, smul_eq_mul, one_mul]
    _ ≤ |a| + 1 := by linarith [integral_deriv_ppCurve_le_one hR]

section Dual

variable (L : StrongDual ℝ L1Unit)

theorem dual_psiK (a : ℝ) (k : ℕ) (q : ℝ × ℝ) :
    L (psiK hR a k q) = ∑ j : Fin k, (a * L (cellU k j) * modelU₁ μX μY (tagB k j) q +
      (-L (wcellU hR k j)) * modelU₂ μX μY (tagY μX μY k j) q) := by
  simp only [psiK, map_sum, map_sub, map_smul, smul_eq_mul, modelU₁_eq, modelU₂_eq]
  refine Finset.sum_congr rfl fun j _ => by ring

theorem measurable_dual_psiK (a : ℝ) (k : ℕ) : Measurable fun q => L (psiK hR a k q) := by
  simp_rw [dual_psiK hR L]
  exact Finset.measurable_sum _ fun j _ =>
    (measurable_const.mul (measurable_modelU₁ _)).add (measurable_const.mul (measurable_modelU₂ _))

theorem dual_limitK {Ω' : Type*} [MeasurableSpace Ω'] (B₁ B₂ : ℝ → Ω' → ℝ) (a : ℝ) (k : ℕ)
    (ω : Ω') :
    L (limitK hR B₁ B₂ a k ω) = ∑ j : Fin k, (a * L (cellU k j) * B₁ (ppCurve μX μY (tagB k j)) ω +
      (-L (wcellU hR k j)) * B₂ (tagY μX μY k j) ω) := by
  simp only [limitK, map_sum, map_sub, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

include hR in
/-- A cell whose `r`-weight is seen by `L` has a good tag. -/
theorem tagY_good_of_ne {k : ℕ} (hk : 0 < k) (j : Fin k) (h : L (wcellU hR k j) ≠ 0) :
    cdf (μY.map (cdf μX)) (ppCurve μX μY (tagY μX μY k j)) ≤ tagY μX μY k j := by
  by_cases hex : ∃ s ∈ Ioo (((j : ℕ) : ℝ) / k) ((((j : ℕ) : ℝ) + 1) / k),
      cdf (μY.map (cdf μX)) (ppCurve μX μY s) ≤ s
  · exact tagY_good hex
  · exact absurd (by rw [wcellU_eq_zero_of_bad hR hk j hex, map_zero]) h

theorem tagB_mem_Ioo {k : ℕ} (hk : 0 < k) (j : Fin k) : tagB k j ∈ Ioo (0 : ℝ) 1 :=
  Ioo_cell_subset hk j (tagB_mem hk)

theorem tagY_mem_Ioo {k : ℕ} (hk : 0 < k) (j : Fin k) : tagY μX μY k j ∈ Ioo (0 : ℝ) 1 :=
  Ioo_cell_subset hk j (tagY_mem hk)

variable (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
  (hπX : π.map Prod.fst = μX) (hπY : π.map Prod.snd = μY)

include hπX hπY in
theorem integral_dual_psiK_eq_zero (a : ℝ) (k : ℕ) : ∫ q, L (psiK hR a k q) ∂π = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [psiK]
  simp_rw [dual_psiK hR L]
  have i1 : ∀ t, Integrable (modelU₁ μX μY t) π := fun t =>
    (memLp_modelU₁ π t).integrable one_le_two
  have i2 : ∀ t, Integrable (modelU₂ μX μY t) π := fun t =>
    (memLp_modelU₂ π t).integrable one_le_two
  have ia : ∀ j : Fin k, Integrable (fun q => a * L (cellU k j) * modelU₁ μX μY (tagB k j) q) π :=
    fun j => (i1 _).const_mul _
  have ib : ∀ j : Fin k, Integrable (fun q => -L (wcellU hR k j) *
      modelU₂ μX μY (tagY μX μY k j) q) π := fun j => (i2 _).const_mul _
  have iab : ∀ j : Fin k, Integrable (fun q => a * L (cellU k j) * modelU₁ μX μY (tagB k j) q +
      -L (wcellU hR k j) * modelU₂ μX μY (tagY μX μY k j) q) π := fun j => (ia j).add (ib j)
  rw [integral_finsetSum _ fun j _ => iab j]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [integral_add (ia j) (ib j), integral_const_mul, integral_const_mul]
  have h1 : ∫ q, modelU₁ μX μY (tagB k j) q ∂π = 0 := by
    simp only [modelU₁]
    have j1 : Integrable ({q : ℝ × ℝ | q.1 ≤ quantile μY (tagB k j)}.indicator
        (1 : ℝ × ℝ → ℝ)) π := (integrable_const (1 : ℝ)).indicator (measurableSet_fst_le _)
    rw [integral_sub j1 (integrable_const _), integral_indicator_one (measurableSet_fst_le _), integral_const,
      probReal_univ, smul_eq_mul, one_mul, real_fst_le_quantile π hπX (tagB_mem_Ioo hk j), sub_self]
  have h2 : ∫ q, modelU₂ μX μY (tagY μX μY k j) q ∂π = 0 := by
    simp only [modelU₂]
    have j2 : Integrable ({q : ℝ × ℝ | cdf μX q.2 ≤ ppCurve μX μY (tagY μX μY k j)}.indicator
        (1 : ℝ × ℝ → ℝ)) π := (integrable_const (1 : ℝ)).indicator (measurableSet_cdf_snd_le _)
    rw [integral_sub j2 (integrable_const _), integral_indicator_one (measurableSet_cdf_snd_le _), integral_const,
      probReal_univ, smul_eq_mul, one_mul, real_cdf_snd_le π hπY, sub_self]
  rw [h1, h2, mul_zero, mul_zero, add_zero]

/-- The step approximations converge to `ψ^a` uniformly in `(x, y)` after applying `L`. -/
theorem eventually_abs_dual_sub_le (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ q, |L (psiAL hR a q) - L (psiK hR a k q)| ≤ ‖L‖ * ε := by
  have h1 := eventually_increment_le hR (ε := ε / 4) (by positivity)
  have h2 : ∀ᶠ k : ℕ in atTop, 2 * |a| / k ≤ ε / 2 := by
    have : Tendsto (fun k : ℕ => 2 * |a| / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact this.eventually (eventually_le_nhds (by positivity))
  filter_upwards [h1, h2] with k ⟨hk, hinc⟩ h2k q
  rw [← map_sub]
  refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (norm_psiAL_sub_psiK_le hR a hk (by positivity) hinc q).trans ?_
  linarith

theorem tendsto_dual_psiK (a : ℝ) (q : ℝ × ℝ) :
    Tendsto (fun k => L (psiK hR a k q)) atTop (𝓝 (L (psiAL hR a q))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := (eventually_abs_dual_sub_le hR L a
    (ε := ε / (‖L‖ + 1) / 2) (by positivity)).exists_forall_of_atTop
  refine ⟨K, fun k hk => ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  refine (hK k hk q).trans_lt ?_
  have h1 : 0 < ‖L‖ + 1 := by positivity
  calc ‖L‖ * (ε / (‖L‖ + 1) / 2) ≤ (‖L‖ + 1) * (ε / (‖L‖ + 1) / 2) := by
        gcongr; linarith
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

theorem measurable_dual_psiAL (a : ℝ) : Measurable fun q => L (psiAL hR a q) :=
  measurable_of_tendsto_metrizable (measurable_dual_psiK hR L a)
    (tendsto_pi_nhds.mpr fun q => tendsto_dual_psiK hR L a q)

include hπX hπY in
/-- `E_π L(ψ_k^a)² → E_π L(ψ^a)²` and `E_π L(ψ^a) = 0`. -/
theorem tendsto_integral_sq_dual_psiK (a : ℝ) :
    Tendsto (fun k => ∫ q, L (psiK hR a k q) ^ 2 ∂π) atTop
        (𝓝 (∫ q, L (psiAL hR a q) ^ 2 ∂π)) ∧
      ∫ q, L (psiAL hR a q) ∂π = 0 := by
  have hpt : ∀ q, Tendsto (fun k => L (psiK hR a k q)) atTop (𝓝 (L (psiAL hR a q))) :=
    tendsto_dual_psiK hR L a
  set M := ‖L‖ * (|a| + 1) + ‖L‖ with hM
  have hbd : ∀ᶠ k : ℕ in atTop, ∀ q, |L (psiK hR a k q)| ≤ M := by
    filter_upwards [eventually_abs_dual_sub_le hR L a one_pos] with k hk q
    have h1 : |L (psiAL hR a q)| ≤ ‖L‖ * (|a| + 1) :=
      (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_psiAL_le hR a q) (norm_nonneg _))
    have := hk q
    rw [mul_one] at this
    calc |L (psiK hR a k q)| ≤ |L (psiAL hR a q)| + |L (psiAL hR a q) - L (psiK hR a k q)| := by
          have := abs_sub_abs_le_abs_sub (L (psiAL hR a q)) (L (psiK hR a k q))
          have := abs_sub_comm (L (psiK hR a k q)) (L (psiAL hR a q))
          linarith [abs_sub_abs_le_abs_sub (L (psiK hR a k q)) (L (psiAL hR a q))]
      _ ≤ M := by rw [hM]; linarith
  have hmeas : ∀ k, AEStronglyMeasurable (fun q => L (psiK hR a k q)) π := fun k =>
    (measurable_dual_psiK hR L a k).aestronglyMeasurable
  constructor
  · refine tendsto_integral_filter_of_dominated_convergence (fun _ => M ^ 2)
      (Eventually.of_forall fun k => ((measurable_dual_psiK hR L a k).pow_const 2).aestronglyMeasurable)
      ?_ (integrable_const _) (ae_of_all _ fun q => ((hpt q).pow 2))
    filter_upwards [hbd] with k hk
    refine ae_of_all _ fun q => ?_
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hk q) 2
  · have hlim := tendsto_integral_filter_of_dominated_convergence (fun _ => M)
      (Eventually.of_forall hmeas) (hbd.mono fun k hk => ae_of_all _ fun q => by
        rw [Real.norm_eq_abs]; exact hk q) (integrable_const _) (ae_of_all _ hpt)
    simp_rw [integral_dual_psiK_eq_zero hR L π hπX hπY a] at hlim
    exact (tendsto_nhds_unique hlim tendsto_const_nhds)

end Dual

/-! ### The Gaussian side and the identification -/

section Gauss

variable (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
  (hπX : π.map Prod.fst = μX) (hπY : π.map Prod.snd = μY) {C : ℝ → ℝ → ℝ}
  (hC : ∀ x y, π.real (Iic x ×ˢ Iic y) = C (cdf μX x) (cdf μY y))
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {B₁ B₂ : ℝ → Ω' → ℝ} (hP : IsLimitPair C B₁ B₂ P')

include hπX hπY hC hP in
/-- `E L(Z_k)² = E_π L(ψ_k^a)²`. -/
theorem integral_sq_dual_limitK (L : StrongDual ℝ L1Unit) (a : ℝ) (k : ℕ) :
    ∫ ω, L (limitK hR B₁ B₂ a k ω) ^ 2 ∂P' = ∫ q, L (psiK hR a k q) ^ 2 ∂π := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [limitK, psiK]
  set α : Fin k → ℝ := fun j => a * L (cellU k j)
  set β : Fin k → ℝ := fun j => -L (wcellU hR k j)
  set c : Fin k ⊕ Fin k → ℝ := Sum.elim α β with hc
  set Y : Fin k ⊕ Fin k → Ω' → ℝ :=
    Sum.elim (fun j => B₁ (ppCurve μX μY (tagB k j))) (fun j => B₂ (tagY μX μY k j)) with hY
  set V : Fin k ⊕ Fin k → ℝ × ℝ → ℝ :=
    Sum.elim (fun j => modelU₁ μX μY (tagB k j)) (fun j => modelU₂ μX μY (tagY μX μY k j)) with hV
  have eY : ∀ ω, L (limitK hR B₁ B₂ a k ω) = ∑ i, c i * Y i ω := fun ω => by
    rw [dual_limitK, Fintype.sum_sum_type, ← Finset.sum_add_distrib]; rfl
  have eV : ∀ q, L (psiK hR a k q) = ∑ i, c i * V i q := fun q => by
    rw [dual_psiK, Fintype.sum_sum_type, ← Finset.sum_add_distrib]; rfl
  have hY2 : ∀ i, MemLp (Y i) 2 P' := by
    rintro (j | j)
    · exact hP.memLp₁ (ppCurve_mem_Icc μX μY _)
    · exact hP.memLp₂ (Ioo_subset_Icc_self (tagY_mem_Ioo hk j))
  have hV2 : ∀ i, MemLp (V i) 2 π := by
    rintro (j | j)
    · exact memLp_modelU₁ π _
    · exact memLp_modelU₂ π _
  simp_rw [eY, eV]
  rw [integral_sq_sum _ c hY2, integral_sq_sum _ c hV2]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  by_cases hci : c i = 0
  · simp [hci]
  by_cases hci' : c i' = 0
  · simp [hci']
  congr 1
  have good : ∀ j : Fin k, c (Sum.inr j) ≠ 0 →
      cdf (μY.map (cdf μX)) (ppCurve μX μY (tagY μX μY k j)) ≤ tagY μX μY k j := fun j h =>
    tagY_good_of_ne hR L hk j (fun h0 => h (by simp [c, β, h0]))
  rcases i with j | j <;> rcases i' with j' | j'
  · simp only [Y, V, Sum.elim_inl]
    rw [hP.mul₁₁ _ (ppCurve_mem_Icc μX μY _) _ (ppCurve_mem_Icc μX μY _),
      integral_modelU₁_mul π hπX (tagB_mem_Ioo hk j) (tagB_mem_Ioo hk j')]
  · simp only [Y, V, Sum.elim_inl, Sum.elim_inr]
    rw [hP.mul₁₂ _ (ppCurve_mem_Icc μX μY _) _ (Ioo_subset_Icc_self (tagY_mem_Ioo hk j')),
      integral_modelU₁_mul_modelU₂ hR π hπX hπY hC (tagB_mem_Ioo hk j) (tagY_mem_Ioo hk j')
        (good j' hci')]
  · simp only [Y, V, Sum.elim_inl, Sum.elim_inr]
    simp_rw [mul_comm (B₂ _ _), mul_comm (modelU₂ μX μY _ _)]
    rw [hP.mul₁₂ _ (ppCurve_mem_Icc μX μY _) _ (Ioo_subset_Icc_self (tagY_mem_Ioo hk j)),
      integral_modelU₁_mul_modelU₂ hR π hπX hπY hC (tagB_mem_Ioo hk j') (tagY_mem_Ioo hk j)
        (good j hci)]
  · simp only [Y, V, Sum.elim_inr]
    rw [hP.mul₂₂ _ (Ioo_subset_Icc_self (tagY_mem_Ioo hk j)) _
        (Ioo_subset_Icc_self (tagY_mem_Ioo hk j')),
      integral_modelU₂_mul hR π hπY (tagY_mem_Ioo hk j) (tagY_mem_Ioo hk j') (good j hci)
        (good j' hci')]

include hπX hπY hC hP in
/-- `E e^{i L(Z_k)} = e^{-E_π L(ψ_k^a)²/2}`. -/
theorem integral_exp_dual_limitK (L : StrongDual ℝ L1Unit) (a : ℝ) (k : ℕ) :
    ∫ ω, exp (L (limitK hR B₁ B₂ a k ω) * I) ∂P' =
      exp (-((∫ q, L (psiK hR a k q) ^ 2 ∂π : ℝ) : ℂ) / 2) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [limitK, psiK]
  set S : Ω' → ℝ := fun ω => L (limitK hR B₁ B₂ a k ω) with hSdef
  have hS : S = fun ω => ∑ j : Fin k, (a * L (cellU k j) * B₁ (ppCurve μX μY (tagB k j)) ω +
      (-L (wcellU hR k j)) * B₂ (tagY μX μY k j) ω) :=
    funext fun ω => dual_limitK hR L B₁ B₂ a k ω
  have hSg : HasGaussianLaw S P' := by
    rw [hS]
    exact hP.gaussian k _ _ _ _ (fun j => ppCurve_mem_Icc μX μY _)
      (fun j => Ioo_subset_Icc_self (tagY_mem_Ioo hk j))
  have ia : ∀ j : Fin k, Integrable (fun ω => a * L (cellU k j) *
      B₁ (ppCurve μX μY (tagB k j)) ω) P' := fun j =>
    ((hP.memLp₁ (ppCurve_mem_Icc μX μY _)).integrable one_le_two).const_mul _
  have ib : ∀ j : Fin k, Integrable (fun ω => -L (wcellU hR k j) * B₂ (tagY μX μY k j) ω) P' :=
    fun j => ((hP.memLp₂ (Ioo_subset_Icc_self (tagY_mem_Ioo hk j))).integrable
      one_le_two).const_mul _
  have iab : ∀ j : Fin k, Integrable (fun ω => a * L (cellU k j) *
      B₁ (ppCurve μX μY (tagB k j)) ω + -L (wcellU hR k j) * B₂ (tagY μX μY k j) ω) P' :=
    fun j => (ia j).add (ib j)
  have hmean : ∫ ω, S ω ∂P' = 0 := by
    rw [hS, integral_finsetSum _ fun j _ => iab j]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_add (ia j) (ib j), integral_const_mul, integral_const_mul,
      hP.integral₁ _ (ppCurve_mem_Icc μX μY _),
      hP.integral₂ _ (Ioo_subset_Icc_self (tagY_mem_Ioo hk j))]
    ring
  have hvar : Var[S; P'] = ∫ q, L (psiK hR a k q) ^ 2 ∂π := by
    rw [variance_of_integral_eq_zero hSg.aemeasurable hmean]
    exact integral_sq_dual_limitK hR π hπX hπY hC hP L a k
  have hmap := hSg.map_eq_gaussianReal
  rw [hmean, hvar] at hmap
  have hq0 : 0 ≤ ∫ q, L (psiK hR a k q) ^ 2 ∂π := integral_nonneg fun q => sq_nonneg _
  calc ∫ ω, exp (L (limitK hR B₁ B₂ a k ω) * I) ∂P' = ∫ ω, exp (S ω * I) ∂P' := rfl
    _ = charFun (P'.map S) 1 := by
        rw [charFun_apply_real, integral_map hSg.aemeasurable
          (by fun_prop : AEStronglyMeasurable (fun x : ℝ => exp ((1 : ℝ) * x * I)) (P'.map S))]
        simp
    _ = _ := by
        rw [hmap, charFun_gaussianReal, Real.coe_toNNReal _ hq0]
        congr 1
        push_cast
        ring

include hπX hπY hC hP in
/-- **Characteristic functional of `Z = a B₁ ∘ R - r B₂`**:
`E e^{i L(Z)} = e^{-E_π L(ψ^a)²/2}`. -/
theorem charFunDual_limitL1 (L : StrongDual ℝ L1Unit) (a : ℝ) :
    charFunDual (P'.map (limitL1 μX μY hP.continuousOn₁ hP.continuousOn₂ a)) L =
      exp (-((∫ q, L (psiAL hR a q) ^ 2 ∂π : ℝ) : ℂ) / 2) := by
  set Z := limitL1 μX μY hP.continuousOn₁ hP.continuousOn₂ a
  have hZ : Measurable Z := measurable_limitL1 hR _ _ hP.measurable₁ hP.measurable₂ a
  have hc : Continuous fun z : L1Unit => exp (L z * I) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp L.continuous).mul
      continuous_const)
  rw [charFunDual_apply, integral_map hZ.aemeasurable hc.aestronglyMeasurable]
  have h1 : Tendsto (fun k => ∫ ω, exp (L (limitK hR B₁ B₂ a k ω) * I) ∂P') atTop
      (𝓝 (∫ ω, exp (L (Z ω) * I) ∂P')) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun k => ?_)
      (integrable_const _) (fun k => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
    · exact (hc.measurable.comp (measurable_limitK hR hP.measurable₁ hP.measurable₂ a k)
        ).aestronglyMeasurable
    · rw [Complex.norm_exp_ofReal_mul_I]
    · exact (hc.tendsto _).comp (tendsto_limitK hR _ _ a ω)
  have h2 : Tendsto (fun k => ∫ ω, exp (L (limitK hR B₁ B₂ a k ω) * I) ∂P') atTop
      (𝓝 (exp (-((∫ q, L (psiAL hR a q) ^ 2 ∂π : ℝ) : ℂ) / 2))) := by
    simp_rw [integral_exp_dual_limitK hR π hπX hπY hC hP L a]
    exact ((by fun_prop : Continuous fun x : ℝ => exp (-(x : ℂ) / 2)).tendsto _).comp
      (tendsto_integral_sq_dual_psiK hR L π hπX hπY a).1
  exact tendsto_nhds_unique h1 h2

include hπX hπY hC hP in
/-- **Identification**: a law `ν` on `L¹(0, 1)` whose one-dimensional projections are
`N(0, E_π L(ψ^a)²)` is the law of `a B₁ ∘ R - r B₂`. -/
theorem map_limitL1_eq {ν : Measure L1Unit} [IsProbabilityMeasure ν] (a : ℝ)
    (hν : ∀ L : StrongDual ℝ L1Unit,
      ν.map L = gaussianReal 0 (∫ q, L (psiAL hR a q) ^ 2 ∂π).toNNReal) :
    P'.map (limitL1 μX μY hP.continuousOn₁ hP.continuousOn₂ a) = ν := by
  have hZ := measurable_limitL1 hR hP.continuousOn₁ hP.continuousOn₂ hP.measurable₁
    hP.measurable₂ a
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_limitL1 hR π hπX hπY hC hP L a, charFunDual_eq_charFun_map_one, hν L,
    charFun_gaussianReal, Real.coe_toNNReal _ (integral_nonneg fun q => sq_nonneg _)]
  congr 1
  push_cast
  ring

end Gauss

end QuantileProcess.PPProcess
