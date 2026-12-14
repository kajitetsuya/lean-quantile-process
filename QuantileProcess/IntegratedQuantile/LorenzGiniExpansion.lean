/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.LorenzGini

/-!
# The Gini expansion and the law of `-2 ∫ 𝕃`

Setting: an i.i.d. sample with law `μ`, `m = E X ≠ 0`, `E X² < ∞` (nonnegativity is not used),
`ℓ` the Lorenz influence function and `γ = giniInfl μ` the Gini influence function
`γ(x) = ((1 - g)(x - m) - 2 (K(x) - E K(X)))/m`.

* `tendstoInMeasure_lorenzProcL1_sub_sum`: asymptotic linearity of the Lorenz process in
  `L¹(0, 1)`, `𝕃_n - n^{-1/2} ∑_{i<n} ℓ_{X_i} → 0` in probability.
* `gini_expansion`: `√n (ĝ_n - g) = n^{-1/2} ∑_{i<n} γ(X_i) + o_P(1)`.
* `gini_law`: for every law `ν` of `𝕃` in `L¹(0, 1)` (`IsLorenzLawL1 μ ν`), the law of
  `-2 ∫_0^1 𝕃` (`giniFunctional`) is `N(0, E γ(X)²)`, the limit law of `√n (ĝ_n - g)`.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal NNReal

attribute [local instance] Core.fact_one_ne_top

section Slutsky

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A product of a sequence tending to `0` in probability and a sequence bounded in probability
tends to `0` in probability. -/
theorem tendsto_measure_le_abs_mul_of_bdd {α β : ℕ → Ω → ℝ}
    (hα : ∀ ε > 0, Tendsto (fun n => P {ω | ε ≤ |α n ω|}) atTop (𝓝 0))
    (hβ : ∀ δ : ℝ≥0∞, δ ≠ 0 → ∃ R : ℝ, ∀ᶠ n in atTop, P {ω | R < |β n ω|} ≤ δ) :
    ∀ ε > 0, Tendsto (fun n => P {ω | ε ≤ |α n ω| * |β n ω|}) atTop (𝓝 0) := by
  intro ε hε
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  have hδ2' : 0 < δ / 2 := ENNReal.div_pos hδ.ne' ENNReal.ofNat_ne_top
  have hδ2 : δ / 2 ≠ 0 := hδ2'.ne'
  obtain ⟨R, hR⟩ := hβ _ hδ2
  set R' := max R 1 with hR'
  have hR'0 : 0 < R' := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hR
  obtain ⟨N₂, hN₂⟩ := ENNReal.tendsto_atTop_zero.mp (hα _ (div_pos hε hR'0)) _ hδ2'
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hsub : {ω | ε ≤ |α n ω| * |β n ω|} ⊆ {ω | R < |β n ω|} ∪ {ω | ε / R' ≤ |α n ω|} := by
    intro ω hω
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_le] at hc hω
    have h1 : |β n ω| ≤ R' := hc.1.trans (le_max_left _ _)
    have h2 : |α n ω| * R' < ε := (lt_div_iff₀ hR'0).mp hc.2
    nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (α n ω))]
  calc P {ω | ε ≤ |α n ω| * |β n ω|}
      ≤ P {ω | R < |β n ω|} + P {ω | ε / R' ≤ |α n ω|} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ δ / 2 + δ / 2 := add_le_add (hN₁ n (le_of_max_le_left hn)) (hN₂ n (le_of_max_le_right hn))
    _ = δ := ENNReal.add_halves δ

/-- A real sequence converging in probability to a constant is bounded in probability. -/
theorem exists_bound_eventually_of_tendstoInMeasure {β : ℕ → Ω → ℝ} {c : ℝ}
    (h : TendstoInMeasure P β atTop (fun _ => c)) :
    ∀ δ : ℝ≥0∞, δ ≠ 0 → ∃ R : ℝ, ∀ᶠ n in atTop, P {ω | R < |β n ω|} ≤ δ := by
  intro δ hδ
  rw [tendstoInMeasure_iff_norm] at h
  refine ⟨|c| + 1, ?_⟩
  have := (ENNReal.tendsto_atTop_zero.mp (h 1 one_pos)) δ (pos_iff_ne_zero.mpr hδ)
  obtain ⟨N, hN⟩ := this
  filter_upwards [eventually_ge_atTop N] with n hn
  refine (measure_mono fun ω hω => ?_).trans (hN n hn)
  simp only [mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
  have := abs_sub_abs_le_abs_sub (β n ω) c
  linarith

/-- A continuous linear image of a sequence tending to `0` in probability tends to `0` in
probability. -/
theorem tendstoInMeasure_clm_comp_zero {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (Λ : E →L[ℝ] F)
    {D : ℕ → Ω → E} (hD : TendstoInMeasure P D atTop (fun _ => 0)) :
    TendstoInMeasure P (fun n ω => Λ (D n ω)) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm] at hD ⊢
  intro ε hε
  have hc : 0 < ‖Λ‖ + 1 := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hD _ (div_pos hε hc))
    (fun _ => bot_le) fun n => measure_mono fun ω hω => ?_
  simp only [mem_ofPred_eq, sub_zero] at hω ⊢
  rw [div_le_iff₀ hc]
  have := Λ.le_opNorm (D n ω)
  nlinarith [norm_nonneg (D n ω), norm_nonneg Λ]

end Slutsky

section Process

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} {X : ℕ → Ω → ℝ}

/-- **Asymptotic linearity of `𝕃_n` in `L¹(0, 1)`**: for an i.i.d. sample with law `μ`,
`E X ≠ 0` and `E X² < ∞`, `𝕃_n - n^{-1/2} ∑_{i<n} ℓ_{X_i} → 0` in probability. -/
theorem tendstoInMeasure_lorenzProcL1_sub_sum (hX : IIDSample μ P X) (hμ : ∫ x, x ∂μ ≠ 0)
    (h2 : MemLp id 2 μ) :
    TendstoInMeasure P (fun n ω => lorenzProcL1 μ (fun i => X i ω) n -
      (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, ellL1 μ (X i ω)) atTop (fun _ => 0) := by
  have := hX.isProbabilityMeasure
  have hint : Integrable id μ := h2.integrable one_le_two
  set m := ∫ x, x ∂μ with hmdef
  have hW := condW_of_integrable hint
  set S : ℕ → Ω → Lp ℝ 1 unifP := fun n ω =>
    (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, ellL1 μ (X i ω) with hSdef
  set Δ : ℕ → Ω → Lp ℝ 1 unifP := fun n ω =>
    iqProcL1 μ (fun i => X i ω) n - linL1 μ (fun i => X i ω) n with hΔdef
  -- the pieces
  obtain ⟨ν, hG, -, hS, -⟩ := lorenz_l1_clt hX hμ h2
  have hSm : ∀ n, Measurable (S n) := fun n => by
    have h : Measurable fun ω => ∑ i ∈ Finset.range n, ellL1 μ (X i ω) :=
      Finset.measurable_sum _ fun i _ =>
        (continuous_ellL1 hint).measurable.comp (hX.measurable i)
    exact h.const_smul ((√(n : ℝ))⁻¹)
  have hT := isTightMeasureSet_range_map_of_tendstoInDistribution hSm hS
  have hΔ := tendstoInMeasure_iqProcL1_sub_linL1 hX hW (condC2_of_integrable hint)
  rw [tendstoInMeasure_iff_norm] at hΔ
  have hmean := ae_tendsto_sampleMean hX hint
  have hmm : ∀ n, AEStronglyMeasurable (fun ω => (sampleMean (fun i => X i ω) n)⁻¹) P :=
    fun n => (measurable_sampleMean_comp hX.measurable n).inv.aestronglyMeasurable
  have hinv : TendstoInMeasure P (fun n ω => (sampleMean (fun i => X i ω) n)⁻¹) atTop
      (fun _ => m⁻¹) := tendstoInMeasure_of_tendsto_ae hmm (by
    filter_upwards [hmean] with ω hω
    exact hω.inv₀ hμ)
  have hinv0 : TendstoInMeasure P (fun n ω => (sampleMean (fun i => X i ω) n)⁻¹ - m⁻¹) atTop
      (fun _ => 0) := by
    have := tendstoInMeasure_iff_norm.mp hinv
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    simpa only [sub_zero] using this ε hε
  -- term 1: `X̄_n⁻¹ Δ_n`
  have t1 := tendsto_measure_le_abs_mul_of_bdd (P := P) (α := fun n ω => ‖Δ n ω‖)
    (β := fun n ω => (sampleMean (fun i => X i ω) n)⁻¹)
    (fun ε hε => by simpa only [sub_zero, abs_norm] using hΔ ε hε)
    (exists_bound_eventually_of_tendstoInMeasure hinv)
  -- term 2: `(X̄_n⁻¹ - m⁻¹) m S_n`
  have hZ : ∀ δ : ℝ≥0∞, δ ≠ 0 → ∃ R : ℝ, ∀ᶠ n in atTop, P {ω | R < |‖m • S n ω‖|} ≤ δ := by
    intro δ hδ
    rcases eq_or_ne δ ⊤ with rfl | hδt
    · exact ⟨0, Eventually.of_forall fun _ => le_top⟩
    obtain ⟨R, hR⟩ := exists_norm_le_of_isTightMeasureSet hSm hT
      (ENNReal.toReal_pos hδ hδt)
    refine ⟨|m| * R, Eventually.of_forall fun n => ?_⟩
    calc P {ω | |m| * R < |‖m • S n ω‖|} ≤ P {ω | R < ‖S n ω‖} := measure_mono fun ω hω => by
          simp only [mem_ofPred_eq, abs_norm, norm_smul, Real.norm_eq_abs, abs_mul,
            abs_abs] at hω ⊢
          exact lt_of_mul_lt_mul_left hω (abs_nonneg m)
      _ = ENNReal.ofReal (P.real {ω | R < ‖S n ω‖}) :=
          (ofReal_measureReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal δ.toReal := ENNReal.ofReal_le_ofReal (hR n)
      _ = δ := ENNReal.ofReal_toReal hδt
  have t2 := tendsto_measure_le_abs_mul_of_bdd (P := P)
    (α := fun n ω => (sampleMean (fun i => X i ω) n)⁻¹ - m⁻¹)
    (β := fun n ω => ‖m • S n ω‖)
    (fun ε hε => by simpa only [sub_zero, Real.norm_eq_abs] using
      (tendstoInMeasure_iff_norm.mp hinv0) ε hε) hZ
  have t0 := tendsto_measure_sampleMean_eq_zero hX hint hμ
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hsum := (t0.add (t1 _ hε2)).add (t2 _ hε2)
  simp only [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le)
    fun n => ?_
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) le_rfl))
  intro ω hω
  simp only [mem_ofPred_eq, sub_zero] at hω
  simp only [mem_union, mem_ofPred_eq]
  by_contra hc
  simp only [not_or, not_le] at hc
  obtain ⟨⟨h0, ha⟩, hb⟩ := hc
  -- the decomposition on `X̄_n ≠ 0`
  have hdec : lorenzProcL1 μ (fun i => X i ω) n - S n ω =
      (sampleMean (fun i => X i ω) n)⁻¹ • Δ n ω +
        ((sampleMean (fun i => X i ω) n)⁻¹ - m⁻¹) • (m • S n ω) := by
    rw [lorenzProcL1_eq_of_sampleMean_ne hint hμ h0]
    have hS' : S n ω = m⁻¹ • (linL1 μ (fun i => X i ω) n -
        (√(n : ℝ) * (sampleMean (fun i => X i ω) n - m)) • lorenzL1 μ) :=
      sum_ellL1_eq (fun i => X i ω) n
    rw [hS', smul_inv_smul₀ hμ]
    simp only [hΔdef, smul_sub, sub_smul]
    abel
  have hb' := norm_add_le ((sampleMean (fun i => X i ω) n)⁻¹ • Δ n ω)
    (((sampleMean (fun i => X i ω) n)⁻¹ - m⁻¹) • (m • S n ω))
  rw [norm_smul, norm_smul (_ - _), Real.norm_eq_abs, Real.norm_eq_abs, ← hdec] at hb'
  simp only [abs_norm] at ha hb
  have : |(sampleMean (fun i => X i ω) n)⁻¹| * ‖Δ n ω‖ < ε / 2 := by
    rw [mul_comm]; exact ha
  linarith

/-- **The Gini expansion**: for an i.i.d. sample with law `μ`, `E X ≠ 0` and `E X² < ∞`,
`√n (ĝ_n - g) - n^{-1/2} ∑_{i<n} γ(X_i) → 0` in probability, `γ = giniInfl μ`. -/
theorem gini_expansion (hX : IIDSample μ P X) (hμ : ∫ x, x ∂μ ≠ 0) (h2 : MemLp id 2 μ) :
    TendstoInMeasure P (fun (n : ℕ) ω => √(n : ℝ) * (empGini (fun i => X i ω) n - gini μ) -
      (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, giniInfl μ (X i ω)) atTop (fun _ => 0) := by
  have := hX.isProbabilityMeasure
  have hint : Integrable id μ := h2.integrable one_le_two
  have h := tendstoInMeasure_clm_comp_zero giniFunctional
    (tendstoInMeasure_lorenzProcL1_sub_sum hX hμ h2)
  refine h.congr_left fun n => ae_of_all _ fun ω => ?_
  simp only [map_sub, map_smul, map_sum, smul_eq_mul, giniFunctional_ellL1 hint,
    sqrt_mul_empGini_sub_eq_giniFunctional hint]

/-- **The law of `-2 ∫_0^1 𝕃`**: for an i.i.d. sample with law `μ`, `E X ≠ 0` and `E X² < ∞`,
for every law `ν` of the Lorenz limit `𝕃` in `L¹(0, 1)` (`IsLorenzLawL1 μ ν`), the law of
`-2 ∫_0^1 𝕃` is `N(0, E γ(X)²)`; and `√n (ĝ_n - g)` converges in distribution to it. -/
theorem gini_law (hX : IIDSample μ P X) (hμ : ∫ x, x ∂μ ≠ 0) (h2 : MemLp id 2 μ)
    (ν : Measure (Lp ℝ 1 unifP)) [IsProbabilityMeasure ν] (hν : IsLorenzLawL1 μ ν) :
    ν.map giniFunctional = gaussianReal 0 (∫ y, giniInfl μ y ^ 2 ∂μ).toNNReal ∧
      TendstoInDistribution
        (fun (n : ℕ) ω => √(n : ℝ) * (empGini (fun i => X i ω) n - gini μ))
        atTop id (fun _ => P) (ν.map giniFunctional) := by
  have := hX.isProbabilityMeasure
  have hint : Integrable id μ := h2.integrable one_le_two
  have := hν.isGaussian
  obtain ⟨ν₀, hG, -, hS, hconv⟩ := lorenz_l1_clt hX hμ h2
  have hlaw₀ := (lorenz_limit_l1 hX hμ h2).2 ν₀ inferInstance hconv
  have he : ν = ν₀ := hν.unique hlaw₀
  subst he
  have hmap := map_dual_eq_gaussianReal_ellL1 hX h2 hS giniFunctional
  rw [variance_giniFunctional_ellL1 hint] at hmap
  exact ⟨hmap, tendstoInDistribution_congr_measure (gini_limit hX hμ h2) hmap.symm⟩

end Process

end QuantileProcess.IntegratedQuantile
