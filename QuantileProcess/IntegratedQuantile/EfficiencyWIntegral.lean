/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.EfficiencyWAL
import QuantileProcess.IntegratedQuantile.EfficiencyIntegral
import QuantileProcess.IntegratedQuantile.TailsAlexiewicz
import QuantileProcess.IntegratedQuantile.EfficiencyFunctionals
import QuantileProcess.IntegratedQuantile.EfficiencyGiniL2

/-!
# Efficiency in the integral norms with an infinite mean

Efficiency of `GL_n` in `L¹(0, 1)` and `A(0, 1)` without a finite mean. Here (W) is `CondW P` (`E X₋ < ∞` and
`∫_0^∞ F̄² < ∞`), (L) is `LeftSecondMoment P`, (R2) is `CondC2 P` (`∫_0^∞ F̄^{3/2} < ∞`)
and (R3) is `CondC3 P` (`E K(X₊)² < ∞`); `E K(X)² < ∞` is equivalent to (L) and (R3)
(`memLp_intSurvivalFn_iff`) and implies (W) (`condW_of_memLp_intSurvivalFn`). No finite mean is assumed.

* Differentiability along bounded tilts under (W) alone (the pathwise decomposition for
  `F_t = F + t H_h`):
  - `wIntegral_abs_tiltH_le_cdf`, `wIntegral_abs_tiltH_le_fbar`: `|H_h| ≤ ‖h‖_∞ (F ∧ F̄)`;
  - `wIntegral_lintegral_tiltH_sq_le`, `wIntegral_integral_tiltH_sq_le`: `∫ H_h² ≤ ‖h‖_∞² (E X₋ + ∫_0^∞ F̄²)`;
  - `wIntegral_condW_tilt`: the bounded tilts preserve (W);
  - `wIntegral_norm_genLorenzL1_tilt_sub`: the exact identity
    `‖GL_{P_{t,h}} - GL_P - t P[hψ]‖_{L¹} = (t²/2) ∫ H_h²`, for `0 ≤ t`, `t ‖h‖_∞ ≤ 1`;
  - `wIntegral_tendsto_genLorenzL1_tilt`: in `L¹(0, 1)`, `(GL_{P_{t,h}} - GL_P)/t → P[hψ]` as `t → 0`;
  - `wIntegral_diffAlongTilts_genLorenzL1`: `DiffAlongTilts` in `L¹(0, 1)` under (W) and `E K(X)² < ∞`.
    The continuity bound in `DiffAlongTilts` (`‖θ̇ h‖ ≤ C ‖h‖_{P,2}`) needs `E‖ψ_X‖² < ∞`; the
    convergence of the difference quotients alone needs only (W).
* `efficiency_integral_W`: under (L) and (R2), `GL_n` is efficient in `L¹(0, 1)` and in
  `A(0, 1)`.
* `efficiency_alex_W`: under `E K(X)² < ∞`, `GL_n` is efficient in `A(0, 1)`, through
  `primitive_alexiewicz`, the central limit theorem in `A(0, 1)`.
* `efficiency_integral_reg`: efficiency under a finite mean and `E X₋² < ∞`, as a corollary of
  `efficiency_integral_W`.
* `efficiency_functional_integral_W`, `efficiency_functional_alex_W`: continuous linear functionals.
* `wIntegral_al_of_memLp_intSurvivalFn`: asymptotic linearity in `L¹(0, 1)` under
  `E K(X)² < ∞` alone (the central limit theorem in `L¹(0, 1)` may fail there).
* `efficiency_area_W`: the area `S_n = ∫_0^1 GL_n` is regular with limit `N(0, Var K(X))` and
  efficient under `E K(X)² < ∞` alone.
* Necessity: under (W), differentiability along bounded tilts (with any derivative) in `L¹(0, 1)`
  or in `A(0, 1)` forces `E K(X)² < ∞` (`wIntegral_memLp_intSurvivalFn_of_diffAlongTilts`,
  `wIntegral_memLp_intSurvivalFn_of_diffAlongTilts_alex`, `wIntegral_exists_diffAlongTilts_iff`), since
  `∫_0^1 θ̇ h = P[h (K - E K)]` (`wIntegral_setInt_integral_smul_psiL1`). So (W) with
  `E K(X)² < ∞` is the exact condition for the derivative in `A(0, 1)`, and efficiency there
  needs nothing more apart from the central limit theorem.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core QuantileProcess.External
open scoped ENNReal

/-! ### Bounded tilts under (W) -/

section Tilt

variable {P : Measure ℝ} [IsProbabilityMeasure P] {h : ℝ → ℝ}

/-- `E K(X)² < ∞` implies (W), for the law `P` itself. -/
theorem condW_of_memLp_intSurvivalFn_id (hK : MemLp (fun x => intSurvivalFn (cdf P) x) 2 P) :
    CondW P := by
  have h := condW_of_memLp_intSurvivalFn (P := P) measurable_id (by rw [Measure.map_id]; exact hK)
  simpa only [Measure.map_id] using h

/-- `E‖ψ_X‖²_{L¹} < ∞` under `E K(X)² < ∞` (`‖ψ_x‖_{L¹} ≤ |K(x)| + E|K(X)|`). -/
theorem wIntegral_memLp_psiL1 (hK : MemLp (fun x => intSurvivalFn (cdf P) x) 2 P) :
    MemLp (psiL1 P) 2 P := by
  obtain ⟨hψc, -, -, hψb⟩ := psiL1_props (condW_of_memLp_intSurvivalFn_id hK)
  exact memLp_two_of_norm_le hψc.aestronglyMeasurable hK _ fun ω => hψb ω

/-- Differentiability along bounded tilts in `L¹(0, 1)` under `E K(X)² < ∞` (which implies (W)),
with `θ̇ h = P[hψ]`. -/
theorem wIntegral_diffAlongTilts_genLorenzL1 (hK : MemLp (fun x => intSurvivalFn (cdf P) x) 2 P) :
    DiffAlongTilts P (fun R => genLorenzL1 (cdf R))
      (fun h => ∫ x, h x • psiL1 P x ∂P) :=
  asympLin_diffAlongTilts _ (wIntegral_memLp_psiL1 hK) fun _ hh =>
    wIntegral_tendsto_genLorenzL1_tilt (condW_of_memLp_intSurvivalFn_id hK) hh

end Tilt

/-! ### Transfer from the canonical sequence -/

section Canon

variable {P : Measure ℝ} [IsProbabilityMeasure P]

/-- The asymptotically linear representation in `L¹(0, 1)`, first part: if the remainder of the
canonical sequence vanishes in probability, `√n (GL_n - GL_P) = n^{-1/2} ∑_i ψ_{X_i} + o_P(1)`
under `Pⁿ`. -/
theorem wIntegral_al_of_canon (hW : CondW P)
    (hD : TendstoInMeasure (canonP P) (fun n (ω : ℕ → ℝ) =>
      iqProcL1 P (fun i => ω i) n - linL1 P (fun i => ω i) n) atTop (fun _ => 0)) :
    ∀ ε > 0, Tendsto (fun n : ℕ => sampleLaw P n {x | ε ≤
      ‖√(n : ℝ) • (genLorenzL1 (empCdf (finSeq x) n) - genLorenzL1 (cdf P)) -
        (√(n : ℝ))⁻¹ • ∑ i, psiL1 P (x i)‖}) atTop (𝓝 0) := by
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  have hFint : IntegrableOn (intQuantileFn (cdf P)) (Ioo 0 1) :=
    (integrableOn_intQuantileFn_cdf_iff hW.1).mpr hW.2
  have hlinΦ : ∀ (n : ℕ) (ω : ℕ → ℝ), linL1 P (fun i => ω i) n =
      (√(n : ℝ))⁻¹ • ∑ i, psiL1 P (restrictN n ω i) := by
    intro n ω
    rw [linL1, Finset.sum_range]
    rfl
  have hiqΦ : ∀ (n : ℕ) (ω : ℕ → ℝ), iqProcL1 P (fun i => ω i) n =
      iqProcL1 P (finSeq (restrictN n ω)) n := fun n ω =>
    effInt_iqProcL1_congr_seq hFint fun i hi => (finSeq_restrictN n ω hi).symm
  intro ε hε
  have hR : Tendsto (fun n => canonP P {ω | ε ≤
      ‖iqProcL1 P (fun i => ω i) n - linL1 P (fun i => ω i) n‖}) atTop (𝓝 0) := by
    simpa only [sub_zero] using tendstoInMeasure_iff_norm.mp hD ε hε
  refine hR.congr fun n => ?_
  have hS : MeasurableSet {x : Fin n → ℝ | ε ≤ ‖iqProcL1 P (finSeq x) n -
      (√(n : ℝ))⁻¹ • ∑ i, psiL1 P (x i)‖} :=
    measurableSet_le measurable_const
      ((((continuous_iqProcL1 P n).comp (Core.continuous_finSeq n)).sub
        (effInt_continuous_sum_psiL1 hW n)).norm).measurable
  have hset : {x : Fin n → ℝ | ε ≤
      ‖√(n : ℝ) • (genLorenzL1 (empCdf (finSeq x) n) - genLorenzL1 (cdf P)) -
        (√(n : ℝ))⁻¹ • ∑ i, psiL1 P (x i)‖} = {x : Fin n → ℝ | ε ≤
      ‖iqProcL1 P (finSeq x) n - (√(n : ℝ))⁻¹ • ∑ i, psiL1 P (x i)‖} := by
    ext x
    rw [mem_ofPred_eq, mem_ofPred_eq, effInt_smul_genLorenzL1_empCdf_sub hFint n]
  rw [hset, ← measure_restrictN_preimage P n hS]
  refine congrArg _ (Set.ext fun ω => ?_)
  simp only [mem_ofPred_eq, mem_preimage]
  rw [hiqΦ n ω, hlinΦ n ω]

/-- The asymptotically linear representation, second part: the central limit theorem for
`n^{-1/2} ∑_i Φ(ψ_{X_i})` transfers from the canonical sequence to the samples, for a continuous
linear `Φ` on `L¹(0, 1)`. -/
theorem wIntegral_clt_of_canon {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] (Φ : Lp ℝ 1 unifP →L[ℝ] E) (hW : CondW P) (ν : Measure E)
    [IsProbabilityMeasure ν]
    (hlin : TendstoInDistribution (fun n (ω : ℕ → ℝ) => Φ (linL1 P (fun i => ω i) n))
      atTop id (fun _ => canonP P) ν) :
    TendstoInDistribution (fun (n : ℕ) (x : Fin n → ℝ) =>
      (√(n : ℝ))⁻¹ • ∑ i, Φ (psiL1 P (x i)))
      atTop id (fun n => sampleLaw P n) ν := by
  have hcont : ∀ n : ℕ, Continuous fun x : Fin n → ℝ =>
      (√(n : ℝ))⁻¹ • ∑ i, Φ (psiL1 P (x i)) := fun n =>
    (continuous_finsetSum _ fun i _ => Φ.continuous.comp
      ((psiL1_props hW).1.comp (continuous_apply i))).const_smul ((√(n : ℝ))⁻¹)
  refine (tendstoInDistribution_canon_iff P _ (fun n => (hcont n).measurable) ν).mp ?_
  have he : (fun (n : ℕ) (ω : ℕ → ℝ) =>
      (√(n : ℝ))⁻¹ • ∑ i, Φ (psiL1 P (restrictN n ω i))) = fun n ω =>
      Φ (linL1 P (fun i => ω i) n) := by
    funext n ω
    rw [linL1, Finset.sum_range, map_smul, map_sum]
    rfl
  rw [he]
  exact hlin

end Canon

/-! ### The theorems -/

/-- `primL1` applied to the hypotheses of `asympLin_regular_efficient` in `L¹(0, 1)`: efficiency in
`A(0, 1)` from asymptotic linearity in `L¹(0, 1)`, the central limit theorem in `A(0, 1)`, and
(W) with `E K(X)² < ∞`. -/
theorem wIntegral_alex_of_L1 (P : Measure ℝ) [IsProbabilityMeasure P]
    (hK : MemLp (fun x => intSurvivalFn (cdf P) x) 2 P)
    (hi : ∀ ε > 0, Tendsto (fun n : ℕ => sampleLaw P n {x | ε ≤
      ‖√(n : ℝ) • (genLorenzL1 (empCdf (finSeq x) n) - genLorenzL1 (cdf P)) -
        (√(n : ℝ))⁻¹ • ∑ i, psiL1 P (x i)‖})
      atTop (𝓝 0))
    (ν : Measure C(unitInterval, ℝ)) [IsProbabilityMeasure ν]
    (hii : TendstoInDistribution (fun (n : ℕ) (x : Fin n → ℝ) =>
      (√(n : ℝ))⁻¹ • ∑ i, primL1 (psiL1 P (x i)))
      atTop id (fun n => sampleLaw P n) ν) :
    IsRegular P (fun R => primL1 (genLorenzL1 (cdf R)))
      (fun n x => primL1 (genLorenzL1 (empCdf (finSeq x) n))) ν ∧
    IsEfficient P (fun R => primL1 (genLorenzL1 (cdf R)))
      (fun n x => primL1 (genLorenzL1 (empCdf (finSeq x) n))) := by
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  set hW : CondW P := condW_of_memLp_intSurvivalFn_id hK
  have hFint : IntegrableOn (intQuantileFn (cdf P)) (Ioo 0 1) :=
    (integrableOn_intQuantileFn_cdf_iff hW.1).mpr hW.2
  obtain ⟨hψc, hψi, hψ0, -⟩ := psiL1_props hW
  have hψ2 := wIntegral_memLp_psiL1 hK
  have hψ0' : ∫ x, primL1 (psiL1 P x) ∂P = 0 := by
    calc ∫ x, primL1 (psiL1 P x) ∂P
        = ∫ x, primL1 (psiL1 P x) ∂P := rfl
      _ = primL1 (∫ x, psiL1 P x ∂P) := primL1.integral_comp_comm hψi
      _ = 0 := by rw [hψ0, map_zero]
  have hi' : ∀ ε > 0, Tendsto (fun n : ℕ => sampleLaw P n {x | ε ≤
      ‖√(n : ℝ) • (primL1 (genLorenzL1 (empCdf (finSeq x) n)) - primL1 (genLorenzL1 (cdf P))) -
        (√(n : ℝ))⁻¹ • ∑ i, primL1 (psiL1 P (x i))‖}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hi ε hε)
      (fun _ => bot_le) fun n => measure_mono fun x hx => ?_
    simp only [mem_ofPred_eq] at hx ⊢
    have he : √(n : ℝ) • (primL1 (genLorenzL1 (empCdf (finSeq x) n)) - primL1 (genLorenzL1 (cdf P))) -
        (√(n : ℝ))⁻¹ • ∑ i, primL1 (psiL1 P (x i)) =
        primL1 (√(n : ℝ) • (genLorenzL1 (empCdf (finSeq x) n) - genLorenzL1 (cdf P)) -
          (√(n : ℝ))⁻¹ • ∑ i, psiL1 P (x i)) := by
      simp only [map_sub, map_smul, map_sum]
    rw [he] at hx
    exact hx.trans (norm_primL1_apply_le _)
  have hiii' : ∀ h, BddScore P h →
      Tendsto (fun t : ℝ => t⁻¹ • (primL1 (genLorenzL1 (cdf (tilt P h t))) -
        primL1 (genLorenzL1 (cdf P)))) (𝓝[≠] 0)
        (𝓝 (∫ x, h x • primL1 (psiL1 P x) ∂P)) := by
    intro h hh
    obtain ⟨C, hC⟩ := hh.2.1
    have hint := (effInt_integral_smul_psiL1_ae_eq hW hh.1 hC).1
    have he : ∫ x, h x • primL1 (psiL1 P x) ∂P =
        primL1 (∫ x, h x • psiL1 P x ∂P) := by
      rw [← primL1.integral_comp_comm hint]
      simp only [map_smul]
    rw [he]
    refine ((primL1.continuous.tendsto _).comp (wIntegral_tendsto_genLorenzL1_tilt hW hh)).congr
      fun t => ?_
    simp only [Function.comp_apply, map_smul, map_sub]
  have hA := asympLin_regular_efficient P (fun R => primL1 (genLorenzL1 (cdf R)))
    (fun x => primL1 (psiL1 P x))
    (primL1.continuous.comp hψc).measurable (primL1.comp_memLp' hψ2) hψ0'
    (fun n x => primL1 (genLorenzL1 (empCdf (finSeq x) n)))
    (fun n => primL1.continuous.measurable.comp (effInt_measurable_genLorenzL1_empCdf hFint n)) hi'
    ν hii hiii'
  exact ⟨hA.2.2.2.1, hA.2.2.2.2.1⟩

/-- **Efficiency in `L¹(0, 1)` and `A(0, 1)` without a finite mean.** Under (L) and (R2), with no finite mean,
`GL_n` is efficient for `GL_P` in `L¹(0, 1)` and in `A(0, 1)`, regular with the Gaussian limit `ν`
(the limit of `primitive_l1`, mapped by `primL1` in `A(0, 1)`), and asymptotically linear
with influence function `ψ_x = psiL1`. -/
theorem efficiency_integral_W (P : Measure ℝ) [IsProbabilityMeasure P]
    (h2 : LeftSecondMoment P) (hC2 : CondC2 P) :
    IsEfficient P (fun R => genLorenzL1 (cdf R)) (fun n x => genLorenzL1 (empCdf (finSeq x) n)) ∧
    IsEfficient P (fun R => primL1 (genLorenzL1 (cdf R)))
      (fun n x => primL1 (genLorenzL1 (empCdf (finSeq x) n))) ∧
    (∃ ν : Measure (Lp ℝ 1 unifP), ∃ _ : IsGaussian ν,
      IsRegular P (fun R => genLorenzL1 (cdf R)) (fun n x => genLorenzL1 (empCdf (finSeq x) n)) ν ∧
      IsRegular P (fun R => primL1 (genLorenzL1 (cdf R)))
        (fun n x => primL1 (genLorenzL1 (empCdf (finSeq x) n))) (ν.map primL1) ∧
      ∀ b : StrongDual ℝ (Lp ℝ 1 unifP), ν.map b = gaussianReal 0
        (∫ x, b (psiL1 P x) ^ 2 ∂P).toNNReal) ∧
    ∀ ε > 0, Tendsto (fun n : ℕ => sampleLaw P n {x | ε ≤
      ‖√(n : ℝ) • (genLorenzL1 (empCdf (finSeq x) n) - genLorenzL1 (cdf P)) -
        (√(n : ℝ))⁻¹ • ∑ i, psiL1 P (x i)‖})
      atTop (𝓝 0) := by
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  have hW : CondW P := condW_of_condC2 h2 hC2
  have hK : MemLp (fun x => intSurvivalFn (cdf P) x) 2 P :=
    memLp_intSurvivalFn_iff_id.mpr ⟨h2, condC2_imp_condC3 hC2⟩
  have hFint : IntegrableOn (intQuantileFn (cdf P)) (Ioo 0 1) :=
    (integrableOn_intQuantileFn_cdf_iff hW.1).mpr hW.2
  obtain ⟨hψc, -, hψ0, -⟩ := psiL1_props hW
  have hψ2 : MemLp (psiL1 P) 2 P := wIntegral_memLp_psiL1 hK
  -- the canonical sequence
  have hcan := iidSample_canonP P
  obtain ⟨-, ν, hG, -, hconv⟩ := primitive_l1 hcan h2 hC2
  have hD := tendstoInMeasure_iqProcL1_sub_linL1 hcan hW hC2
  have hlin : TendstoInDistribution (fun n (ω : ℕ → ℝ) => linL1 P (fun i => ω i) n) atTop id
      (fun _ => canonP P) ν :=
    tendstoInDistribution_of_sub_tendstoInMeasure hconv hD fun n =>
      (measurable_linL1 hcan.measurable hW n).aemeasurable
  have hi := wIntegral_al_of_canon hW hD
  have hii : TendstoInDistribution (fun (n : ℕ) (x : Fin n → ℝ) =>
      (√(n : ℝ))⁻¹ • ∑ i, psiL1 P (x i)) atTop id (fun n => sampleLaw P n) ν :=
    wIntegral_clt_of_canon (ContinuousLinearMap.id ℝ _) hW ν hlin
  have hL1 := asympLin_regular_efficient P (fun R => genLorenzL1 (cdf R)) (psiL1 P)
    hψc.measurable hψ2 hψ0 (fun n x => genLorenzL1 (empCdf (finSeq x) n))
    (effInt_measurable_genLorenzL1_empCdf hFint) hi ν hii
    (fun h hh => wIntegral_tendsto_genLorenzL1_tilt hW hh)
  -- `A(0, 1)`
  have : IsProbabilityMeasure (ν.map primL1) :=
    (Measure.isProbabilityMeasure_map_iff primL1.continuous.measurable.aemeasurable).mpr
      inferInstance
  have hii' : TendstoInDistribution (fun (n : ℕ) (x : Fin n → ℝ) =>
      (√(n : ℝ))⁻¹ • ∑ i, primL1 (psiL1 P (x i))) atTop id
      (fun n => sampleLaw P n) (ν.map primL1) := by
    refine wIntegral_clt_of_canon primL1 hW (ν.map primL1) ?_
    exact Core.tendstoInDistribution_map_id (hlin.continuous_comp primL1.continuous)
  have hA := wIntegral_alex_of_L1 P hK hi (ν.map primL1) hii'
  exact ⟨hL1.2.2.2.2.1, hA.2, ⟨ν, hG, hL1.2.2.2.1, hA.1, hL1.2.1⟩, hi⟩

/-- **Efficiency in `A(0, 1)` without a finite mean.** Under `E K(X)² < ∞` (equivalently (L) and (R3)), with no finite mean,
`GL_n` is efficient for `GL_P` in `A(0, 1)`, regular with a centered Gaussian limit `ν`
concentrated on `C₀([0, 1])`, and asymptotically linear in `L¹(0, 1)` with influence function
`ψ_x = psiL1` (hence in `A(0, 1)` with `primL1 ∘ ψ`). The proof goes through
`primitive_alexiewicz`. -/
theorem efficiency_alex_W
    (P : Measure ℝ) [IsProbabilityMeasure P] (hK : MemLp (fun x => intSurvivalFn (cdf P) x) 2 P) :
    IsEfficient P (fun R => primL1 (genLorenzL1 (cdf R)))
      (fun n x => primL1 (genLorenzL1 (empCdf (finSeq x) n))) ∧
    (∃ ν : Measure C(unitInterval, ℝ), ∃ _ : IsGaussian ν, (∀ᵐ g ∂ν, g 0 = 0) ∧
      IsRegular P (fun R => primL1 (genLorenzL1 (cdf R)))
        (fun n x => primL1 (genLorenzL1 (empCdf (finSeq x) n))) ν) ∧
    ∀ ε > 0, Tendsto (fun n : ℕ => sampleLaw P n {x | ε ≤
      ‖√(n : ℝ) • (genLorenzL1 (empCdf (finSeq x) n) - genLorenzL1 (cdf P)) -
        (√(n : ℝ))⁻¹ • ∑ i, psiL1 P (x i)‖})
      atTop (𝓝 0) := by
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  have hW : CondW P := condW_of_memLp_intSurvivalFn_id hK
  have hcan := iidSample_canonP P
  have hKQ : MemLp (fun ω : ℕ → ℝ => intSurvivalFn (cdf P) (ω 0)) 2 (canonP P) := by
    have h1 : MemLp (fun x => intSurvivalFn (cdf P) x) 2 ((canonP P).map fun ω => ω 0) := by
      rw [map_coord_canonP]
      exact hK
    exact (memLp_map_measure_iff
      (isCDF_cdf P).continuous_intSurvivalFn.aestronglyMeasurable
      (hcan.measurable 0).aemeasurable).mp h1
  obtain ⟨hiff, -, ν, hG, -, hzero, hconv, -, -⟩ := primitive_alexiewicz hcan hKQ
  have hC3 := (hiff.mp hKQ).2
  have hD := tendstoInMeasure_iqProcL1_sub_linL1_of_C3 hcan hW hC3
  have hDA : TendstoInMeasure (canonP P) (fun n (ω : ℕ → ℝ) =>
      primL1 (iqProcL1 P (fun i => ω i) n) - primL1 (linL1 P (fun i => ω i) n))
      atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm] at hD ⊢
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hD ε hε)
      (fun n => bot_le) (fun n => measure_mono fun ω hω => ?_)
    simp only [mem_ofPred_eq, sub_zero] at hω ⊢
    rw [← map_sub] at hω
    exact hω.trans (norm_primL1_apply_le _)
  have hlinA : TendstoInDistribution (fun n (ω : ℕ → ℝ) =>
      primL1 (linL1 P (fun i => ω i) n)) atTop id (fun _ => canonP P) ν :=
    tendstoInDistribution_of_sub_tendstoInMeasure hconv hDA fun n =>
      (primL1.continuous.measurable.comp (measurable_linL1 hcan.measurable hW n)).aemeasurable
  have hi := wIntegral_al_of_canon hW hD
  have hii := wIntegral_clt_of_canon primL1 hW ν hlinA
  have hA := wIntegral_alex_of_L1 P hK hi ν hii
  exact ⟨hA.2, ⟨ν, hG, hzero, hA.1⟩, hi⟩

/-- **Efficiency in `L¹(0, 1)` and `A(0, 1)` under a finite mean**: under `E|X₁| < ∞` and
`E X₋² < ∞`, `GL_n` is efficient in `L¹(0, 1)` and in `A(0, 1)` and asymptotically linear with
influence function `psiL1 P`. A corollary of `efficiency_integral_W`, since `E|X| < ∞` implies
(R2). -/
theorem efficiency_integral_reg (P : Measure ℝ) [IsProbabilityMeasure P] (hP1 : Integrable id P)
    (h2 : LeftSecondMoment P) :
    IsEfficient P (fun R => genLorenzL1 (cdf R)) (fun n x => genLorenzL1 (empCdf (finSeq x) n)) ∧
    IsEfficient P (fun R => primL1 (genLorenzL1 (cdf R)))
      (fun n x => primL1 (genLorenzL1 (empCdf (finSeq x) n))) ∧
    ∀ ε > 0, Tendsto (fun n : ℕ => sampleLaw P n {x | ε ≤
      ‖√(n : ℝ) • (genLorenzL1 (empCdf (finSeq x) n) - genLorenzL1 (cdf P)) -
        (√(n : ℝ))⁻¹ • ∑ i, psiL1 P (x i)‖})
      atTop (𝓝 0) := by
  obtain ⟨h1, h2', -, h3⟩ := efficiency_integral_W P h2 (condC2_of_integrable hP1)
  exact ⟨h1, h2', h3⟩

/-- **Continuous linear functionals** of `GL_P` in `L¹(0, 1)` and in `A(0, 1)` under (L) and (R2). -/
theorem efficiency_functional_integral_W (P : Measure ℝ) [IsProbabilityMeasure P]
    (h2 : LeftSecondMoment P) (hC2 : CondC2 P) :
    (∀ b : StrongDual ℝ (Lp ℝ 1 unifP),
      IsEfficient P (fun R => b (genLorenzL1 (cdf R)))
        (fun n x => b (genLorenzL1 (empCdf (finSeq x) n)))) ∧
    ∀ b : StrongDual ℝ C(unitInterval, ℝ),
      IsEfficient P (fun R => b (primL1 (genLorenzL1 (cdf R))))
        (fun n x => b (primL1 (genLorenzL1 (empCdf (finSeq x) n)))) := by
  obtain ⟨h1, h2, -⟩ := efficiency_integral_W P h2 hC2
  exact ⟨fun b => h1.comp_dual b, fun b => h2.comp_dual b⟩

/-- **Continuous linear functionals** of `GL_P` in `A(0, 1)` under `E K(X)² < ∞`. -/
theorem efficiency_functional_alex_W
    (P : Measure ℝ) [IsProbabilityMeasure P] (hK : MemLp (fun x => intSurvivalFn (cdf P) x) 2 P)
    (b : StrongDual ℝ C(unitInterval, ℝ)) :
    IsEfficient P (fun R => b (primL1 (genLorenzL1 (cdf R))))
      (fun n x => b (primL1 (genLorenzL1 (empCdf (finSeq x) n)))) :=
  (efficiency_alex_W P hK).1.comp_dual b

/-! ### The area under `E K(X)² < ∞` -/

section Area

variable {P : Measure ℝ} [IsProbabilityMeasure P]

/-- `∫_0^1 ψ_x = K(x) - E K(X)` under (W) (`effFun_integral_psiL1` without a finite mean). -/
theorem wIntegral_integral_psiL1 (hW : CondW P) (x : ℝ) :
    effInt_setIntL1 univ (psiL1 P x) =
      intSurvivalFn (cdf P) x - ∫ y, intSurvivalFn (cdf P) y ∂P := by
  set ι : Lp ℝ 1 unifP →L[ℝ] ℝ := effInt_setIntL1 univ with hι
  set K := intSurvivalFn (cdf P) with hK
  have hF := isCDF_cdf (μ := P)
  have hcoe : ∀ x, (psiL1 P x : ℝ → ℝ) =ᵐ[unifP] psiL P x := fun x =>
    coeFn_psiL1 hW x
  have hpsi : ∀ x, ∀ u ∈ Ioo (0 : ℝ) 1,
      psiL P x u = phiL (cdf P) x u - meanL (cdf P) u := fun x u hu =>
    (meanL_eq_integral hW.1 hu).2.2.2 x
  have hI : ∀ z, IntegrableOn (phiL (cdf P) z) (Ioo 0 1) := fun z =>
    memLp_one_iff_integrable.mp (memLp_phiL hF z)
  have hdiff : ∀ x y, ι (psiL1 P x) - ι (psiL1 P y) =
      K x - K y := by
    intro x y
    rw [← map_sub, hι, effFun_intL1_apply, hK, ← integral_phiL hF x, ← integral_phiL hF y,
      ← integral_sub (hI x) (hI y)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (psiL1 P x) (psiL1 P y), hcoe x,
      hcoe y, ae_restrict_mem measurableSet_Ioo] with u h0 h1 h2 hu
    rw [h0, Pi.sub_apply, h1, h2, hpsi x u hu, hpsi y u hu]
    ring
  obtain ⟨-, hψi, hψ0, -⟩ := psiL1_props hW
  have hKint : Integrable (fun ω => K ω) P :=
    (integrable_intSurvivalFn_and_endpointPhi_eq hW).1
  have h0 : ∫ ω, ι (psiL1 P ω) ∂P = 0 := by
    rw [ι.integral_comp_comm hψi, hψ0, map_zero]
  have e : ∀ ω, ι (psiL1 P ω) = K ω - K 0 + ι (psiL1 P 0) := fun ω => by
    linarith [hdiff ω 0]
  rw [show (fun ω => ι (psiL1 P ω)) = fun ω => K ω - K 0 + ι (psiL1 P 0) from funext e] at h0
  have hKi' : Integrable (fun ω => K ω - K 0) P := hKint.sub (integrable_const (K 0))
  rw [integral_add hKi' (integrable_const _),
    integral_sub hKint (integrable_const _), integral_const, integral_const] at h0
  simp only [probReal_univ, one_smul] at h0
  linarith [hdiff x 0]

/-- Asymptotic linearity in `L¹(0, 1)` under `E K(X)² < ∞` alone:
on the canonical sequence the remainder vanishes in probability
(`tendstoInMeasure_iqProcL1_sub_linL1_of_C3`). -/
theorem wIntegral_al_of_memLp_intSurvivalFn (hK : MemLp (fun x => intSurvivalFn (cdf P) x) 2 P) :
    ∀ ε > 0, Tendsto (fun n : ℕ => sampleLaw P n {x | ε ≤
      ‖√(n : ℝ) • (genLorenzL1 (empCdf (finSeq x) n) - genLorenzL1 (cdf P)) -
        (√(n : ℝ))⁻¹ • ∑ i, psiL1 P (x i)‖})
      atTop (𝓝 0) := by
  have hW : CondW P := condW_of_memLp_intSurvivalFn_id hK
  exact wIntegral_al_of_canon hW (tendstoInMeasure_iqProcL1_sub_linL1_of_C3 (iidSample_canonP P) hW
    (memLp_intSurvivalFn_iff_id.mp hK).2)

/-- **The area under `E K(X)² < ∞`** (no finite mean):
`S_n = ∫_0^1 GL_n` is regular with limit `N(0, Var K(X))` and efficient for
`S(P) = ∫_0^1 GL_P`, with influence function `K(x) - E K(X)`. -/
theorem efficiency_area_W (P : Measure ℝ) [IsProbabilityMeasure P]
    (hK : MemLp (fun x => intSurvivalFn (cdf P) x) 2 P) :
    IsEfficient P areaS areaEst ∧
    IsRegular P areaS areaEst
      (gaussianReal 0 (Var[fun x => intSurvivalFn (cdf P) x; P]).toNNReal) ∧
    ∀ ε > 0, Tendsto (fun n : ℕ => sampleLaw P n {x | ε ≤
      |√(n : ℝ) * (areaEst n x - areaS P) - (√(n : ℝ))⁻¹ * ∑ i,
        (intSurvivalFn (cdf P) (x i) - ∫ y, intSurvivalFn (cdf P) y ∂P)|}) atTop (𝓝 0) := by
  have hW : CondW P := condW_of_memLp_intSurvivalFn_id hK
  have hFint : IntegrableOn (intQuantileFn (cdf P)) (Ioo 0 1) :=
    (integrableOn_intQuantileFn_cdf_iff hW.1).mpr hW.2
  set ι : Lp ℝ 1 unifP →L[ℝ] ℝ := effInt_setIntL1 univ with hι
  set EK := ∫ y, intSurvivalFn (cdf P) y ∂P with hEK
  set ψR : ℝ → ℝ := fun x => intSurvivalFn (cdf P) x - EK with hψR
  have hi := wIntegral_al_of_memLp_intSurvivalFn hK
  have hψι : ∀ x, ι (psiL1 P x) = ψR x := fun x => wIntegral_integral_psiL1 hW x
  have hθ : ∀ R, areaS R = ι (genLorenzL1 (cdf R)) := fun R => effFun_integral_intQuantileFn _
  have hT : ∀ n x, areaEst n x = ι (genLorenzL1 (empCdf (finSeq x) n)) := fun n x =>
    effFun_integral_intQuantileFn _
  have hKm : Measurable (intSurvivalFn (cdf P)) :=
    (isCDF_cdf (μ := P)).continuous_intSurvivalFn.measurable
  have hψRm : Measurable ψR := hKm.sub_const _
  have hψR2 : MemLp ψR 2 P := hK.sub (memLp_const EK)
  have hKint : Integrable (fun ω => intSurvivalFn (cdf P) ω) P :=
    (integrable_intSurvivalFn_and_endpointPhi_eq hW).1
  have hψR0 : ∫ x, ψR x ∂P = 0 := by
    show ∫ x, (intSurvivalFn (cdf P) x - EK) ∂P = 0
    rw [integral_sub hKint (integrable_const _), integral_const]
    simp [hEK]
  have hTm : ∀ n, Measurable (areaEst n) := fun n => by
    rw [show areaEst n = fun x => ι (genLorenzL1 (empCdf (finSeq x) n)) from funext (hT n)]
    exact ι.continuous.measurable.comp (effInt_measurable_genLorenzL1_empCdf hFint n)
  have hi' : ∀ ε > 0, Tendsto (fun n : ℕ => sampleLaw P n {x | ε ≤
      ‖√(n : ℝ) • (areaEst n x - areaS P) - (√(n : ℝ))⁻¹ • ∑ i, ψR (x i)‖}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hi ε hε)
      (fun _ => bot_le) fun n => measure_mono fun x hx => ?_
    simp only [mem_ofPred_eq] at hx ⊢
    have he : √(n : ℝ) • (areaEst n x - areaS P) - (√(n : ℝ))⁻¹ • ∑ i, ψR (x i) =
        ι (√(n : ℝ) • (genLorenzL1 (empCdf (finSeq x) n) - genLorenzL1 (cdf P)) -
          (√(n : ℝ))⁻¹ • ∑ i, psiL1 P (x i)) := by
      simp only [map_sub, map_smul, map_sum, hψι, hT, hθ]
    rw [he] at hx
    exact hx.trans (effFun_norm_intL1_le _)
  have hii' : TendstoInDistribution (fun (n : ℕ) (x : Fin n → ℝ) =>
      (√(n : ℝ))⁻¹ • ∑ i, ψR (x i)) atTop id (fun n => sampleLaw P n)
      (gaussianReal 0 (Var[fun ω : ℕ → ℝ => ψR (ω 0); canonP P]).toNNReal) := by
    simpa only [smul_eq_mul] using level_clt_sample P ψR hψRm hψR2 hψR0
  have hiii' : ∀ h, BddScore P h →
      Tendsto (fun t : ℝ => t⁻¹ • (areaS (tilt P h t) - areaS P)) (𝓝[≠] 0)
        (𝓝 (∫ x, h x • ψR x ∂P)) := by
    intro h hh
    obtain ⟨C, hC⟩ := hh.2.1
    have hint := (effInt_integral_smul_psiL1_ae_eq hW hh.1 hC).1
    have he : ∫ x, h x • ψR x ∂P = ι (∫ x, h x • psiL1 P x ∂P) := by
      rw [← ι.integral_comp_comm hint]
      simp only [map_smul, hψι]
    rw [he]
    refine ((ι.continuous.tendsto _).comp (wIntegral_tendsto_genLorenzL1_tilt hW hh)).congr
      fun t => ?_
    simp only [Function.comp_apply, map_smul, map_sub, hθ]
  obtain ⟨-, hmarg, -, hreg, heff, -⟩ := asympLin_regular_efficient P areaS ψR hψRm hψR2 hψR0
    areaEst hTm hi' _ hii' hiii'
  have hV : gaussianReal 0 (Var[fun ω : ℕ → ℝ => ψR (ω 0); canonP P]).toNNReal =
      gaussianReal 0 (Var[fun x => intSurvivalFn (cdf P) x; P]).toNNReal := by
    have h1 := hmarg (ContinuousLinearMap.id ℝ ℝ)
    simp only [ContinuousLinearMap.coe_id', Measure.map_id, ContinuousLinearMap.id_apply] at h1
    rw [h1, variance_eq_integral hKm.aemeasurable]
  refine ⟨heff, isRegular_congr_law hV hreg, fun ε hε => ?_⟩
  simpa only [Real.norm_eq_abs, smul_eq_mul, hψR] using hi' ε hε

end Area

/-! ### `E K(X)² < ∞` is necessary for differentiability along bounded tilts -/

section Necessity

variable {P : Measure ℝ} [IsProbabilityMeasure P]

/-- Under (W), `∫_0^1 P[hψ] = P[h (K - E K)]`. -/
theorem wIntegral_setInt_integral_smul_psiL1 (hW : CondW P) {h : ℝ → ℝ} (hh : BddScore P h) :
    effInt_setIntL1 univ (∫ x, h x • psiL1 P x ∂P) =
      ∫ x, (intSurvivalFn (cdf P) x - ∫ y, intSurvivalFn (cdf P) y ∂P) * h x ∂P := by
  obtain ⟨C, hC⟩ := hh.2.1
  have hint := (effInt_integral_smul_psiL1_ae_eq hW hh.1 hC).1
  rw [← (effInt_setIntL1 univ).integral_comp_comm hint]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [map_smul, wIntegral_integral_psiL1 hW x, smul_eq_mul, mul_comm]

/-- The area influence function `K - E K` satisfies the hypotheses of
`exists_bddScore_lt_abs_integral_mul` under (W). -/
theorem wIntegral_kfun_centered (hW : CondW P) :
    Measurable (fun x => intSurvivalFn (cdf P) x - ∫ y, intSurvivalFn (cdf P) y ∂P) ∧
    Integrable (fun x => intSurvivalFn (cdf P) x - ∫ y, intSurvivalFn (cdf P) y ∂P) P ∧
    ∫ x, (intSurvivalFn (cdf P) x - ∫ y, intSurvivalFn (cdf P) y ∂P) ∂P = 0 := by
  have hKm : Measurable (intSurvivalFn (cdf P)) :=
    (isCDF_cdf (μ := P)).continuous_intSurvivalFn.measurable
  have hKint : Integrable (fun ω => intSurvivalFn (cdf P) ω) P :=
    (integrable_intSurvivalFn_and_endpointPhi_eq hW).1
  refine ⟨hKm.sub_const _, hKint.sub (integrable_const _), ?_⟩
  show ∫ x, (intSurvivalFn (cdf P) x - ∫ y, intSurvivalFn (cdf P) y ∂P) ∂P = 0
  rw [integral_sub hKint (integrable_const _), integral_const]
  simp

/-- From `C`-boundedness of `h ↦ P[h (K - E K)]` on `𝓗` to `E K(X)² < ∞`. -/
theorem wIntegral_memLp_intSurvivalFn_of_bound (hW : CondW P) {C : ℝ}
    (hb : ∀ h, BddScore P h →
      |∫ x, (intSurvivalFn (cdf P) x - ∫ y, intSurvivalFn (cdf P) y ∂P) * h x ∂P| ≤
        C * √(∫ x, h x ^ 2 ∂P)) :
    MemLp (fun x => intSurvivalFn (cdf P) x) 2 P := by
  obtain ⟨hφm, hφ1, hφ0⟩ := wIntegral_kfun_centered hW
  by_contra hK
  have hφ2 : ¬ MemLp (fun x => intSurvivalFn (cdf P) x - ∫ y, intSurvivalFn (cdf P) y ∂P) 2 P :=
    fun h2 => hK (by
      have e : (fun x => intSurvivalFn (cdf P) x) = fun x =>
          (intSurvivalFn (cdf P) x - ∫ y, intSurvivalFn (cdf P) y ∂P) + ∫ y, intSurvivalFn (cdf P) y ∂P := by
        funext x
        ring
      rw [e]
      exact h2.add (memLp_const _))
  obtain ⟨h, hh, hlt⟩ := exists_bddScore_lt_abs_integral_mul hφm hφ1 hφ0 hφ2 C
  linarith [hb h hh]

/-- **Necessity in `L¹(0, 1)`**: under (W), if `GL` is differentiable along bounded tilts in
`L¹(0, 1)` (with any derivative), then `E K(X)² < ∞`. -/
theorem wIntegral_memLp_intSurvivalFn_of_diffAlongTilts (hW : CondW P) {θdot : (ℝ → ℝ) → Lp ℝ 1 unifP}
    (hd : DiffAlongTilts P (fun R => genLorenzL1 (cdf R)) θdot) :
    MemLp (fun x => intSurvivalFn (cdf P) x) 2 P := by
  obtain ⟨C, hC⟩ := hd.2.2.1
  refine wIntegral_memLp_intSurvivalFn_of_bound hW (C := C) fun h hh => ?_
  have he : θdot h = ∫ x, h x • psiL1 P x ∂P :=
    tendsto_nhds_unique (hd.2.2.2 h hh) (wIntegral_tendsto_genLorenzL1_tilt hW hh)
  rw [← wIntegral_setInt_integral_smul_psiL1 hW hh, ← he, ← Real.norm_eq_abs]
  exact (effFun_norm_intL1_le _).trans (hC h hh)

/-- **Necessity in `A(0, 1)`**: under (W), if `GL` is differentiable along bounded tilts in
`A(0, 1)` (with any derivative), then `E K(X)² < ∞`. -/
theorem wIntegral_memLp_intSurvivalFn_of_diffAlongTilts_alex (hW : CondW P)
    {θdot : (ℝ → ℝ) → C(unitInterval, ℝ)}
    (hd : DiffAlongTilts P (fun R => primL1 (genLorenzL1 (cdf R))) θdot) :
    MemLp (fun x => intSurvivalFn (cdf P) x) 2 P := by
  obtain ⟨C, hC⟩ := hd.2.2.1
  refine wIntegral_memLp_intSurvivalFn_of_bound hW (C := C) fun h hh => ?_
  have hlim : Tendsto (fun t : ℝ => t⁻¹ • (primL1 (genLorenzL1 (cdf (tilt P h t))) -
      primL1 (genLorenzL1 (cdf P)))) (𝓝[≠] 0)
      (𝓝 (primL1 (∫ x, h x • psiL1 P x ∂P))) :=
    ((primL1.continuous.tendsto _).comp (wIntegral_tendsto_genLorenzL1_tilt hW hh)).congr fun t => by
      simp only [Function.comp_apply, map_smul, map_sub]
  have he : θdot h = primL1 (∫ x, h x • psiL1 P x ∂P) :=
    tendsto_nhds_unique (hd.2.2.2 h hh) hlim
  have h1 : primL1 (∫ x, h x • psiL1 P x ∂P) 1 =
      effInt_setIntL1 univ (∫ x, h x • psiL1 P x ∂P) := by
    rw [primL1_apply, effFun_intL1_apply]
    all_goals rfl
  rw [← wIntegral_setInt_integral_smul_psiL1 hW hh, ← h1, ← he, ← Real.norm_eq_abs]
  exact (ContinuousMap.norm_coe_le_norm _ _).trans (hC h hh)

/-- Under (W), `GL` is differentiable along bounded tilts in `L¹(0, 1)` iff `E K(X)² < ∞`. -/
theorem wIntegral_exists_diffAlongTilts_iff (hW : CondW P) :
    (∃ θdot : (ℝ → ℝ) → Lp ℝ 1 unifP, DiffAlongTilts P (fun R => genLorenzL1 (cdf R)) θdot) ↔
      MemLp (fun x => intSurvivalFn (cdf P) x) 2 P :=
  ⟨fun ⟨_, hd⟩ => wIntegral_memLp_intSurvivalFn_of_diffAlongTilts hW hd,
    fun hK => ⟨_, wIntegral_diffAlongTilts_genLorenzL1 hK⟩⟩

end Necessity

end QuantileProcess.IntegratedQuantile
