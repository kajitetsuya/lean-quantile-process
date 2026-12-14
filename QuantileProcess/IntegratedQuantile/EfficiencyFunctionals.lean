/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.EfficiencyUniform
import QuantileProcess.IntegratedQuantile.EfficiencyIntegral
import QuantileProcess.IntegratedQuantile.TailsKMoment

/-!
# Continuous linear functionals

If `T_n` is an efficient estimator of `θ` in `B`, then for every `b* ∈ B*`, `b* T_n` is an
efficient estimator of `b* θ` in `ℝ` (`IsEfficient.comp_dual`): the derivative is `b* θ̇`, the
limit is `b* V`, and `‖(b*θ̇)* c‖² = c² ‖θ̇* b*‖²`. Hence, under the hypotheses of
`efficiency_uniform_reg` or `efficiency_integral_W`, every `b* GL_n` is efficient
(`efficiency_functional_uniform_reg` in `EfficiencyWReg`, `efficiency_functional_integral_W` in
`EfficiencyWIntegral`). The area `S(P) = ∫_0^1 GL_P = ∫_0^1 (1 - u) Q(u) du` is estimated
efficiently by `S_n = ∫_0^1 GL_n` under `E K(X)² < ∞`, with influence function `K(x) - E K(X₁)`
and limit `N(0, Var K(X₁))` (`efficiency_area_W`).
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core QuantileProcess.External

/-! ### The second moment of `K(X)` for a law -/

/-- `E[K(X)²] < ∞` iff `E[X₋²] < ∞` and (R3), for the law `P` itself. -/
theorem memLp_intSurvivalFn_iff_id {P : Measure ℝ} [IsProbabilityMeasure P] :
    MemLp (intSurvivalFn (cdf P)) 2 P ↔ LeftSecondMoment P ∧ CondC3 P := by
  simpa only [Measure.map_id, id] using memLp_intSurvivalFn_iff (P := P) measurable_id

/-- Under `E|X| < ∞`, `E[K(X)²] < ∞` iff `E[X₋²] < ∞`, for the law `P` itself. -/
theorem memLp_intSurvivalFn_iff_of_integrable_id {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP1 : Integrable id P) : MemLp (intSurvivalFn (cdf P)) 2 P ↔ LeftSecondMoment P := by
  simpa only [Measure.map_id, id] using memLp_intSurvivalFn_iff_of_integrable measurable_id hP1

/-- The continuous mapping theorem with the limit written as an image law. -/
theorem effFun_tendstoInDistribution_map {E F : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {X : ∀ n, Ω n → E}
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {L : Measure E}
    [IsProbabilityMeasure L] {g : E → F} (hg : Continuous g) [IsProbabilityMeasure (L.map g)]
    (h : TendstoInDistribution X atTop id μ L) :
    TendstoInDistribution (fun n => g ∘ X n) atTop id μ (L.map g) := by
  have h' := h.continuous_comp hg
  refine ⟨h'.forall_aemeasurable, aemeasurable_id, ?_⟩
  convert h'.tendsto using 3
  refine congrArg _ (Subtype.ext ?_)
  show Measure.map id (Measure.map g L) = Measure.map (g ∘ id) L
  rw [Measure.map_id, Function.comp_id]

/-- A continuous linear functional on `ℝ` is multiplication by its value at `1`. -/
theorem effFun_dual_real_apply (b : StrongDual ℝ ℝ) (t : ℝ) : b t = b 1 * t := by
  have := b.map_smul t 1
  simp only [smul_eq_mul, mul_one] at this
  rw [this, mul_comm]

/-- `‖(b* θ̇)* c‖² = c² ‖θ̇* b*‖²`. -/
theorem effFun_adjNormSq_comp {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (P : Measure ℝ) (θdot : (ℝ → ℝ) → B) (b : StrongDual ℝ B) (b' : StrongDual ℝ ℝ) :
    adjNormSq P (fun h => b (θdot h)) b' = b' 1 ^ 2 * adjNormSq P θdot b := by
  unfold adjNormSq
  rw [Real.mul_iSup_of_nonneg (sq_nonneg _)]
  congr 1
  funext h
  rw [effFun_dual_real_apply b']
  ring

/-- **Linear functionals of an efficient estimator are efficient.** -/
theorem _root_.QuantileProcess.Core.IsEfficient.comp_dual {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [MeasurableSpace B] [BorelSpace B] {P : Measure ℝ} [IsProbabilityMeasure P]
    {θ : Measure ℝ → B} {T : ∀ n, (Fin n → ℝ) → B} (h : IsEfficient P θ T)
    (b : StrongDual ℝ B) : IsEfficient P (fun R => b (θ R)) (fun n x => b (T n x)) := by
  obtain ⟨θdot, ⟨hadd, hsmul, ⟨C, hC⟩, hlim⟩, L, hL, hreg, hmarg⟩ := h
  have : IsProbabilityMeasure (L.map b) :=
    (Measure.isProbabilityMeasure_map_iff b.continuous.measurable.aemeasurable).mpr hL
  refine ⟨fun h => b (θdot h), ⟨fun h g hh hg => by simp only [hadd h g hh hg, map_add],
    fun c h hh => by simp only [hsmul c h hh, map_smul], ⟨‖b‖ * C, fun h hh => ?_⟩, fun h hh => ?_⟩,
    L.map b, inferInstance, ⟨fun n => b.continuous.measurable.comp (hreg.1 n), fun h hh => ?_⟩,
    fun b' => ?_⟩
  · calc ‖b (θdot h)‖ ≤ ‖b‖ * ‖θdot h‖ := b.le_opNorm _
      _ ≤ ‖b‖ * (C * √(∫ x, h x ^ 2 ∂P)) := mul_le_mul_of_nonneg_left (hC h hh) (norm_nonneg _)
      _ = ‖b‖ * C * √(∫ x, h x ^ 2 ∂P) := by ring
  · refine ((b.continuous.tendsto _).comp (hlim h hh)).congr fun n => ?_
    simp only [Function.comp_apply, map_smul, map_sub]
  · have he : (fun (n : ℕ) (x : Fin n → ℝ) => √(n : ℝ) • (b (T n x) - b (θ (pathLaw P h n)))) =
        fun (n : ℕ) => b ∘ fun x => √(n : ℝ) • (T n x - θ (pathLaw P h n)) := by
      funext n x
      simp only [Function.comp_apply, map_smul, map_sub]
    show TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → ℝ) => √(n : ℝ) • (b (T n x) - b (θ (pathLaw P h n)))) atTop id
      (fun n => sampleLaw (pathLaw P h n) n) (L.map b)
    rw [he]
    exact effFun_tendstoInDistribution_map b.continuous (hreg.2 h hh)
  · have hcomp : (b' ∘ b) = (fun t => b' 1 * t) ∘ b := funext fun y => effFun_dual_real_apply b' (b y)
    rw [Measure.map_map b'.continuous.measurable b.continuous.measurable, hcomp,
      ← Measure.map_map (measurable_const_mul _) b.continuous.measurable, hmarg b,
      gaussianReal_map_const_mul, mul_zero, effFun_adjNormSq_comp,
      Real.toNNReal_mul (sq_nonneg _)]
    congr 1
    ext
    simp [Real.coe_toNNReal _ (sq_nonneg _)]

/-- The area `S(R) = ∫_0^1 GL_R`. -/
noncomputable def areaS (R : Measure ℝ) : ℝ := ∫ u in Ioo 0 1, intQuantileFn (cdf R) u

/-- The estimator `S_n = ∫_0^1 GL_n`. -/
noncomputable def areaEst (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∫ u in Ioo 0 1, intQuantileFn (empCdf (finSeq x) n) u

/-- `f ↦ ∫_0^1 f` on `L¹(0, 1)`. -/
theorem effFun_intL1_apply (f : Lp ℝ 1 unifP) :
    effInt_setIntL1 univ f = ∫ u in Ioo 0 1, f u := by
  rw [effInt_setIntL1_apply, Measure.restrict_univ]

theorem effFun_norm_intL1_le (f : Lp ℝ 1 unifP) : ‖effInt_setIntL1 univ f‖ ≤ ‖f‖ := by
  rw [effInt_setIntL1_apply, Measure.restrict_univ, L1.norm_eq_integral_norm]
  exact norm_integral_le_integral_norm _

/-- `∫_0^1 J_u G⁻¹ = ∫_0^1 genLorenzL1 G`, also when `J_u G⁻¹` is not integrable (both are `0`). -/
theorem effFun_integral_intQuantileFn (G : ℝ → ℝ) :
    ∫ u in Ioo 0 1, intQuantileFn G u = effInt_setIntL1 univ (genLorenzL1 G) := by
  rw [effFun_intL1_apply]
  by_cases hG : MemLp (intQuantileFn G) 1 unifP
  · exact integral_congr_ae (effInt_coeFn_genLorenzL1 hG).symm
  · have h0 : genLorenzL1 G = 0 := by
      unfold genLorenzL1
      simp only [hG, ↓reduceDIte]
    rw [h0, integral_undef fun hi => hG (memLp_one_iff_integrable.mpr hi),
      integral_congr_ae (Lp.coeFn_zero ℝ 1 unifP)]
    simp

/-- `∫_0^1 ψ_x = K(x) - E K(X₁)`. -/
theorem effFun_integral_psiL1 {P : Measure ℝ} [IsProbabilityMeasure P] (hP1 : Integrable id P)
    (x : ℝ) :
    effInt_setIntL1 univ (psiL1 P x) =
      intSurvivalFn (cdf P) x - ∫ y, intSurvivalFn (cdf P) y ∂P := by
  have hW : CondW P := condW_of_integrable hP1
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
  have e : ∀ ω, ι (psiL1 P ω) =
      K ω - K 0 + ι (psiL1 P 0) := fun ω => by
    linarith [hdiff ω 0]
  rw [show (fun ω => ι (psiL1 P ω)) = fun ω => K ω - K 0 + ι (psiL1 P 0) from funext e] at h0
  have hKi' : Integrable (fun ω => K ω - K 0) P := hKint.sub (integrable_const (K 0))
  rw [integral_add hKi' (integrable_const _),
    integral_sub hKint (integrable_const _), integral_const, integral_const] at h0
  simp only [probReal_univ, one_smul] at h0
  linarith [hdiff x 0]

end QuantileProcess.IntegratedQuantile
