/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.QuantileL1.BridgeBasic

/-!
# `B ∘ F` as a random element of `L¹(ℝ)`

Let `B` be a Brownian bridge and `F` a cdf with `∫ √(F(1 - F)) < ∞`.

* `ae_integrable_bridge`: almost surely `x ↦ B(F(x))` is integrable, since
  `E ∫ |B(F(x))| dx ≤ ∫ √(F(x)(1 - F(x))) dx`.
* `bridgeL1 ω = [B(F(·), ω)] ∈ L¹(ℝ)` (`0` on the null set where it is not integrable), and its
  grid approximations `bridgeStepL1 k ω = ∑_j B(F((j+1)/k), ω) 1_{cell j}`.
* `eLpNorm_bridgeErr`: the `L²(P)` norm of the approximation error at `x` is `√(gridVar F k x)`.
* `aemeasurable_bridgeL1`: `bridgeL1` is a random element (limit in probability of the
  approximations).
* `enorm_charFun_bridge_sub_le`: `‖E e^{i L(B ∘ F)} - e^{-σ²_k(L)/2}‖ ≤ ‖L‖ ∫ √(gridVar F k)`,
  where `σ²_k(L) = gridQuad F k (L ∘ cellL1 k)` is the variance of `L` applied to the approximation.
-/

namespace QuantileProcess.QuantileL1

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core Complex
open scoped ENNReal

variable {F : ℝ → ℝ} {k : ℕ}

/-- `∑_{j, j'} c_j c_{j'} (min(F t_j, F t_{j'}) - F t_j F t_{j'})` with `t_j = (j+1)/k`. -/
noncomputable def gridQuad (F : ℝ → ℝ) (k : ℕ) (c : ℤ → ℝ) : ℝ :=
  ∑ j ∈ gridIdx k, ∑ j' ∈ gridIdx k, c j * c j' *
    (min (F (gridPt k j)) (F (gridPt k j')) - F (gridPt k j) * F (gridPt k j'))

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ → Ω → ℝ} (hB : IsBrownianBridge B P) (hF : IsCDF F)

/-- The grid approximation of `x ↦ B(F(x), ω)`. -/
noncomputable def bridgeStepFn (B : ℝ → Ω → ℝ) (F : ℝ → ℝ) (k : ℕ) (ω : Ω) (x : ℝ) : ℝ :=
  if x ∈ Ico (-(k : ℝ)) k then B (F (gridUp k x)) ω else 0

omit [IsProbabilityMeasure P] in
include hB hF in
theorem measurable_bridgeErr (k : ℕ) :
    Measurable (Function.uncurry fun ω x => B (F x) ω - bridgeStepFn B F k ω x) := by
  have hm := hB.measurable_comp hF
  refine hm.sub ?_
  unfold bridgeStepFn
  refine Measurable.ite (measurableSet_Ico.preimage measurable_snd) ?_ measurable_const
  exact hm.comp (measurable_fst.prodMk ((measurable_gridUp k).comp measurable_snd))

include hB hF in
theorem eLpNorm_bridgeErr (hk : 0 < k) (x : ℝ) :
    eLpNorm (fun ω => B (F x) ω - bridgeStepFn B F k ω x) 2 P =
      ENNReal.ofReal √(gridVar F k x) := by
  have hF01 : ∀ y, F y ∈ Icc (0 : ℝ) 1 := fun y => ⟨hF.nonneg y, hF.le_one y⟩
  by_cases hx : x ∈ Ico (-(k : ℝ)) k
  · have e : (fun ω => B (F x) ω - bridgeStepFn B F k ω x) =
        fun ω => B (F x) ω - B (F (gridUp k x)) ω := by
      funext ω; simp [bridgeStepFn, hx]
    rw [e, eLpNorm_two_eq (Y := fun ω => B (F x) ω - B (F (gridUp k x)) ω)
      ((hB.memLp_two (hF01 x)).sub (hB.memLp_two (hF01 _))),
      hB.integral_sq_sub (hF01 x) (hF01 _) (hF.mono (lt_gridUp hk x).le)]
    simp [gridVar, hx]
  · have e : (fun ω => B (F x) ω - bridgeStepFn B F k ω x) = fun ω => B (F x) ω := by
      funext ω; simp [bridgeStepFn, hx]
    rw [e, eLpNorm_two_eq (Y := fun ω => B (F x) ω) (hB.memLp_two (hF01 x)),
      hB.integral_sq (hF01 x)]
    simp [gridVar, hx]

include hB hF in
theorem eLpNorm_bridge (x : ℝ) :
    eLpNorm (fun ω => B (F x) ω) 2 P = ENNReal.ofReal √(F x * (1 - F x)) := by
  have hF01 : F x ∈ Icc (0 : ℝ) 1 := ⟨hF.nonneg x, hF.le_one x⟩
  rw [eLpNorm_two_eq (Y := fun ω => B (F x) ω) (hB.memLp_two hF01), hB.integral_sq hF01]

include hB hF in
/-- Almost surely `x ↦ B(F(x))` is integrable. -/
theorem ae_integrable_bridge (hPQ : ∫⁻ x, ENNReal.ofReal √(F x * (1 - F x)) < ∞) :
    ∀ᵐ ω ∂P, Integrable (fun x => B (F x) ω) := by
  have hm := hB.measurable_comp hF
  have hbound : ∫⁻ ω, ∫⁻ x, ‖B (F x) ω‖ₑ ∂volume ∂P < ∞ := by
    rw [lintegral_lintegral_swap hm.enorm.aemeasurable]
    refine lt_of_le_of_lt (lintegral_mono fun x => ?_) hPQ
    rw [← eLpNorm_bridge hB hF x]
    exact lintegral_enorm_le_eLpNorm_one.trans (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))
  filter_upwards [ae_lt_top (hm.enorm.lintegral_prod_right' (ν := volume)) hbound.ne] with ω hω
  exact ⟨(hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, hω⟩

open Classical in
/-- `[B(F(·), ω)] ∈ L¹(ℝ)`, and `0` where `B ∘ F` is not integrable. -/
noncomputable def bridgeL1 (B : ℝ → Ω → ℝ) (F : ℝ → ℝ) (ω : Ω) : L1Real :=
  if h : Integrable (fun x => B (F x) ω) then h.toL1 _ else 0

/-- The grid approximation of `bridgeL1`. -/
noncomputable def bridgeStepL1 (B : ℝ → Ω → ℝ) (F : ℝ → ℝ) (k : ℕ) (ω : Ω) : L1Real :=
  stepL1 k fun j => B (F (gridPt k j)) ω

include hB hF in
theorem coeFn_bridgeL1 (hPQ : ∫⁻ x, ENNReal.ofReal √(F x * (1 - F x)) < ∞) :
    ∀ᵐ ω ∂P, (bridgeL1 B F ω : ℝ → ℝ) =ᵐ[volume] fun x => B (F x) ω := by
  filter_upwards [ae_integrable_bridge hB hF hPQ] with ω hω
  rw [bridgeL1, dite_eq_left hω]
  exact Integrable.coeFn_toL1 hω

theorem coeFn_bridgeStepL1 (hk : 0 < k) (ω : Ω) :
    (bridgeStepL1 B F k ω : ℝ → ℝ) =ᵐ[volume] bridgeStepFn B F k ω := by
  filter_upwards [coeFn_stepL1 hk (fun j => B (F (gridPt k j)) ω)] with x hx
  rw [bridgeStepL1, hx, bridgeStepFn]
  rfl

omit [IsProbabilityMeasure P] in
include hB in
theorem measurable_bridgeStepL1 (k : ℕ) : Measurable (bridgeStepL1 B F k) := by
  unfold bridgeStepL1 stepL1
  exact Finset.measurable_sum _ fun j _ => (hB.measurable _).smul_const _

include hB hF in
/-- The approximations converge to `B ∘ F` in probability in `L¹(ℝ)`. -/
theorem tendstoInMeasure_bridgeStepL1 (hPQ : ∫⁻ x, ENNReal.ofReal √(F x * (1 - F x)) < ∞) :
    TendstoInMeasure P (fun k : ℕ => bridgeStepL1 B F (k + 1)) atTop (bridgeL1 B F) := by
  refine tendstoInMeasure_of_ne_top fun ε hε hε' => ?_
  set g : ℕ → Ω → ℝ≥0∞ := fun k ω =>
    ∫⁻ x, ‖B (F x) ω - bridgeStepFn B F (k + 1) ω x‖ₑ with hg
  have hgm : ∀ k, Measurable (g k) := fun k =>
    (measurable_bridgeErr hB hF (k + 1)).enorm.lintegral_prod_right'
  have hle : ∀ k, P {ω | ε ≤ edist (bridgeStepL1 B F (k + 1) ω) (bridgeL1 B F ω)} ≤
      (∫⁻ ω, g k ω ∂P) / ε := by
    intro k
    refine le_trans (measure_mono_ae ?_) (meas_ge_le_lintegral_div (hgm k).aemeasurable
      hε.ne' hε')
    filter_upwards [coeFn_bridgeL1 hB hF hPQ] with ω hω h
    refine le_trans h (le_of_eq ?_)
    rw [edist_comm, Lp.edist_def, eLpNorm_one_eq_lintegral_enorm
      ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))]
    refine lintegral_congr_ae ?_
    filter_upwards [hω, coeFn_bridgeStepL1 (B := B) (F := F) (Nat.succ_pos k) ω] with x h1 h2
    rw [Pi.sub_apply, h1, h2]
  have hint : ∀ k, ∫⁻ ω, g k ω ∂P ≤ ∫⁻ x, ENNReal.ofReal √(gridVar F (k + 1) x) := by
    intro k
    rw [hg, lintegral_lintegral_swap (measurable_bridgeErr hB hF (k + 1)).enorm.aemeasurable]
    refine lintegral_mono fun x => ?_
    rw [← eLpNorm_bridgeErr hB hF (Nat.succ_pos k) x]
    exact lintegral_enorm_le_eLpNorm_one.trans (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))
  have hlim := ENNReal.Tendsto.div_const (b := ε) (tendsto_lintegral_sqrt_gridVar hF hPQ)
    (Or.inr hε.ne')
  rw [ENNReal.zero_div] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    fun k => (hle k).trans (ENNReal.div_le_div_right (hint k) _)

include hB hF in
theorem aemeasurable_bridgeL1 (hPQ : ∫⁻ x, ENNReal.ofReal √(F x * (1 - F x)) < ∞) :
    AEMeasurable (bridgeL1 B F) P :=
  ((tendstoInMeasure_bridgeStepL1 hB hF hPQ).aestronglyMeasurable fun k =>
    (measurable_bridgeStepL1 hB (k + 1)).aestronglyMeasurable).aemeasurable

include hB hF in
/-- `L` applied to the approximation is a centred Gaussian with variance `gridQuad`. -/
theorem integral_exp_bridgeStepL1 (L : StrongDual ℝ L1Real) (k : ℕ) :
    ∫ ω, exp (L (bridgeStepL1 B F k ω) * I) ∂P =
      exp (-(gridQuad F k fun j => L (cellL1 k j) : ℂ) / 2) := by
  have hF01 : ∀ y, F y ∈ Icc (0 : ℝ) 1 := fun y => ⟨hF.nonneg y, hF.le_one y⟩
  set c : ℤ → ℝ := fun j => L (cellL1 k j) with hc
  set Y : ℤ → Ω → ℝ := fun j => B (F (gridPt k j)) with hY
  set S : Ω → ℝ := fun ω => ∑ j ∈ gridIdx k, c j * Y j ω with hS
  have hLS : ∀ ω, L (bridgeStepL1 B F k ω) = S ω := fun ω => by
    rw [bridgeStepL1, apply_stepL1]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hYp : IsGaussianProcess Y P :=
    hB.gaussian.comp_right fun j => (⟨F (gridPt k j), hF01 _⟩ : Icc (0 : ℝ) 1)
  have hSg : HasGaussianLaw S P := by
    have := (hYp.smul c).hasGaussianLaw_fun_sum (I := gridIdx k)
    simpa only [smul_eq_mul] using this
  have hY2 : ∀ j, MemLp (Y j) 2 P := fun j => hB.memLp_two (hF01 _)
  have hmean : ∫ ω, S ω ∂P = 0 := by
    rw [hS, integral_finsetSum _ fun j _ => ((hY2 j).integrable one_le_two).const_mul _]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_const_mul, hY, hB.integral_eq_zero _ (hF01 _), mul_zero]
  have hvar : Var[S; P] = gridQuad F k c := by
    rw [variance_of_integral_eq_zero hSg.aemeasurable hmean, hS, integral_sq_sum _ c hY2]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
    rw [hY, hB.integral_mul _ (hF01 _) _ (hF01 _)]
  have hmap := hSg.map_eq_gaussianReal
  rw [hmean, hvar] at hmap
  have hq0 : 0 ≤ gridQuad F k c := hvar ▸ variance_nonneg _ _
  calc ∫ ω, exp (L (bridgeStepL1 B F k ω) * I) ∂P = ∫ ω, exp (S ω * I) ∂P := by
        simp_rw [hLS]
    _ = charFun (P.map S) 1 := by
        rw [charFun_apply_real, integral_map hSg.aemeasurable
          (by fun_prop : AEStronglyMeasurable (fun x : ℝ => exp ((1 : ℝ) * x * I)) (P.map S))]
        simp
    _ = _ := by
        rw [hmap, charFun_gaussianReal, Real.coe_toNNReal _ hq0]
        congr 1
        push_cast
        ring

include hB hF in
/-- **The bridge side of the comparison.** -/
theorem enorm_integral_exp_bridge_sub_le (hPQ : ∫⁻ x, ENNReal.ofReal √(F x * (1 - F x)) < ∞)
    (L : StrongDual ℝ L1Real) (hk : 0 < k) :
    ‖(∫ ω, exp (L (bridgeL1 B F ω) * I) ∂P) -
        exp (-(gridQuad F k fun j => L (cellL1 k j) : ℂ) / 2)‖ₑ ≤
      ‖L‖ₑ * ∫⁻ x, ENNReal.ofReal √(gridVar F k x) := by
  rw [← integral_exp_bridgeStepL1 hB hF L k]
  refine (enorm_integral_exp_sub_le P L (aemeasurable_bridgeL1 hB hF hPQ)
    (measurable_bridgeStepL1 hB k).aemeasurable (measurable_bridgeErr hB hF k)
    (coeFn_bridgeL1 hB hF hPQ) (ae_of_all _ fun ω => coeFn_bridgeStepL1 hk ω)).trans ?_
  refine mul_le_mul_right (le_of_eq (lintegral_congr fun x => ?_)) _
  exact eLpNorm_bridgeErr hB hF hk x

end

end QuantileProcess.QuantileL1
