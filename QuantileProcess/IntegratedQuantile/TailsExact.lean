/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.TailsTwoSampleSwap
import QuantileProcess.IntegratedQuantile.TailsTwoSampleVar
import QuantileProcess.IntegratedQuantile.TailsBlockLaw
import QuantileProcess.IntegratedQuantile.TailsDyadic
import QuantileProcess.IntegratedQuantile.TailsTightL1
import QuantileProcess.IntegratedQuantile.TailsFiniteMean
import QuantileProcess.Core.Weak.TightSequence
import QuantileProcess.Core.Weak.Tight
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Exact conditions for the integrated quantile process

Let `X₁, X₂, …` be i.i.d. with law `μ`, cdf `F`, quantile function `Q` and
`K(x) = ∫_0^x (1 - F)`, and let `W_n = √n (GL_n - GL)` be the integrated quantile process,
a random element of `L¹(0, 1)` (`iqProcL1 μ x n`). The Alexiewicz space `A(0, 1)` is represented
by primitives: `W_n ↦ U_n = primL1 W_n = ∫_0^· W_n ∈ C₀([0, 1])`, and `U_n(1) = ∫_0^1 W_n`.
Tightness of a sequence of random elements is tightness of the set of their laws.

* `two_sample`, `not_isTightMeasureSet_of_not_memLp`: under (W) and `E[K(X₁)²] = ∞`,
  `liminf_n P(|U_n(1) - c_n| > r) ≥ 1/24` for every real sequence `c_n` and every `r > 0`; in
  particular `U_n(1)` is not tight.
* `alexiewicz_exact`, `alexiewicz_exact_limit`: under (W), `E[K(X₁)²] < ∞` is equivalent to
  convergence in distribution of `W_n` in `A(0, 1)`, to its tightness there, and to tightness of
  `U_n(1)`; the limit is centered Gaussian and `U_n(1) ⇝ N(0, Var K(X₁))`.
* `l1_exact`, `leftSecondMoment_condC2_of_isTightMeasureSet`: under (W), `E[X₋²] < ∞` and (R2)
  are equivalent to convergence in distribution of `W_n` in `L¹(0, 1)` and to its tightness
  there.
* `finite_mean_exact`, `finite_mean_exact_limits`: under `E|X₁| < ∞`, `E[X₋²] < ∞` is
  equivalent to each of the convergence and tightness statements in `L¹(0, 1)` and `A(0, 1)`.

The sufficiency halves in `A(0, 1)` go through `primitive_alexiewicz`, which uses
the Donsker theorem for VC classes (`DonskerVCContinuous`, proved as
`External.donskerVCContinuous`); in `L¹(0, 1)` they rest on `primitive_l1`. The necessity half in
`L¹(0, 1)` (`leftSecondMoment_condC2_of_isTightMeasureSet`) uses the laws of finitely many
increments of `U_n` only: by Prokhorov's theorem a subsequence of `U_n` converges in
`C([0, 1])`, and the increments of its limit have the Gaussian laws given by the central limit
theorem for the block variables.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} {X : ℕ → Ω → ℝ}

/-! ### Two samples -/

/-- **Two samples.** Under (W) and `E[K(X₁)²] = ∞`, for every real sequence `c_n`, every
`r > 0` and every `η < 1/24`, eventually `P(|U_n(1) - c_n| > r) > η`; that is,
`liminf_n P(|U_n(1) - c_n| > r) ≥ 1/24`. -/
theorem two_sample (hX : IIDSample μ P X) (hW : CondW μ)
    (hK : ¬ MemLp (fun ω => intSurvivalFn (cdf μ) (X 0 ω)) 2 P) (c : ℕ → ℝ) {r : ℝ}
    (hr : 0 < r) {η : ℝ} (hη : η < 1 / 24) :
    ∀ᶠ n in atTop, η < P.real {ω | r < |primL1 (iqProcL1 μ (fun i => X i ω) n) 1 - c n|} := by
  obtain ⟨hXm, hind, hid, rfl⟩ := hX
  have hX : IIDSample (P.map (X 0)) P X := ⟨hXm, hind, hid, rfl⟩
  set μ := P.map (X 0) with hμdef
  set F := cdf μ with hFdef
  have hKm : Measurable (intSurvivalFn F) := (continuous_intSurvivalFn_cdf μ).measurable
  have hKμ : ¬ MemLp (intSurvivalFn F) 2 μ := fun h =>
    hK ((memLp_map_measure_iff hKm.aestronglyMeasurable (hXm 0).aemeasurable).mp h)
  set m := ∫ y, intSurvivalFn F y ∂μ with hmdef
  have hV := tendsto_measureReal_condVar_le hX hKμ (8 * r ^ 2)
  have hlt : (0 : ℝ) < 1 - 24 * η := by linarith
  filter_upwards [hV.eventually (gt_mem_nhds hlt), eventually_ge_atTop 1] with n hn hn1
  have hn0 : 0 < n := hn1
  have hU : ∀ ω, primL1 (iqProcL1 μ (fun i => X i ω) n) 1 = endStat F m n (fun i => X i ω) :=
    fun ω => primL1_iqProcL1_one_eq hW (fun i => X i ω) hn0
  simp_rw [hU]
  set S : Ω → ℝ := fun ω => endStat F m n (fun i => X i ω) with hSdef
  set S' : Ω → ℝ := fun ω => endStat F m n (fun i => X (n + i) ω) with hS'def
  have hswap := measureReal_twoSample_ge hX hW hn0 m (r := 2 * r) (by positivity)
  have hcopy := measureReal_endStat_shift hX m n (c n) r
  have hsub : {ω | 2 * r < |S ω - S' ω|} ⊆
      {ω | r < |S ω - c n|} ∪ {ω | r < |S' ω - c n|} := by
    intro ω hω
    by_contra h
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at h hω
    have := abs_sub_le (S ω) (c n) (S' ω)
    rw [abs_sub_comm (c n)] at this
    linarith [h.1, h.2]
  have hunion := (measureReal_mono hsub (measure_ne_top P _)).trans
    (measureReal_union_le (μ := P) _ _)
  have hVm : MeasurableSet {ω | 8 * r ^ 2 < condVar n (fun j => X j ω)} :=
    measurableSet_lt measurable_const ((measurable_condVar n).comp (measurable_pi_iff.mpr hXm))
  have hcompl : P.real {ω | 8 * r ^ 2 < condVar n (fun j => X j ω)} =
      1 - P.real {ω | condVar n (fun j => X j ω) ≤ 8 * r ^ 2} := by
    have e : {ω | condVar n (fun j => X j ω) ≤ 8 * r ^ 2} =
        {ω | 8 * r ^ 2 < condVar n (fun j => X j ω)}ᶜ := by
      ext ω; simp
    rw [e, probReal_compl_eq_one_sub hVm]
    ring
  have e8 : (2 * (2 * r) ^ 2) = 8 * r ^ 2 := by ring
  rw [e8, hcompl] at hswap
  have hS : P.real {ω | 2 * r < |S ω - S' ω|} = P.real {ω | 2 * r < |endStat F m n
      (fun i => X i ω) - endStat F m n (fun i => X (n + i) ω)|} := rfl
  linarith

/-- Under (W) and `E[K(X₁)²] = ∞`, the laws of `U_n(1)` do not form a tight set. -/
theorem not_isTightMeasureSet_of_not_memLp (hX : IIDSample μ P X) (hW : CondW μ)
    (hK : ¬ MemLp (fun ω => intSurvivalFn (cdf μ) (X 0 ω)) 2 P) :
    ¬ IsTightMeasureSet
      (range fun n => P.map (fun ω => primL1 (iqProcL1 μ (fun i => X i ω) n) 1)) := by
  intro h
  have hUm : ∀ n, Measurable fun ω => primL1 (iqProcL1 μ (fun i => X i ω) n) 1 := fun n =>
    (continuous_eval_const (1 : unitInterval)).measurable.comp
      (measurable_primL1_iqProcL1 μ hX.measurable n)
  obtain ⟨M, hM⟩ := exists_norm_le_of_isTightMeasureSet hUm h (ε := 1 / 48) (by norm_num)
  obtain ⟨n, hn⟩ := (two_sample hX hW hK (fun _ => 0) (r := max M 1)
    (lt_of_lt_of_le one_pos (le_max_right M 1)) (η := 1 / 48) (by norm_num)).exists
  have hmono : P.real {ω | max M 1 < |primL1 (iqProcL1 μ (fun i => X i ω) n) 1 - 0|} ≤
      P.real {ω | M < ‖primL1 (iqProcL1 μ (fun i => X i ω) n) 1‖} :=
    measureReal_mono fun ω hω => by
      simp only [mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω ⊢
      exact lt_of_le_of_lt (le_max_left M 1) hω
  linarith [hM n]

/-! ### Exactness in `A(0, 1)` -/

omit [IsProbabilityMeasure P] in
/-- Tightness of `U_n` in `C([0, 1])` gives tightness of `U_n(1)`. -/
private theorem isTightMeasureSet_primL1_iqProcL1_one (hXm : ∀ i, Measurable (X i))
    (h : IsTightMeasureSet
      (range fun n => P.map (fun ω => primL1 (iqProcL1 μ (fun i => X i ω) n)))) :
    IsTightMeasureSet
      (range fun n => P.map (fun ω => primL1 (iqProcL1 μ (fun i => X i ω) n) 1)) :=
  IsTightMeasureSet.range_map_comp (Y := fun n ω => primL1 (iqProcL1 μ (fun i => X i ω) n))
    (f := fun g : C(unitInterval, ℝ) => g 1) (fun n => measurable_primL1_iqProcL1 μ hXm n) h
    (continuous_eval_const _)

/-- **Exactness in `A(0, 1)`.** For an i.i.d. sample with law `μ` satisfying (W) the following
are equivalent:
(i) `E[K(X₁)²] < ∞`; (ii) `W_n` converges in distribution in `A(0, 1)`, that is, `U_n` converges in
distribution in `C([0, 1])`; (iii) `W_n` is tight in `A(0, 1)`; (iv) `U_n(1)` is tight. The fifth
item is the equivalent form of (i), `E[X₋²] < ∞` and (R3). The limits are identified in
`alexiewicz_exact_limit`; (iii) ⇒ (i) is `memLp_intSurvivalFn_of_isTightMeasureSet_primL1`. -/
theorem alexiewicz_exact
    (hX : IIDSample μ P X) (hW : CondW μ) :
    List.TFAE
      [MemLp (fun ω => intSurvivalFn (cdf μ) (X 0 ω)) 2 P,
        ∃ ν : Measure C(unitInterval, ℝ), ∃ _ : IsProbabilityMeasure ν,
          TendstoInDistribution (fun n ω => primL1 (iqProcL1 μ (fun i => X i ω) n)) atTop id
            (fun _ => P) ν,
        IsTightMeasureSet
          (range fun n => P.map (fun ω => primL1 (iqProcL1 μ (fun i => X i ω) n))),
        IsTightMeasureSet
          (range fun n => P.map (fun ω => primL1 (iqProcL1 μ (fun i => X i ω) n) 1)),
        LeftSecondMoment μ ∧ CondC3 μ] := by
  have hUm : ∀ n, Measurable fun ω => primL1 (iqProcL1 μ (fun i => X i ω) n) := fun n =>
    measurable_primL1_iqProcL1 μ hX.measurable n
  tfae_have 1 ↔ 5 := by
    obtain ⟨hXm, -, -, rfl⟩ := hX
    exact memLp_intSurvivalFn_iff (hXm 0)
  tfae_have 1 → 2 := by
    intro hK
    obtain ⟨-, -, ν, hG, -, -, hconv, -⟩ := primitive_alexiewicz hX hK
    exact ⟨ν, inferInstance, hconv⟩
  tfae_have 2 → 3 := by
    rintro ⟨ν, _, hconv⟩
    exact isTightMeasureSet_range_map_of_tendstoInDistribution hUm hconv
  tfae_have 3 → 4 := isTightMeasureSet_primL1_iqProcL1_one hX.measurable
  tfae_have 4 → 1 := fun h => by
    by_contra hK
    exact not_isTightMeasureSet_of_not_memLp hX hW hK h
  tfae_finish

/-- **Exactness in `A(0, 1)`, the limits**: for an i.i.d.
sample with law `μ` and `E[K(X₁)²] < ∞`, the limit of `W_n` in `A(0, 1)` is centered Gaussian (the
limit of `U_n` in `C([0, 1])` is a centered Gaussian law concentrated on `C₀([0, 1])`), and `U_n(1)`
converges in distribution to `N(0, Var K(X₁))`. -/
theorem alexiewicz_exact_limit
    (hX : IIDSample μ P X) (hK : MemLp (fun ω => intSurvivalFn (cdf μ) (X 0 ω)) 2 P) :
    ∃ ν : Measure C(unitInterval, ℝ), ∃ _ : IsGaussian ν,
      (∀ L : StrongDual ℝ C(unitInterval, ℝ), ∫ g, L g ∂ν = 0) ∧
      (∀ᵐ g ∂ν, g 0 = 0) ∧
      TendstoInDistribution (fun n ω => primL1 (iqProcL1 μ (fun i => X i ω) n)) atTop id
        (fun _ => P) ν ∧
      TendstoInDistribution (fun n ω => primL1 (iqProcL1 μ (fun i => X i ω) n) 1) atTop id
        (fun _ => P)
        (gaussianReal 0 (Var[fun ω => intSurvivalFn (cdf μ) (X 0 ω); P]).toNNReal) := by
  obtain ⟨-, -, ν, hG, hcent, hzero, hconv, hend, -⟩ := primitive_alexiewicz hX hK
  refine ⟨ν, hG, hcent, hzero, hconv, ?_⟩
  exact tendstoInDistribution_id_of hend
    (hconv.continuous_comp (continuous_eval_const (1 : unitInterval)))

/-- **Exactness in `A(0, 1)`, (iii) ⇒ (i)**: under (W), if `W_n` is tight in `A(0, 1)`, that is, the
laws of `U_n` form a tight set in `C([0, 1])`, then `E[K(X₁)²] < ∞`. -/
theorem memLp_intSurvivalFn_of_isTightMeasureSet_primL1 (hX : IIDSample μ P X) (hW : CondW μ)
    (h : IsTightMeasureSet
      (range fun n => P.map (fun ω => primL1 (iqProcL1 μ (fun i => X i ω) n)))) :
    MemLp (fun ω => intSurvivalFn (cdf μ) (X 0 ω)) 2 P := by
  by_contra hK
  exact not_isTightMeasureSet_of_not_memLp hX hW hK
    (isTightMeasureSet_primL1_iqProcL1_one hX.measurable h)

/-! ### Exactness in `L¹(0, 1)` -/

/-- **Exactness in `L¹(0, 1)`, (iii) ⇒ (i)**: under (W), if `W_n` is tight in `L¹(0, 1)`, then
`E[X₋²] < ∞` and (R2) hold. -/
theorem leftSecondMoment_condC2_of_isTightMeasureSet (hX : IIDSample μ P X) (hW : CondW μ)
    (htight : IsTightMeasureSet
      (range fun n => P.map (fun ω => iqProcL1 μ (fun i => X i ω) n))) :
    LeftSecondMoment μ ∧ CondC2 μ := by
  have hYm : ∀ n, Measurable fun ω => iqProcL1 μ (fun i => X i ω) n := fun n =>
    measurable_iqProcL1 μ hX.measurable n
  have htA : IsTightMeasureSet
      (range fun n => P.map (fun ω => primL1 (iqProcL1 μ (fun i => X i ω) n))) :=
    IsTightMeasureSet.range_map_comp hYm htight primL1.continuous
  have hK : MemLp (fun ω => intSurvivalFn (cdf μ) (X 0 ω)) 2 P :=
    memLp_intSurvivalFn_of_isTightMeasureSet_primL1 hX hW htA
  have hX' := hX
  obtain ⟨hXm, -, -, rfl⟩ := hX'
  set F := cdf (P.map (X 0)) with hFdef
  have hFc : IsCDF F := isCDF_cdf _
  refine ⟨((memLp_intSurvivalFn_iff (hXm 0)).mp hK).1, ?_⟩
  -- the dyadic points `b_k = 1 - 2^{-(k+1)}`
  have hhalf : ∀ k : ℕ, (0 : ℝ) < (1 / 2) ^ k := fun k => by positivity
  have hhalf1 : ∀ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := fun k => pow_le_one₀ (by norm_num)
    (by norm_num)
  have hb : ∀ k : ℕ, (1 - (1 / 2 : ℝ) ^ (k + 1)) ∈ unitInterval := fun k =>
    ⟨by linarith [hhalf1 k], by linarith [hhalf (k + 1)]⟩
  set b : ℕ → unitInterval := fun k => ⟨1 - (1 / 2) ^ (k + 1), hb k⟩ with hbdef
  have hbv : ∀ k, ((b k : unitInterval) : ℝ) = 1 - (1 / 2) ^ (k + 1) := fun k => rfl
  have hbmono : Monotone b := fun k l hkl => by
    show ((b k : unitInterval) : ℝ) ≤ b l
    rw [hbv, hbv]
    have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      (Nat.add_le_add_right hkl 1)
    linarith
  have hblt : ∀ k, ((b k : unitInterval) : ℝ) < 1 := fun k => by
    rw [hbv]; linarith [hhalf (k + 1)]
  set s : ℕ → ℝ := fun k => √(Var[fun ω => blockFun F (b k) (b (k + 1)) (X 0 ω); P])
    with hsdef
  have hinc : ∀ k, TendstoInDistribution
      (fun n ω => primL1 (iqProcL1 (P.map (X 0)) (fun i => X i ω) n) (b (k + 1)) -
        primL1 (iqProcL1 (P.map (X 0)) (fun i => X i ω) n) (b k)) atTop id (fun _ => P)
      (gaussianReal 0 (s k ^ 2).toNNReal) := fun k => by
    rw [hsdef, Real.sq_sqrt (variance_nonneg _ _)]
    exact tendstoInDistribution_increment hX hK (hbmono k.le_succ) (hblt (k + 1))
  have hsum : Summable s := summable_of_isTightMeasureSet_of_increment hYm htight hbmono
    (fun k => Real.sqrt_nonneg _) hinc
  -- a point `m` with `F(m) > 0`
  obtain ⟨m, hm⟩ := (hFc.tendsto_atTop.eventually
    (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
  have hm' : (1 / 2 : ℝ) < F m := hm
  set p := F m with hpdef
  have hp0 : 0 < p := by linarith
  have hp1 : p ≤ 1 := hFc.le_one m
  refine condC2_of_summable (μ := P.map (X 0)) m ((summable_nat_add_iff 1).mp ?_)
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) (hsum.mul_left (√(32 / p)))
  · exact mul_nonneg (mul_nonneg (le_of_lt (hhalf _)) (Real.sqrt_nonneg _)) (le_max_right _ _)
  · -- `t_{k+1} ≤ √(32/p) s_k`
    set y : ℝ := (1 / 2) ^ (k + 2) with hydef
    have hy0 : 0 < y := hhalf _
    have hy1 : y ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2y : (1 / 2 : ℝ) ^ (k + 1) = 2 * y := by rw [hydef, pow_succ]; ring
    set q := max (quantileFn F (1 - (1 / 2) ^ (k + 1)) - m) 0 with hqdef
    have hq0 : 0 ≤ q := le_max_right _ _
    have hba : ((b k : unitInterval) : ℝ) = 1 - 2 * y := by rw [hbv, h2y]
    have hbc : ((b (k + 1) : unitInterval) : ℝ) = 1 - y := by
      rw [hbv, hydef]
    have h2 : MemLp (fun ω => blockFun F (b k) (b (k + 1)) (X 0 ω)) 2 P := by
      refine (hK.const_mul 2).of_le ((continuous_blockFun hFc (b k).2.1
        (hbmono k.le_succ) (b (k + 1)).2.2).measurable.comp (hXm 0)).aestronglyMeasurable
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_two]
      exact abs_blockFun_le hFc (b k).2.1 (hbmono k.le_succ) (b (k + 1)).2.2 _
    have hy2 : y ≤ 1 / 4 := by
      rw [hydef, pow_add]
      have := pow_le_one₀ (n := k) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      nlinarith [hhalf k]
    have hbk0 : 0 < ((b k : unitInterval) : ℝ) := by rw [hba]; linarith
    have hvar := variance_blockFun_comp_ge (hXm 0) (m := m) hbk0 (hbmono k.le_succ)
      (hblt (k + 1)) h2
    have hca : ((b (k + 1) : unitInterval) : ℝ) - b k = y := by rw [hba, hbc]; ring
    have h1c : 1 - ((b (k + 1) : unitInterval) : ℝ) = y := by rw [hbc]; ring
    have hqk : max (quantileFn F (b k) - m) 0 = q := by rw [hqdef, hbv]
    rw [hca, h1c, hqk] at hvar
    have hmin : p * y ≤ min p y :=
      le_min (mul_le_of_le_one_right hp0.le hy1) (mul_le_of_le_one_left hy0.le hp1)
    have hV : p * y ^ 3 * q ^ 2 / 4 ≤ Var[fun ω => blockFun F (b k) (b (k + 1)) (X 0 ω); P] := by
      refine le_trans ?_ hvar
      have : 0 ≤ (y * q) ^ 2 / 4 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hmin this]
    have ht0 : 0 ≤ (1 / 2 : ℝ) ^ (k + 1) * √((1 / 2 : ℝ) ^ (k + 1)) * q :=
      mul_nonneg (mul_nonneg (le_of_lt (hhalf _)) (Real.sqrt_nonneg _)) hq0
    rw [hsdef, ← Real.sqrt_mul (by positivity)]
    have hVn := variance_nonneg (fun ω => blockFun F (b k) (b (k + 1)) (X 0 ω)) P
    refine (Real.le_sqrt ht0 (by positivity)).mpr ?_
    rw [h2y, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have hpinv : 32 / p * (p * y ^ 3 * q ^ 2 / 4) = 8 * y ^ 3 * q ^ 2 := by
      field_simp
      ring
    calc (2 * y) ^ 2 * (2 * y) * q ^ 2 = 8 * y ^ 3 * q ^ 2 := by ring
      _ = 32 / p * (p * y ^ 3 * q ^ 2 / 4) := hpinv.symm
      _ ≤ 32 / p * Var[fun ω => blockFun F (b k) (b (k + 1)) (X 0 ω); P] :=
        mul_le_mul_of_nonneg_left hV (by positivity)

/-- **Exactness in `L¹(0, 1)`**: (i) ⇒ (ii) is `primitive_l1` and (iii) ⇒ (i) is
`leftSecondMoment_condC2_of_isTightMeasureSet`. For an i.i.d. sample with law `μ` satisfying (W) the
following are equivalent: (i) `E[X₋²] < ∞` and (R2); (ii) `W_n` converges in distribution in
`L¹(0, 1)`; (iii) `W_n` is tight in `L¹(0, 1)`. Under these conditions the limit is centered
Gaussian (`primitive_l1`). -/
theorem l1_exact (hX : IIDSample μ P X) (hW : CondW μ) :
    List.TFAE
      [LeftSecondMoment μ ∧ CondC2 μ,
        ∃ ν : Measure (Lp ℝ 1 unifP), ∃ _ : IsProbabilityMeasure ν,
          TendstoInDistribution (fun n ω => iqProcL1 μ (fun i => X i ω) n) atTop id
            (fun _ => P) ν,
        IsTightMeasureSet (range fun n => P.map (fun ω => iqProcL1 μ (fun i => X i ω) n))] := by
  tfae_have 1 → 2 := by
    rintro ⟨h2, hC2⟩
    obtain ⟨-, ν, hG, -, hconv⟩ := primitive_l1 hX h2 hC2
    exact ⟨ν, inferInstance, hconv⟩
  tfae_have 2 → 3 := by
    rintro ⟨ν, _, hconv⟩
    have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
    exact isTightMeasureSet_range_map_of_tendstoInDistribution
      (fun n => measurable_iqProcL1 μ hX.measurable n) hconv
  tfae_have 3 → 1 := leftSecondMoment_condC2_of_isTightMeasureSet hX hW
  tfae_finish

/-! ### Exactness under a finite mean -/

/-- **Exactness under a finite mean.** Here (i) ⇒ (iii) is `primitive_l1`.
For an i.i.d. sample with law `μ` and `E|X₁| < ∞` (which gives (W)) the following are equivalent:
(i) `E[X₋²] < ∞`; (ii) `E[K(X₁)²] < ∞`; (iii) `W_n` converges in distribution in `L¹(0, 1)`; (iv)
`W_n` is tight in `L¹(0, 1)`; (v) `W_n` converges in distribution in `A(0, 1)`; (vi) `W_n` is tight
in `A(0, 1)`; (vii) `U_n(1)` is tight. -/
theorem finite_mean_exact
    (hX : IIDSample μ P X) (hX₀ : Integrable (X 0) P) :
    List.TFAE
      [LeftSecondMoment μ,
        MemLp (fun ω => intSurvivalFn (cdf μ) (X 0 ω)) 2 P,
        ∃ ν : Measure (Lp ℝ 1 unifP), ∃ _ : IsProbabilityMeasure ν,
          TendstoInDistribution (fun n ω => iqProcL1 μ (fun i => X i ω) n) atTop id
            (fun _ => P) ν,
        IsTightMeasureSet (range fun n => P.map (fun ω => iqProcL1 μ (fun i => X i ω) n)),
        ∃ ν : Measure C(unitInterval, ℝ), ∃ _ : IsProbabilityMeasure ν,
          TendstoInDistribution (fun n ω => primL1 (iqProcL1 μ (fun i => X i ω) n)) atTop id
            (fun _ => P) ν,
        IsTightMeasureSet
          (range fun n => P.map (fun ω => primL1 (iqProcL1 μ (fun i => X i ω) n))),
        IsTightMeasureSet
          (range fun n => P.map (fun ω => primL1 (iqProcL1 μ (fun i => X i ω) n) 1))] := by
  have hμ : Integrable id μ := by
    rw [← hX.map_eq]
    exact (integrable_map_measure aestronglyMeasurable_id (hX.measurable 0).aemeasurable).mpr hX₀
  have := hX.isProbabilityMeasure
  have hW := condW_of_integrable hμ
  tfae_have 1 ↔ 2 := by
    obtain ⟨hXm, -, -, rfl⟩ := hX
    exact (memLp_intSurvivalFn_iff_of_integrable (hXm 0) hX₀).symm
  tfae_have 1 → 3 := fun h2 =>
    ((l1_exact hX hW).out 1 2).mp (And.intro h2 (condC2_of_integrable hμ))
  tfae_have 3 → 4 := ((l1_exact hX hW).out 2 3).mp
  tfae_have 4 → 6 := fun h =>
    IsTightMeasureSet.range_map_comp (fun n => measurable_iqProcL1 μ hX.measurable n) h
      primL1.continuous
  tfae_have 2 → 5 := ((alexiewicz_exact hX hW).out 1 2).mp
  tfae_have 5 → 6 := ((alexiewicz_exact hX hW).out 2 3).mp
  tfae_have 6 → 7 := ((alexiewicz_exact hX hW).out 3 4).mp
  tfae_have 7 → 2 := memLp_intSurvivalFn_of_isTightMeasureSet hX hX₀
  tfae_finish

/-- **Exactness under a finite mean, the limits**: for an i.i.d. sample with law `μ`,
`E|X₁| < ∞` and `E[X₋²] < ∞`, the limits of `W_n` in `L¹(0, 1)` and in `A(0, 1)` are centered
Gaussian. -/
theorem finite_mean_exact_limits
 (hX : IIDSample μ P X) (hX₀ : Integrable (X 0) P)
    (h2 : LeftSecondMoment μ) :
    (∃ ν : Measure (Lp ℝ 1 unifP), ∃ _ : IsGaussian ν,
      (∀ L : StrongDual ℝ (Lp ℝ 1 unifP), ∫ f, L f ∂ν = 0) ∧
      TendstoInDistribution (fun n ω => iqProcL1 μ (fun i => X i ω) n) atTop id
        (fun _ => P) ν) ∧
    ∃ ν : Measure C(unitInterval, ℝ), ∃ _ : IsGaussian ν,
      (∀ L : StrongDual ℝ C(unitInterval, ℝ), ∫ g, L g ∂ν = 0) ∧
      (∀ᵐ g ∂ν, g 0 = 0) ∧
      TendstoInDistribution (fun n ω => primL1 (iqProcL1 μ (fun i => X i ω) n)) atTop id
        (fun _ => P) ν := by
  have hμ : Integrable id μ := by
    rw [← hX.map_eq]
    exact (integrable_map_measure aestronglyMeasurable_id (hX.measurable 0).aemeasurable).mpr hX₀
  have := hX.isProbabilityMeasure
  have hK : MemLp (fun ω => intSurvivalFn (cdf μ) (X 0 ω)) 2 P := by
    have hX' := hX
    obtain ⟨hXm, -, -, rfl⟩ := hX'
    exact (memLp_intSurvivalFn_iff_of_integrable (hXm 0) hX₀).mpr h2
  refine ⟨?_, ?_⟩
  · obtain ⟨-, ν, hG, hc, hconv⟩ := primitive_l1 hX h2 (condC2_of_integrable hμ)
    exact ⟨ν, hG, hc, hconv⟩
  · obtain ⟨ν, hG, hc, hz, hconv, -⟩ := alexiewicz_exact_limit hX hK
    exact ⟨ν, hG, hc, hz, hconv⟩

end QuantileProcess.IntegratedQuantile
