/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.LorenzGini
import QuantileProcess.IntegratedQuantile.BootstrapIntegral

/-!
# The bootstrap for the Lorenz process in the integral norms

For data `x` and a resample `I : Fin n → Fin n`, the bootstrap Lorenz process is
`𝕃_n^* = √n (L̂_n^* - L̂_n)` (`bootLorenzProcL1 x n I ∈ L¹(0, 1)`), with `L̂_n^*` the Lorenz curve
of Efron's resample `resample x n I` (convention `L̂_n^*(u) = u` when `X̄_n^* = 0`).

For an i.i.d. sample with law `μ`, `0 < E X` and `E X² < ∞` (no sign condition on `X`), with `ν`
the limit law of the Lorenz process `𝕃_n` (`IsLorenzLawL1 μ ν`):

* `lorenz_bootstrap_l1`: `d_BL(𝓛^*(𝕃_n^*), ν) → 0` in probability, in `L¹(0, 1)`;
* `lorenz_bootstrap_alex`: the same in `A(0, 1)` (primitives in `C([0, 1])`), with limit
  `ν ∘ primL1⁻¹`;
* `gini_bootstrap`: `d_BL(𝓛^*(√n (ĝ_n^* - ĝ_n)), N(0, E γ(X)²)) → 0` in probability.

Proof. The `L¹` bootstrap for the kernel `ℓ` (`banachBootstrap_l1`) gives almost sure
`d_BL` convergence of the conditional laws of `S_n^{ℓ*} = n^{-1/2} ∑_j (ℓ_{X_{I_j}} - ℓ_{X_j})` to
`ν`. The exact bootstrap identity
`X̄_n^* (𝕃_n^* - S_n^{ℓ*}) = R_n^* + (m - X̄_n^*) S_n^{ℓ*} - (X̄_n^* - X̄_n) 𝕃_n`,
`R_n^* = J_u𝓠_n^* - S_n^*` (bounded through the pathwise decomposition and the bootstrap
remainder), the conditional Chebyshev bound `E^*(X̄_n^* - X̄_n)² ≤ n⁻² ∑ X_i²`, the strong law,
conditional tightness of `S_n^{ℓ*}` (from its `d_BL` convergence) and tightness of `𝕃_n` make
`P^*(‖𝕃_n^* - S_n^{ℓ*}‖ > η)` small in probability, and the coupling bound concludes.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal NNReal

attribute [local instance] Core.fact_one_ne_top

/-! ### Probability helpers -/

section Prob

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `P(c < f_n) → 0` for `c > 0` if `f_n → 0` almost surely. -/
theorem tendsto_measure_lt_of_ae_tendsto_zero {f : ℕ → Ω → ℝ} (hf : ∀ n, Measurable (f n))
    (h : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 0)) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n => P {ω | c < f n ω}) atTop (𝓝 0) := by
  have hm := tendstoInMeasure_of_tendsto_ae (g := fun _ => (0 : ℝ))
    (fun n => (hf n).aestronglyMeasurable) h
  have := tendstoInMeasure_iff_norm.mp hm c hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ => bot_le)
    fun n => measure_mono fun ω hω => ?_
  simp only [mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω ⊢
  exact hω.le.trans (le_abs_self _)

/-- `P(c < f_n) → 0` for `c > 0` if `0 ≤ f_n ≤ 1` and `E f_n → 0` (Markov's inequality). -/
theorem tendsto_measure_lt_of_integral {f : ℕ → Ω → ℝ} (hf : ∀ n, Measurable (f n))
    (h0 : ∀ n ω, 0 ≤ f n ω) (h1 : ∀ n ω, f n ω ≤ 1)
    (hI : Tendsto (fun n => ∫ ω, f n ω ∂P) atTop (𝓝 0)) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n => P {ω | c < f n ω}) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => ENNReal.ofReal ((∫ ω, f n ω ∂P) / c)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (hI.div_const c)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
    fun n => ?_
  have hint : Integrable (f n) P := Integrable.of_bound (hf n).aestronglyMeasurable 1
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 n ω)]; exact h1 n ω)
  have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (h0 n)) hint c
  calc P {ω | c < f n ω} ≤ P {ω | c ≤ f n ω} := measure_mono fun ω hω => by
        simp only [mem_ofPred_eq] at hω ⊢
        exact hω.le
    _ = ENNReal.ofReal (P.real {ω | c ≤ f n ω}) := (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [le_div_iff₀ hc, mul_comm]
        exact hmk

end Prob

/-! ### The bootstrap Lorenz process -/

section Deterministic

variable {F : ℝ → ℝ}

theorem memLp_bootLorenzFun (x : ℕ → ℝ) (n : ℕ) (I : Fin n → Fin n) :
    MemLp (fun u => √(n : ℝ) * (empLorenz (resample x n I) n u - empLorenz x n u)) 1 unifP :=
  ((memLp_empLorenz _ n).sub (memLp_empLorenz x n)).const_mul _

/-- The bootstrap Lorenz process `𝕃_n^* = √n (L̂_n^* - L̂_n)` in `L¹(0, 1)`, `L̂_n^*` the Lorenz
curve of the resample `resample x n I`. -/
noncomputable def bootLorenzProcL1 (x : ℕ → ℝ) (n : ℕ) (I : Fin n → Fin n) : Lp ℝ 1 unifP :=
  (memLp_bootLorenzFun x n I).toLp _

theorem coeFn_bootLorenzProcL1 (x : ℕ → ℝ) (n : ℕ) (I : Fin n → Fin n) :
    (bootLorenzProcL1 x n I : ℝ → ℝ) =ᵐ[unifP]
      fun u => √(n : ℝ) * (empLorenz (resample x n I) n u - empLorenz x n u) :=
  (memLp_bootLorenzFun x n I).coeFn_toLp

theorem sampleMean_eq_sum_fin (x : ℕ → ℝ) (n : ℕ) :
    sampleMean x n = (n : ℝ)⁻¹ * ∑ j : Fin n, x j := by
  rw [sampleMean, Fin.sum_univ_eq_sum_range (fun j => x j)]

theorem sampleMean_resample (x : ℕ → ℝ) (n : ℕ) (I : Fin n → Fin n) :
    sampleMean (resample x n I) n = (n : ℝ)⁻¹ * ∑ j : Fin n, x (I j) := by
  rw [sampleMean_eq_sum_fin]
  simp only [resample_coe]

/-- `X̄_n^* - X̄_n = n⁻¹ ∑_j (x_{I_j} - x_j)`. -/
theorem sampleMean_resample_sub (x : ℕ → ℝ) (n : ℕ) (I : Fin n → Fin n) :
    sampleMean (resample x n I) n - sampleMean x n = (n : ℝ)⁻¹ * ∑ j : Fin n, (x (I j) - x j) := by
  rw [sampleMean_resample, sampleMean_eq_sum_fin, ← mul_sub, Finset.sum_sub_distrib]

/-- `V_n^* = √n (X̄_n^* - X̄_n) = n^{-1/2} ∑_j (x_{I_j} - x_j)`. -/
theorem sqrt_mul_sampleMean_resample_sub (x : ℕ → ℝ) (n : ℕ) (I : Fin n → Fin n) :
    √(n : ℝ) * (sampleMean (resample x n I) n - sampleMean x n) =
      (√(n : ℝ))⁻¹ * ∑ j : Fin n, (x (I j) - x j) := by
  rw [sampleMean_resample_sub, ← mul_assoc, sqrt_mul_inv_natCast]

/-- **The bootstrap normalization identity**: if `X̄_n ≠ 0` and `X̄_n^* ≠ 0`,
`X̄_n^* 𝕃_n^* = J_u𝓠_n^* - V_n^* L - (X̄_n^* - X̄_n) √n (L̂_n - L)` in `L¹(0, 1)`, for any cdf `F`
with `GL = intQuantileFn F ∈ L¹(0, 1)`, `L = GL/GL(1)`. -/
theorem bootLorenz_identity (hGL : IntegrableOn (intQuantileFn F) (Ioo 0 1)) {n : ℕ}
    {x : ℕ → ℝ} {I : Fin n → Fin n} (h : sampleMean x n ≠ 0)
    (h' : sampleMean (resample x n I) n ≠ 0) :
    sampleMean (resample x n I) n • bootLorenzProcL1 x n I =
      contToL1 (bootIqProcC x n I) -
        (√(n : ℝ) * (sampleMean (resample x n I) n - sampleMean x n)) • lorenzLp F -
        (sampleMean (resample x n I) n - sampleMean x n) • lorenzLpOf F x n := by
  generalize ha : sampleMean (resample x n I) n = a at h' ⊢
  generalize hb : sampleMean x n = b at h ⊢
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_smul a (bootLorenzProcL1 x n I), coeFn_bootLorenzProcL1 x n I,
    Lp.coeFn_sub (contToL1 (bootIqProcC x n I) - (√(n : ℝ) * (a - b)) • lorenzLp F)
      ((a - b) • lorenzLpOf F x n),
    Lp.coeFn_sub (contToL1 (bootIqProcC x n I)) ((√(n : ℝ) * (a - b)) • lorenzLp F),
    Lp.coeFn_smul (√(n : ℝ) * (a - b)) (lorenzLp F), Lp.coeFn_smul (a - b) (lorenzLpOf F x n),
    contToL1_ae_eq (bootIqProcC x n I), coeFn_lorenzLp hGL, coeFn_lorenzLpOf hGL x n,
    ae_restrict_mem measurableSet_Ioo] with u e1 e2 e3 e4 e5 e6 e7 e8 e9 hu
  rw [e1, Pi.smul_apply, e3, Pi.sub_apply, e4, Pi.sub_apply, e5, e6, Pi.smul_apply,
    Pi.smul_apply, e7, e8, e9, e2]
  simp only [bootIqProcC, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
    empIntQuantileC_apply, projIcc_of_mem _ ⟨hu.1.le, hu.2.le⟩, smul_eq_mul, empLorenz,
    ha, hb, h, h', ↓reduceIte]
  field_simp
  ring

/-- The bootstrap linear part for the kernel `ℓ`:
`n^{-1/2} ∑_j (ℓ_{x_{I_j}} - ℓ_{x_j}) = m⁻¹ (S_n^* - V_n^* L)`, `m = E X`. -/
theorem bootSum_ellL1_eq (μ : Measure ℝ) (x : ℕ → ℝ) (n : ℕ) (I : Fin n → Fin n) :
    (√(n : ℝ))⁻¹ • ∑ j : Fin n, (ellL1 μ (x (I j)) - ellL1 μ (x j)) =
      (∫ y, y ∂μ)⁻¹ • (bootLinL1 μ x n I -
        ((√(n : ℝ))⁻¹ * ∑ j : Fin n, (x (I j) - x j)) • lorenzL1 μ) := by
  set m := ∫ y, y ∂μ
  have e : ∀ j : Fin n, ellL1 μ (x (I j)) - ellL1 μ (x j) =
      m⁻¹ • ((psiL1 μ (x (I j)) - psiL1 μ (x j)) - (x (I j) - x j) • lorenzL1 μ) := by
    intro j
    simp only [ellL1]
    module
  rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.smul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_smul, bootLinL1]
  module

/-- `√n (ĝ_n^* - ĝ_n) = -2 ∫_0^1 𝕃_n^*`. -/
theorem sqrt_mul_empGini_resample_sub (x : ℕ → ℝ) (n : ℕ) (I : Fin n → Fin n) :
    √(n : ℝ) * (empGini (resample x n I) n - empGini x n) =
      giniFunctional (bootLorenzProcL1 x n I) := by
  have h1 : IntervalIntegrable (empLorenz (resample x n I) n) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (memLp_one_iff_integrable.mp (memLp_empLorenz _ n))
  have h2 : IntervalIntegrable (empLorenz x n) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (memLp_one_iff_integrable.mp (memLp_empLorenz _ n))
  rw [giniFunctional_apply, bootLorenzProcL1, primL1_toLp, Set.Icc.coe_one, empGini, empGini]
  have e : ∫ u in Ioo (0 : ℝ) 1, √(n : ℝ) * (empLorenz (resample x n I) n u - empLorenz x n u) =
      √(n : ℝ) * ((∫ u in (0 : ℝ)..1, empLorenz (resample x n I) n u) -
        ∫ u in (0 : ℝ)..1, empLorenz x n u) := by
    rw [← intervalIntegral.integral_sub h1 h2, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rw [e]
  ring

theorem lipschitzWith_giniFunctional : LipschitzWith 2 giniFunctional :=
  LipschitzWith.of_dist_le_mul fun f g => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, giniFunctional_apply, Real.norm_eq_abs, abs_mul]
    have h := (ContinuousMap.norm_coe_le_norm (primL1 (f - g)) 1).trans
      (norm_primL1_apply_le (f - g))
    rw [Real.norm_eq_abs, map_sub, ContinuousMap.sub_apply] at h
    norm_num
    linarith

end Deterministic

/-! ### The theorem -/

section Process

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} {X : ℕ → Ω → ℝ}

/-- **The bootstrap for the Lorenz process in `L¹(0, 1)`.** For an i.i.d. sample with law `μ`,
`0 < E X` and `E X² < ∞` (no sign condition on `X` is assumed), let `ν` be the limit law of `𝕃_n`
(`IsLorenzLawL1 μ ν`). Then `d_BL(𝓛^*(𝕃_n^*), ν) → 0` in probability. -/
theorem lorenz_bootstrap_l1 (hX : IIDSample μ P X) (hμ : 0 < ∫ x, x ∂μ) (h2 : MemLp id 2 μ) :
    ∃ ν : Measure (Lp ℝ 1 unifP), ∃ _ : IsGaussian ν, IsLorenzLawL1 μ ν ∧
      TendstoInDistribution (fun n ω => lorenzProcL1 μ (fun i => X i ω) n) atTop id
        (fun _ => P) ν ∧
      ∀ ε > 0, Tendsto (fun n => P {ω | ε < dBL (bootLaw n fun I =>
        bootLorenzProcL1 (fun i => X i ω) n I) ν}) atTop (𝓝 0) := by
  have := hX.isProbabilityMeasure
  have hint : Integrable id μ := h2.integrable one_le_two
  set m := ∫ x, x ∂μ with hmdef
  have hW := condW_of_integrable hint
  have hGL := integrableOn_genLorenz_of_integrable hint
  have hXm := hX.measurable
  obtain ⟨ν, hG, -, hS, hconv⟩ := lorenz_l1_clt hX hμ.ne' h2
  have hlaw := (lorenz_limit_l1 hX hμ.ne' h2).2 ν inferInstance hconv
  refine ⟨ν, hG, hlaw, hconv, fun ε hε => ?_⟩
  -- the bootstrap of the linear part
  have hmeanP : ∀ᵐ u ∂unifP, Integrable (fun ω => ellL μ (X 0 ω) u) P ∧
      ∫ ω, ellL μ (X 0 ω) u ∂P = 0 := by
    filter_upwards [ae_integrable_ellL_and_integral_eq_zero hint] with u ⟨hi, hz⟩
    have hφm : Measurable fun y => ellL μ y u :=
      (measurable_uncurry_ellL hint).comp (measurable_id.prodMk measurable_const)
    have hi' : Integrable (fun y => ellL μ y u) (P.map (X 0)) := by
      rw [hX.map_eq]; exact hi
    have hz' : ∫ y, ellL μ y u ∂(P.map (X 0)) = 0 := by
      rw [hX.map_eq]; exact hz
    refine ⟨(integrable_map_measure hφm.aestronglyMeasurable
      (hXm 0).aemeasurable).mp hi', ?_⟩
    rw [← integral_map (hXm 0).aemeasurable hφm.aestronglyMeasurable]
    exact hz'
  have hpgP : ∫⁻ u, (∫⁻ ω, ENNReal.ofReal (ellL μ (X 0 ω) u ^ 2) ∂P) ^ ((1 : ℝ) / 2) ∂unifP <
      ∞ := by
    have e : ∀ u, ∫⁻ ω, ENNReal.ofReal (ellL μ (X 0 ω) u ^ 2) ∂P =
        ∫⁻ y, ENNReal.ofReal (ellL μ y u ^ 2) ∂μ := fun u => by
      have hφ : Measurable fun y => ENNReal.ofReal (ellL μ y u ^ 2) :=
        ENNReal.measurable_ofReal.comp (((measurable_uncurry_ellL hint).comp
          (measurable_id.prodMk measurable_const)).pow_const 2)
      exact (lintegral_map hφ (hXm 0)).symm.trans (by rw [hX.map_eq])
    simp_rw [e]
    exact lintegral_sqrt_ellL_lt_top hint h2
  have hS' : TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n,
      (memLp_ellL hint (X i ω)).toLp (ellL μ (X i ω))) atTop id (fun _ => P) ν := by
    refine hS.congr (fun n => ae_of_all _ fun ω => ?_) EventuallyEq.rfl
    simp only [ellL1_eq_toLp hint]
  have hB := banachBootstrap_l1 P unifP X hX (ellL μ) (measurable_uncurry_ellL hint)
    (memLp_ellL hint) hmeanP hpgP ν hS'
  set Sb : ∀ n : ℕ, Ω → (Fin n → Fin n) → Lp ℝ 1 unifP := fun n ω I =>
    (√(n : ℝ))⁻¹ • ∑ j : Fin n, (ellL1 μ (X (I j) ω) - ellL1 μ (X j ω)) with hSbdef
  have hB' : ∀ᵐ ω ∂P, Tendsto (fun n => dBL (bootLaw n fun I => Sb n ω I) ν) atTop (𝓝 0) := by
    filter_upwards [hB] with ω h
    refine h.congr fun n => ?_
    simp only [hSbdef, ellL1_eq_toLp hint]
  have hSbm : ∀ n I, Measurable fun ω => Sb n ω I := fun n I =>
    (Finset.measurable_sum _ fun j _ => ((continuous_ellL1 hint).measurable.comp (hXm _)).sub
      ((continuous_ellL1 hint).measurable.comp (hXm _))).const_smul ((√(n : ℝ))⁻¹)
  -- notation
  set xb : ℕ → Ω → ℝ := fun n ω => sampleMean (fun i => X i ω) n with hxbdef
  set xs : ∀ n : ℕ, Ω → (Fin n → Fin n) → ℝ := fun n ω I =>
    sampleMean (resample (fun i => X i ω) n I) n with hxsdef
  set Trem : ∀ n : ℕ, Ω → (Fin n → Fin n) → ℝ := fun n ω I =>
    √(n : ℝ) / 2 * ∫ t, (empCdf (resample (fun i => X i ω) n I) n t - cdf μ t) ^ 2
    with hTremdef
  set Rn : ℕ → Ω → ℝ := fun n ω =>
    ‖iqProcL1 μ (fun i => X i ω) n - linL1 μ (fun i => X i ω) n‖ with hRndef
  have hxsm : ∀ n I, Measurable fun ω => xs n ω I := fun n I => by
    simp only [hxsdef, sampleMean_resample]
    exact measurable_const.mul (Finset.measurable_sum _ fun j _ => hXm _)
  have hxbm : ∀ n, Measurable (xb n) := measurable_sampleMean_comp hXm
  -- the key deterministic bound
  have hkey : ∀ n, 0 < n → ∀ ω (I : Fin n → Fin n) {δ M η₁ : ℝ}, 0 ≤ M → δ ≤ m / 4 →
      |xs n ω I - xb n ω| ≤ δ → |xb n ω - m| ≤ δ → ‖Sb n ω I‖ ≤ M →
      ‖lorenzProcL1 μ (fun i => X i ω) n‖ ≤ M → Trem n ω I ≤ η₁ → Rn n ω ≤ η₁ →
      dist (bootLorenzProcL1 (fun i => X i ω) n I) (Sb n ω I) ≤
        2 / m * (2 * η₁ + 3 * δ * M) := by
    intro n hn ω I δ M η₁ hM hδ ha hb hc he ht hr
    have hδ0 : 0 ≤ δ := (abs_nonneg _).trans ha
    have hxb : 0 < xb n ω := by
      have := (abs_le.mp hb).1
      linarith
    have hxs2 : |xs n ω I - m| ≤ 2 * δ := by
      calc |xs n ω I - m| = |(xs n ω I - xb n ω) + (xb n ω - m)| := by ring_nf
        _ ≤ |xs n ω I - xb n ω| + |xb n ω - m| := abs_add_le _ _
        _ ≤ 2 * δ := by linarith
    have hxs : m / 2 ≤ xs n ω I := by
      have := (abs_le.mp hxs2).1
      linarith
    have hxs0 : 0 < xs n ω I := lt_of_lt_of_le (by positivity) hxs
    -- the identity
    have hid1 := bootLorenz_identity hGL hxb.ne' hxs0.ne' (x := fun i => X i ω) (I := I)
    have hid2 := bootSum_ellL1_eq μ (fun i => X i ω) n I
    rw [← sqrt_mul_sampleMean_resample_sub (fun i => X i ω) n I] at hid2
    have hR : ‖contToL1 (bootIqProcC (fun i => X i ω) n I) -
        bootLinL1 μ (fun i => X i ω) n I‖ ≤ Trem n ω I + Rn n ω :=
      norm_contToL1_sub_bootLinL1_le hW _ hn I
    set Lb := bootLorenzProcL1 (fun i => X i ω) n I
    set W := contToL1 (bootIqProcC (fun i => X i ω) n I)
    set S := bootLinL1 μ (fun i => X i ω) n I
    set V := √(n : ℝ) * (xs n ω I - xb n ω)
    set Λ := lorenzL1 μ
    set Ln := lorenzProcL1 μ (fun i => X i ω) n
    have hSb : Sb n ω I = m⁻¹ • (S - V • Λ) := hid2
    have hid3 : xs n ω I • (Lb - Sb n ω I) =
        (W - S) + (m - xs n ω I) • Sb n ω I - (xs n ω I - xb n ω) • Ln := by
      have e1 : xs n ω I • Lb = W - V • Λ - (xs n ω I - xb n ω) • Ln := hid1
      have e2 : m • Sb n ω I = S - V • Λ := by
        rw [hSb, smul_smul, mul_inv_cancel₀ hμ.ne', one_smul]
      rw [smul_sub, e1]
      have e3 : (m - xs n ω I) • Sb n ω I = m • Sb n ω I - xs n ω I • Sb n ω I := sub_smul _ _ _
      rw [e3, e2]
      abel
    have hnorm : xs n ω I * ‖Lb - Sb n ω I‖ ≤ 2 * η₁ + 3 * δ * M := by
      have := congrArg norm hid3
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hxs0] at this
      rw [this]
      calc ‖(W - S) + (m - xs n ω I) • Sb n ω I - (xs n ω I - xb n ω) • Ln‖
          ≤ ‖W - S‖ + |m - xs n ω I| * ‖Sb n ω I‖ + |xs n ω I - xb n ω| * ‖Ln‖ := by
            refine (norm_sub_le _ _).trans ?_
            have h3 := norm_add_le (W - S) ((m - xs n ω I) • Sb n ω I)
            rw [norm_smul, Real.norm_eq_abs] at h3
            rw [norm_smul, Real.norm_eq_abs]
            linarith
        _ ≤ (η₁ + η₁) + (2 * δ) * M + δ * M := by
            have h1 : |m - xs n ω I| ≤ 2 * δ := by rw [abs_sub_comm]; exact hxs2
            have hW' := hR.trans (add_le_add ht hr)
            have h4 := mul_le_mul h1 hc (norm_nonneg _) (by positivity)
            have h5 := mul_le_mul ha he (norm_nonneg _) hδ0
            linarith
        _ = 2 * η₁ + 3 * δ * M := by ring
    have hpos : 0 ≤ 2 * η₁ + 3 * δ * M := by
      have := mul_nonneg hxs0.le (norm_nonneg (Lb - Sb n ω I))
      linarith
    rw [dist_eq_norm]
    calc ‖Lb - Sb n ω I‖ ≤ (2 * η₁ + 3 * δ * M) / xs n ω I := by
          rw [le_div_iff₀ hxs0, mul_comm]
          exact hnorm
      _ ≤ (2 * η₁ + 3 * δ * M) / (m / 2) := div_le_div_of_nonneg_left hpos (by positivity) hxs
      _ = 2 / m * (2 * η₁ + 3 * δ * M) := by field_simp
  -- choosing the constants
  rw [ENNReal.tendsto_nhds_zero]
  intro ε' hε'
  by_cases htop : ε' = ⊤
  · exact Eventually.of_forall fun _ => htop ▸ le_top
  set r := ε'.toReal with hrdef
  have hr : 0 < r := ENNReal.toReal_pos hε'.ne' htop
  have hr' : ENNReal.ofReal r = ε' := ENNReal.ofReal_toReal htop
  have hLm := measurable_lorenzProcL1 hXm hint hμ.ne'
  obtain ⟨M₁, hM₁⟩ := exists_norm_le_of_isTightMeasureSet hLm
    (isTightMeasureSet_range_map_of_tendstoInDistribution hLm hconv) (ε := r / 2)
    (by positivity)
  have htν : IsTightMeasureSet (range fun (_ : ℕ) => ν.map (id : Lp ℝ 1 unifP → Lp ℝ 1 unifP)) := by
    rw [Measure.map_id, range_const]
    exact isTightMeasureSet_singleton
  obtain ⟨M₂, hM₂⟩ := exists_norm_le_of_isTightMeasureSet (P := ν)
    (Y := fun (_ : ℕ) (f : Lp ℝ 1 unifP) => f) (fun _ => measurable_id) htν (ε := ε / 96)
    (by positivity)
  set M := max (max M₁ M₂ + 1) 1 with hMdef
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  have hMa : max M₁ M₂ + 1 ≤ M := le_max_left _ _
  have hMM₁ : M₁ ≤ M := by linarith [le_max_left M₁ M₂]
  have hMM₂ : M₂ ≤ M - 1 := by linarith [le_max_right M₁ M₂]
  set η := ε / 4 with hηdef
  set η₁ := η * m / 8 with hη₁def
  set δ := min (m / 4) (η * m / (12 * M)) with hδdef
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ4 : δ ≤ m / 4 := min_le_left _ _
  have hbound : 2 / m * (2 * η₁ + 3 * δ * M) ≤ η := by
    have hδM : δ * M ≤ η * m / 12 := by
      have := mul_le_mul_of_nonneg_right (min_le_right (m / 4) (η * m / (12 * M))) hM0
      calc δ * M ≤ η * m / (12 * M) * M := this
        _ = η * m / 12 := by field_simp
    have h3 : 2 / m * (2 * η₁ + 3 * (δ * M)) ≤ 2 / m * (2 * η₁ + 3 * (η * m / 12)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc 2 / m * (2 * η₁ + 3 * δ * M) = 2 / m * (2 * η₁ + 3 * (δ * M)) := by ring
      _ ≤ 2 / m * (2 * η₁ + 3 * (η * m / 12)) := h3
      _ = η := by rw [hη₁def]; field_simp; ring
  -- the bootstrap probabilities
  set ba : ℕ → Ω → ℝ := fun n ω => bootMean n fun I =>
    if δ < |xs n ω I - xb n ω| then 1 else 0 with hbadef
  set bc : ℕ → Ω → ℝ := fun n ω => bootMean n fun I =>
    if M < ‖Sb n ω I‖ then 1 else 0 with hbcdef
  set bt : ℕ → Ω → ℝ := fun n ω => bootMean n fun I =>
    if η₁ < Trem n ω I then 1 else 0 with hbtdef
  have hite0 : ∀ (p : Prop) [Decidable p], (0 : ℝ) ≤ if p then 1 else 0 := fun p _ => by
    split_ifs <;> norm_num
  have hite1 : ∀ (p : Prop) [Decidable p], (if p then (1 : ℝ) else 0) ≤ 1 := fun p _ => by
    split_ifs <;> norm_num
  -- the main inclusion
  have hincl : ∀ n, 0 < n →
      {ω | ε < dBL (bootLaw n fun I => bootLorenzProcL1 (fun i => X i ω) n I) ν} ⊆
      {ω | ε / 4 < dBL (bootLaw n fun I => Sb n ω I) ν} ∪ {ω | ε / 16 < ba n ω} ∪
        {ω | ε / 16 < bc n ω} ∪ {ω | ε / 16 < bt n ω} ∪ {ω | δ < |xb n ω - m|} ∪
        {ω | M < ‖lorenzProcL1 μ (fun i => X i ω) n‖} ∪ {ω | η₁ < Rn n ω} := by
    intro n hn ω hω
    have : Nonempty (Fin n → Fin n) := ⟨id⟩
    simp only [mem_ofPred_eq] at hω
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hcon
    obtain ⟨⟨⟨⟨⟨⟨h1, h2'⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hcon
    have hind : ∀ I, (if η < dist (bootLorenzProcL1 (fun i => X i ω) n I) (Sb n ω I)
        then (1 : ℝ) else 0) ≤ (if δ < |xs n ω I - xb n ω| then 1 else 0) +
          (if M < ‖Sb n ω I‖ then 1 else 0) + (if η₁ < Trem n ω I then 1 else 0) := by
      intro I
      have q1 := hite1 (η < dist (bootLorenzProcL1 (fun i => X i ω) n I) (Sb n ω I))
      have q2 := hite0 (δ < |xs n ω I - xb n ω|)
      have q3 := hite0 (M < ‖Sb n ω I‖)
      have q4 := hite0 (η₁ < Trem n ω I)
      by_cases ha : δ < |xs n ω I - xb n ω|
      · rw [ite_eq_left ha]
        linarith
      by_cases hc : M < ‖Sb n ω I‖
      · rw [ite_eq_left hc]
        linarith
      by_cases ht : η₁ < Trem n ω I
      · rw [ite_eq_left ht]
        linarith
      push Not at ha hc ht
      have hd := hkey n hn ω I hM0 hδ4 ha h5 hc h6 ht h7
      rw [ite_eq_right (not_lt.mpr (hd.trans hbound))]
      linarith
    have hbm : (bootMean n fun I => if η < dist (bootLorenzProcL1 (fun i => X i ω) n I)
        (Sb n ω I) then (1 : ℝ) else 0) ≤ ba n ω + bc n ω + bt n ω := by
      refine (bootMean_le_bootMean_of_le hind).trans_eq ?_
      rw [bootMean_add, bootMean_add]
    have hcpl := dBL_bootLaw_le (fun I => bootLorenzProcL1 (fun i => X i ω) n I)
      (fun I => Sb n ω I)
    have hmin : (bootMean n fun I => min 2 (dist (bootLorenzProcL1 (fun i => X i ω) n I)
        (Sb n ω I))) ≤ bootMean n fun I => 2 * (if η < dist
          (bootLorenzProcL1 (fun i => X i ω) n I) (Sb n ω I) then 1 else 0) + η := by
      refine bootMean_le_bootMean_of_le fun I => ?_
      split_ifs with h
      · linarith [min_le_left 2 (dist (bootLorenzProcL1 (fun i => X i ω) n I) (Sb n ω I))]
      · linarith [min_le_right 2 (dist (bootLorenzProcL1 (fun i => X i ω) n I) (Sb n ω I)),
          not_lt.mp h]
    rw [bootMean_two_mul_add_const] at hmin
    have htri := dBL_triangle (bootLaw n fun I => bootLorenzProcL1 (fun i => X i ω) n I)
      (bootLaw n fun I => Sb n ω I) ν
    linarith
  -- (A1) the linear part
  have hA1 : Tendsto (fun n => P {ω | ε / 4 < dBL (bootLaw n fun I => Sb n ω I) ν}) atTop
      (𝓝 0) := by
    refine tendsto_measure_lt_of_ae_tendsto_zero (fun n => ?_) hB' (by positivity)
    have : Nonempty (Fin n → Fin n) := ⟨id⟩
    exact measurable_dBL_unifLaw (T := fun I ω => Sb n ω I) (hSbm n) ν
  -- (A2) conditional Chebyshev for the bootstrap mean and the strong law for `X²`
  have hX2 : MemLp (X 0) 2 P := by
    have h := (memLp_map_measure_iff (μ := P) aestronglyMeasurable_id
      (hXm 0).aemeasurable).mp (by rw [hX.map_eq]; exact h2)
    exact h
  have hbam : ∀ n, Measurable (ba n) := fun n =>
    measurable_const.mul (Finset.measurable_sum _ fun I _ =>
      Measurable.ite (measurableSet_lt measurable_const
        (continuous_abs.measurable.comp ((hxsm n I).sub (hxbm n))))
        measurable_const measurable_const)
  have hA2 : Tendsto (fun n => P {ω | ε / 16 < ba n ω}) atTop (𝓝 0) := by
    refine tendsto_measure_lt_of_ae_tendsto_zero hbam ?_ (by positivity)
    have hsl := strong_law_ae_real (fun i ω => X i ω ^ 2) hX2.integrable_sq
      (fun i j hij => (hX.indep.indepFun hij).comp (measurable_id.pow_const 2)
        (measurable_id.pow_const 2))
      (fun i => (hX.identDistrib i).comp (measurable_id.pow_const 2))
    filter_upwards [hsl] with ω hω
    have hlim : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹ * ((∑ i ∈ Finset.range n, X i ω ^ 2) / n)) /
        δ ^ 2) atTop (𝓝 0) := by
      have := ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul hω).div_const
        (δ ^ 2)
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun n => bootMean_nonneg_of_forall_nonneg
      fun I => hite0 _) ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hcheb : ba n ω ≤ (bootMean n fun I => (xs n ω I - xb n ω) ^ 2) / δ ^ 2 := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      show δ ^ 2 * bootMean n (fun I => if δ < |xs n ω I - xb n ω| then (1 : ℝ) else 0) ≤ _
      rw [← bootMean_const_mul]
      refine bootMean_le_bootMean_of_le fun I => ?_
      split_ifs with h
      · rw [mul_one, ← sq_abs (xs n ω I - xb n ω)]
        exact (pow_lt_pow_left₀ h hδ0.le two_ne_zero).le
      · rw [mul_zero]
        positivity
    have hvar : (bootMean n fun I => (xs n ω I - xb n ω) ^ 2) ≤
        (n : ℝ)⁻¹ * ((∑ i ∈ Finset.range n, X i ω ^ 2) / n) := by
      have h := BootstrapL1.bootMean_norm_sq_le hn (fun i => X i ω) (ContinuousLinearMap.id ℝ ℝ)
      have e : ∀ I : Fin n → Fin n, (xs n ω I - xb n ω) ^ 2 = (n : ℝ)⁻¹ *
          ‖(ContinuousLinearMap.id ℝ ℝ) (BootstrapL1.sum (fun i => X i ω) n I)‖ ^ 2 := by
        intro I
        simp only [hxsdef, hxbdef, sampleMean_resample_sub, ContinuousLinearMap.id_apply,
          BootstrapL1.sum, smul_eq_mul, Real.norm_eq_abs, sq_abs]
        rw [mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        ring
      simp_rw [e]
      rw [bootMean_const_mul]
      refine mul_le_mul_of_nonneg_left (h.trans_eq ?_) (inv_nonneg.mpr (Nat.cast_nonneg n))
      simp only [ContinuousLinearMap.id_apply, Real.norm_eq_abs, sq_abs]
      rw [Fin.sum_univ_eq_sum_range (fun i => X i ω ^ 2), div_eq_inv_mul]
    exact hcheb.trans (div_le_div_of_nonneg_right hvar (by positivity))
  -- (A3) conditional tightness of the linear part
  have hbcm : ∀ n, Measurable (bc n) := fun n =>
    measurable_const.mul (Finset.measurable_sum _ fun I _ =>
      Measurable.ite (measurableSet_lt measurable_const (hSbm n I).norm)
        measurable_const measurable_const)
  set hcl : Lp ℝ 1 unifP → ℝ := fun f => min 1 (max 0 (‖f‖ - (M - 1))) with hcldef
  have hclc : Continuous hcl :=
    continuous_const.min (continuous_const.max (continuous_norm.sub continuous_const))
  have hclBL : hcl ∈ BL1 (Lp ℝ 1 unifP) := by
    refine ⟨fun f => ?_, LipschitzWith.of_dist_le_mul fun f g => ?_⟩
    · have h0 : 0 ≤ hcl f := le_min zero_le_one (le_max_left _ _)
      rw [abs_of_nonneg h0]
      exact min_le_left _ _
    · rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm]
      have hn := abs_norm_sub_norm_le f g
      rw [abs_le] at hn ⊢
      constructor <;> simp only [hcldef, min_def, max_def] <;> split_ifs <;> linarith
  have hclν : ∫ f, hcl f ∂ν ≤ ε / 96 := by
    have hS : MeasurableSet {f : Lp ℝ 1 unifP | M - 1 < ‖f‖} :=
      measurableSet_lt measurable_const measurable_norm
    have hle : ∀ f, hcl f ≤ ({f : Lp ℝ 1 unifP | M - 1 < ‖f‖}.indicator 1) f := by
      intro f
      by_cases hf : M - 1 < ‖f‖
      · rw [indicator_of_mem (show f ∈ {f : Lp ℝ 1 unifP | M - 1 < ‖f‖} from hf)]
        exact min_le_left _ _
      · rw [indicator_of_notMem (show f ∉ {f : Lp ℝ 1 unifP | M - 1 < ‖f‖} from hf)]
        have : max 0 (‖f‖ - (M - 1)) = 0 := max_eq_left (by linarith [not_lt.mp hf])
        simp only [hcldef, this]
        norm_num
    have hint1 : Integrable hcl ν := Integrable.of_bound hclc.aestronglyMeasurable 1
      (ae_of_all _ fun f => by rw [Real.norm_eq_abs]; exact hclBL.1 f)
    calc ∫ f, hcl f ∂ν ≤ ∫ f, ({f : Lp ℝ 1 unifP | M - 1 < ‖f‖}.indicator 1) f ∂ν :=
          integral_mono hint1 ((integrable_const (1 : ℝ)).indicator hS) hle
      _ = ν.real {f : Lp ℝ 1 unifP | M - 1 < ‖f‖} := integral_indicator_one hS
      _ ≤ ν.real {f : Lp ℝ 1 unifP | M₂ < ‖f‖} := measureReal_mono fun f hf => by
          simp only [mem_ofPred_eq] at hf ⊢
          linarith
      _ ≤ ε / 96 := hM₂ 0
  have hbcle : ∀ n ω, bc n ω ≤ ε / 96 + dBL (bootLaw n fun I => Sb n ω I) ν := by
    intro n ω
    have : Nonempty (Fin n → Fin n) := ⟨id⟩
    have h1 : bc n ω ≤ bootMean n fun I => hcl (Sb n ω I) := by
      refine bootMean_le_bootMean_of_le fun I => ?_
      split_ifs with h
      · have : 1 < ‖Sb n ω I‖ - (M - 1) := by linarith
        simp only [hcldef, max_eq_right (by linarith : (0 : ℝ) ≤ ‖Sb n ω I‖ - (M - 1)),
          min_eq_left this.le, le_refl]
      · exact le_min zero_le_one (le_max_left _ _)
    have h2' := BootstrapL1.integral_bootLaw (fun I => Sb n ω I) hclc
    have h3 := abs_integral_sub_le_dBL (μ := bootLaw n fun I => Sb n ω I) (ν := ν) hclBL
    rw [h2'] at h3
    linarith [(abs_le.mp h3).2]
  have hA3 : Tendsto (fun n => P {ω | ε / 16 < bc n ω}) atTop (𝓝 0) := by
    have hae : ∀ᵐ ω ∂P, Tendsto (fun n => max (bc n ω - ε / 32) 0) atTop (𝓝 0) := by
      filter_upwards [hB'] with ω hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hω.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 96))] with n hn
      have := hbcle n ω
      exact (max_eq_right (by linarith)).symm
    have hg := tendsto_measure_lt_of_ae_tendsto_zero (P := P)
      (f := fun n ω => max (bc n ω - ε / 32) 0)
      (fun n => ((hbcm n).sub_const _).max measurable_const) hae (c := ε / 32) (by positivity)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg (fun _ => bot_le)
      fun n => measure_mono fun ω hω => ?_
    simp only [mem_ofPred_eq] at hω ⊢
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  -- (A4) the bootstrap remainder
  have hK : MemLp (fun ω => intSurvivalFn (cdf μ) (X 0 ω)) 2 P :=
    hX2.of_le (((isCDF_cdf μ).continuous_intSurvivalFn.measurable.comp
      (hXm 0)).aestronglyMeasurable) (ae_of_all _ fun ω => by
        simp only [Real.norm_eq_abs]
        exact (isCDF_cdf μ).abs_intSurvivalFn_le_abs _)
  obtain ⟨hbtm, hbtI⟩ := tendsto_bootMean_remainder hX hK (ε := η₁) (by positivity)
  have hA4 : Tendsto (fun n => P {ω | ε / 16 < bt n ω}) atTop (𝓝 0) :=
    tendsto_measure_lt_of_integral hbtm
      (fun n ω => bootMean_nonneg_of_forall_nonneg fun I => hite0 _)
      (fun n ω => (bootMean_le_bootMean_of_le fun I => hite1 _).trans_eq
        (bootMean_const_of_any n 1)) hbtI (by positivity)
  -- (A5) the strong law, (A6) tightness of `𝕃_n`, (A7) the remainder of the data
  have hA5 : Tendsto (fun n => P {ω | δ < |xb n ω - m|}) atTop (𝓝 0) := by
    have := tendstoInMeasure_iff_norm.mp (tendstoInMeasure_sampleMean hX hint) δ hδ0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ => bot_le)
      fun n => measure_mono fun ω hω => ?_
    simp only [mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
    exact hω.le
  have hA6 : ∀ n, P {ω | M < ‖lorenzProcL1 μ (fun i => X i ω) n‖} ≤ ENNReal.ofReal (r / 2) :=
    fun n => by
      rw [← ofReal_measureReal (measure_ne_top _ _)]
      refine ENNReal.ofReal_le_ofReal ((measureReal_mono fun ω hω => ?_).trans (hM₁ n))
      simp only [mem_ofPred_eq] at hω ⊢
      exact lt_of_le_of_lt hMM₁ hω
  have hA7 : Tendsto (fun n => P {ω | η₁ < Rn n ω}) atTop (𝓝 0) := by
    have := tendstoInMeasure_iff_norm.mp (tendstoInMeasure_iqProcL1_sub_linL1 hX hW
      (condC2_of_integrable hint)) η₁ (by positivity)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ => bot_le)
      fun n => measure_mono fun ω hω => ?_
    simp only [mem_ofPred_eq, sub_zero] at hω ⊢
    exact hω.le
  -- combining
  have hsmall : ∀ {f : ℕ → ℝ≥0∞}, Tendsto f atTop (𝓝 0) →
      ∀ᶠ n in atTop, f n ≤ ENNReal.ofReal (r / 12) := fun hf =>
    hf.eventually (Iic_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity)))
  filter_upwards [hsmall hA1, hsmall hA2, hsmall hA3, hsmall hA4, hsmall hA5, hsmall hA7,
    eventually_gt_atTop 0] with n e1 e2 e3 e4 e5 e7 hn
  calc P {ω | ε < dBL (bootLaw n fun I => bootLorenzProcL1 (fun i => X i ω) n I) ν}
      ≤ P ({ω | ε / 4 < dBL (bootLaw n fun I => Sb n ω I) ν} ∪ {ω | ε / 16 < ba n ω} ∪
        {ω | ε / 16 < bc n ω} ∪ {ω | ε / 16 < bt n ω} ∪ {ω | δ < |xb n ω - m|} ∪
        {ω | M < ‖lorenzProcL1 μ (fun i => X i ω) n‖} ∪ {ω | η₁ < Rn n ω}) :=
        measure_mono (hincl n hn)
    _ ≤ P {ω | ε / 4 < dBL (bootLaw n fun I => Sb n ω I) ν} + P {ω | ε / 16 < ba n ω} +
        P {ω | ε / 16 < bc n ω} + P {ω | ε / 16 < bt n ω} + P {ω | δ < |xb n ω - m|} +
        P {ω | M < ‖lorenzProcL1 μ (fun i => X i ω) n‖} + P {ω | η₁ < Rn n ω} := by
      refine (measure_union_le _ _).trans (add_le_add_left ?_ _)
      refine (measure_union_le _ _).trans (add_le_add_left ?_ _)
      refine (measure_union_le _ _).trans (add_le_add_left ?_ _)
      refine (measure_union_le _ _).trans (add_le_add_left ?_ _)
      refine (measure_union_le _ _).trans (add_le_add_left ?_ _)
      exact measure_union_le _ _
    _ ≤ ENNReal.ofReal (r / 12) + ENNReal.ofReal (r / 12) + ENNReal.ofReal (r / 12) +
        ENNReal.ofReal (r / 12) + ENNReal.ofReal (r / 12) + ENNReal.ofReal (r / 2) +
        ENNReal.ofReal (r / 12) := by
      gcongr
      exact hA6 n
    _ = ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    _ = ε' := hr'

/-- **The bootstrap for the Lorenz process in `A(0, 1)`** (primitives in `C([0, 1])`): for an
i.i.d. sample with law `μ`, `0 < E X` and `E X² < ∞`, `𝕃_n ⇝ ν ∘ primL1⁻¹` in `A(0, 1)` and
`d_BL(𝓛^*(𝕃_n^*), ν ∘ primL1⁻¹) → 0` in probability, `ν` the `L¹` limit (`IsLorenzLawL1 μ ν`). -/
theorem lorenz_bootstrap_alex (hX : IIDSample μ P X) (hμ : 0 < ∫ x, x ∂μ) (h2 : MemLp id 2 μ) :
    ∃ ν : Measure (Lp ℝ 1 unifP), ∃ _ : IsGaussian ν, IsLorenzLawL1 μ ν ∧
      TendstoInDistribution (fun n ω => primL1 (lorenzProcL1 μ (fun i => X i ω) n)) atTop id
        (fun _ => P) (ν.map primL1) ∧
      ∀ ε > 0, Tendsto (fun n => P {ω | ε < dBL (bootLaw n fun I =>
        primL1 (bootLorenzProcL1 (fun i => X i ω) n I)) (ν.map primL1)}) atTop (𝓝 0) := by
  obtain ⟨ν, hG, hlaw, hconv, hboot⟩ := lorenz_bootstrap_l1 hX hμ h2
  refine ⟨ν, hG, hlaw, ?_, fun ε hε => ?_⟩
  · have h := Core.tendstoInDistribution_map_id (hconv.continuous_comp primL1.continuous)
    rwa [Function.comp_id] at h
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hboot ε hε)
      (fun _ => bot_le) fun n => measure_mono fun ω hω => ?_
    simp only [mem_ofPred_eq] at hω ⊢
    have h := dBL_bootLaw_map_le lipschitzWith_primL1 n
      (fun I => bootLorenzProcL1 (fun i => X i ω) n I) ν
    rw [NNReal.coe_one, max_self, one_mul] at h
    linarith

/-- **The bootstrap for the Gini coefficient**: for an i.i.d.
sample with law `μ`, `0 < E X` and `E X² < ∞`,
`d_BL(𝓛^*(√n (ĝ_n^* - ĝ_n)), N(0, E γ(X)²)) → 0` in probability, `ĝ_n^*` the Gini coefficient
of the resample (`0` when `X̄_n^* = 0`). -/
theorem gini_bootstrap (hX : IIDSample μ P X) (hμ : 0 < ∫ x, x ∂μ) (h2 : MemLp id 2 μ) :
    ∀ ε > 0, Tendsto (fun n => P {ω | ε < dBL (bootLaw n fun I => √(n : ℝ) *
      (empGini (resample (fun i => X i ω) n I) n - empGini (fun i => X i ω) n))
      (gaussianReal 0 (∫ y, giniInfl μ y ^ 2 ∂μ).toNNReal)}) atTop (𝓝 0) := by
  intro ε hε
  have := hX.isProbabilityMeasure
  have hint : Integrable id μ := h2.integrable one_le_two
  obtain ⟨ν, hG, -, hconv, hboot⟩ := lorenz_bootstrap_l1 hX hμ h2
  have hlim := gini_limit hX hμ.ne' h2
  have hc := Core.tendstoInDistribution_map_id (hconv.continuous_comp giniFunctional.continuous)
  rw [Function.comp_id] at hc
  have hc' : TendstoInDistribution
      (fun (n : ℕ) ω => √(n : ℝ) * (empGini (fun i => X i ω) n - gini μ)) atTop id
      (fun _ => P) (ν.map giniFunctional) :=
    hc.congr (fun n => ae_of_all _ fun ω => by
      simp only [Function.comp_apply, sqrt_mul_empGini_sub_eq_giniFunctional hint])
      (ae_of_all _ fun _ => rfl)
  have e := tendsto_nhds_unique hc'.tendsto hlim.tendsto
  have e' : ν.map giniFunctional = gaussianReal 0 (∫ y, giniInfl μ y ^ 2 ∂μ).toNNReal := by
    simpa [Measure.map_id] using congrArg Subtype.val e
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hboot (ε / 2) (by positivity)) (fun _ => bot_le) fun n => measure_mono fun ω hω => ?_
  simp only [mem_ofPred_eq] at hω ⊢
  have h := dBL_bootLaw_map_le lipschitzWith_giniFunctional n
    (fun I => bootLorenzProcL1 (fun i => X i ω) n I) ν
  simp only [sqrt_mul_empGini_resample_sub] at hω
  rw [e'] at h
  have h22 : max 1 ((2 : ℝ≥0) : ℝ) = 2 := by norm_num
  rw [h22] at h
  linarith

end Process

end QuantileProcess.IntegratedQuantile
