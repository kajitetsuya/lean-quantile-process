/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.EfficiencyWReg
import QuantileProcess.IntegratedQuantile.EfficiencyWIntegral
import QuantileProcess.IntegratedQuantile.EfficiencyRemarks
import QuantileProcess.IntegratedQuantile.LorenzGini
import QuantileProcess.IntegratedQuantile.LorenzUniformLimit
import QuantileProcess.IntegratedQuantile.LorenzBootUniform

/-!
# Efficiency of the empirical Lorenz curve

Setting of the efficiency results: a sample of size `n` is `x : Fin n → ℝ` with law `Pⁿ`
(`sampleLaw P n`), and the local alternatives are the bounded tilts `P_{n,h}` (`pathLaw P h n`).
The parameter is the Lorenz curve `L_R = GL_R/μ(R)` of a law `R`, `μ(R) = ∫ x dR`, and the
estimator is the empirical Lorenz curve `L̂_n = GL_n/X̄_n` of the sample (`L̂_n(u) = u` when
`X̄_n = 0`):

* in `L¹(0, 1)`: the parameter `lorenzL1 R` and the estimator `empLorenzL1 (finSeq x) n`, the
  class of `L̂_n` (`empLorenzL1 y n` is defined for all data `y : ℕ → ℝ`);
* in `A(0, 1)` (primitives in `C([0, 1])`): their images under `primL1`;
* in `C([0, 1])`: `lorenzC R` and `empLorenzC (finSeq x) n`.

For a probability measure `R` with a finite mean, `lorenzL1 R = μ(R)⁻¹ GL_R` in `L¹(0, 1)` and
`lorenzC R = μ(R)⁻¹ GL_R` in `C([0, 1])` (`lorenzL1_eq_smul_genLorenzL1`,
`lorenzC_eq_smul_genLorenzC`); every bounded tilt of such a law has a finite mean
(`integrable_id_pathLaw`), so only these values of the parameter enter regularity and efficiency.

Results:

* `lorenz_efficient_l1`, `lorenz_efficient_alex`: if `E X² < ∞` and `0 < μ`, then `L̂_n` is
  regular and efficient for `L` in `L¹(0, 1)` and in `A(0, 1)`, asymptotically linear with the
  influence function `ℓ_x = (ψ_x - (x - μ) L)/μ` (`ellL1`).
* `lorenz_efficient_unif`: if moreover `Q` is continuous on `(0, 1)`, `L̂_n` is regular and
  efficient in `C([0, 1])`, with influence function `w ↦ (w - w(1) L)/μ` applied to the
  continuous influence function `φ_x` of `GL_n` (`efficiency_uniform_reg`);
  `lorenz_efficient_unif_ell`: this influence function agrees on `[0, 1]` with `ℓ_x` (`ellL`)
  for `x` in the support.
* `lorenz_not_regular_l1`, `lorenz_not_regular_alex`, `lorenz_not_regular_unif`,
  `lorenz_no_regular_of_not_memLp`: if `X ≥ 0` almost surely, `0 < μ < ∞` and `E X² = ∞`, no
  estimator sequence of `L` is regular in any of the three spaces.

Nonnegativity of `X` is used only for the impossibility statements (through `gini_not_regular`);
the efficiency statements hold for every law with `E X² < ∞` and `μ > 0`. The bounded tilts of
a law with `X ≥ 0` almost surely also have `X ≥ 0` almost surely (they are absolutely continuous
with respect to it), so the model of nonnegative laws contains them.

Proofs. Efficiency follows from `asympLin_regular_efficient`. The asymptotic linearity of `L̂_n` comes
from that of `GL_n` (`efficiency_integral_reg` in `L¹(0, 1)`, `efficiency_uniform_reg` in
`C([0, 1])`) and the quotient identity
`√n (GL_n/X̄_n - GL/μ) - n^{-1/2} ∑ ℓ_{X_i} = X̄_n⁻¹ Δ_n + (X̄_n⁻¹ - μ⁻¹) Z_n`, with `Δ_n → 0` in
probability and `Z_n` bounded in probability (`quotient_remainder_small`); the central limit
theorem for the influence function from `lorenz_l1_clt` (in `L¹(0, 1)`) and from
`efficiency_uniform_reg`'s representation (in `C([0, 1])`); the derivative along bounded tilts
from that of `GL` and the exact mean `μ(P_{t,h}) = μ + t P[hx]` (`tendsto_inv_smul_quotient`).
Impossibility: `giniCoef R = 1 + giniFunctional (lorenzL1 R)` for every probability measure `R`
with a finite mean (`giniCoef_eq_one_add_giniFunctional`), so a regular estimator of `L` in any of
the three spaces gives, through a continuous linear functional, a regular estimator of the Gini
coefficient, which `gini_not_regular` excludes.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core QuantileProcess.External
open scoped ENNReal NNReal

/-! ### The estimator in `L¹(0, 1)` -/

/-- The empirical Lorenz curve `L̂_n` of the data `x` as an element of `L¹(0, 1)`
(`L̂_n(u) = u` when `X̄_n = 0`). -/
noncomputable def empLorenzL1 (x : ℕ → ℝ) (n : ℕ) : Lp ℝ 1 unifP :=
  (memLp_empLorenz x n).toLp _

/-- `X̄_n` of a sample `x : Fin n → ℝ`, extended by `0`. -/
theorem sampleMean_finSeq {n : ℕ} (x : Fin n → ℝ) :
    sampleMean (finSeq x) n = (n : ℝ)⁻¹ * ∑ i, x i := by
  rw [sampleMean, Finset.sum_range]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [finSeq, i.2]

theorem empLorenzL1_of_ne {x : ℕ → ℝ} {n : ℕ} (h : sampleMean x n ≠ 0) :
    empLorenzL1 x n = (sampleMean x n)⁻¹ • genLorenzL1 (empCdf x n) := by
  have hn := pos_of_sampleMean_ne_zero h
  have hm : MemLp (intQuantileFn (empCdf x n)) 1 unifP :=
    memLp_one_iff_integrable.mpr (integrableOn_intQuantileFn_empCdf x hn)
  rw [empLorenzL1, effInt_genLorenzL1_of_memLp hm, ← MemLp.toLp_const_smul]
  refine MemLp.toLp_congr _ _ (Eventually.of_forall fun u => ?_)
  simp [empLorenz, h, div_eq_inv_mul]

/-- `√n (L̂_n - L) = √n (empLorenzL1 x n - lorenzLp F)` when `GL ∈ L¹(0, 1)`. -/
theorem lorenzLpOf_eq_smul_empLorenzL1_sub {F : ℝ → ℝ}
    (hGL : IntegrableOn (intQuantileFn F) (Ioo 0 1)) (x : ℕ → ℝ) (n : ℕ) :
    lorenzLpOf F x n = √(n : ℝ) • (empLorenzL1 x n - lorenzLp F) := by
  rw [lorenzLpOf_eq_toLp hGL, empLorenzL1, lorenzLp_eq_toLp (memLp_lorenzFn hGL),
    ← MemLp.toLp_sub, ← MemLp.toLp_const_smul]
  refine MemLp.toLp_congr _ _ (Eventually.of_forall fun u => ?_)
  simp

/-- The Lorenz process in `L¹(0, 1)` is `√n (L̂_n - L)` through `empLorenzL1`. -/
theorem lorenzProcL1_eq_smul_empLorenzL1_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (x : ℕ → ℝ) (n : ℕ) :
    lorenzProcL1 μ x n = √(n : ℝ) • (empLorenzL1 x n - lorenzL1 μ) :=
  lorenzLpOf_eq_smul_empLorenzL1_sub (integrableOn_genLorenz_of_integrable hint) x n

/-- `x ↦ L̂_n` is Borel measurable on `ℕ → ℝ`. -/
theorem measurable_empLorenzL1 (n : ℕ) : Measurable fun x : ℕ → ℝ => empLorenzL1 x n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have e : (fun x : ℕ → ℝ => empLorenzL1 x 0) = fun _ => empLorenzL1 0 0 := by
      funext x
      exact MemLp.toLp_congr _ _ (Eventually.of_forall fun u => by
        simp [empLorenz, sampleMean_zero])
    rw [e]
    exact measurable_const
  · set μ₁ : Measure ℝ := Measure.dirac 1
    have hint : Integrable id μ₁ := integrable_dirac (by simp)
    have h1 : ∫ x, x ∂μ₁ ≠ 0 := by simp [μ₁]
    have hGL := integrableOn_genLorenz_of_integrable hint
    have hsq : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hn)
    have e : (fun x : ℕ → ℝ => empLorenzL1 x n) =
        fun x => (√(n : ℝ))⁻¹ • lorenzLpOf (cdf μ₁) x n + lorenzLp (cdf μ₁) := by
      funext x
      rw [lorenzLpOf_eq_smul_empLorenzL1_sub hGL, smul_smul, inv_mul_cancel₀ hsq, one_smul,
        sub_add_cancel]
    rw [e]
    exact ((measurable_lorenzLpOf hGL (intQuantileFn_cdf_one_ne_zero hint h1) n).const_smul
      ((√(n : ℝ))⁻¹)).add_const _

theorem measurable_empLorenzL1_finSeq (n : ℕ) :
    Measurable fun x : Fin n → ℝ => empLorenzL1 (finSeq x) n :=
  (measurable_empLorenzL1 n).comp (Core.continuous_finSeq n).measurable

theorem measurable_empLorenzC_finSeq (n : ℕ) :
    Measurable fun x : Fin n → ℝ => empLorenzC (finSeq x) n :=
  (measurable_empLorenzC n).comp (Core.continuous_finSeq n).measurable

/-! ### The parameter -/

section Parameter

variable {R : Measure ℝ} [IsProbabilityMeasure R]

/-- `lorenzL1 R = μ(R)⁻¹ GL_R` in `L¹(0, 1)` for a law with a finite mean. -/
theorem lorenzL1_eq_smul_genLorenzL1 (hR : Integrable id R) :
    lorenzL1 R = (∫ x, x ∂R)⁻¹ • genLorenzL1 (cdf R) := by
  have hGL := integrableOn_genLorenz_of_integrable hR
  have hm : MemLp (intQuantileFn (cdf R)) 1 unifP := memLp_one_iff_integrable.mpr hGL
  rw [lorenzL1, lorenzLp_eq_toLp (memLp_lorenzFn hGL), effInt_genLorenzL1_of_memLp hm,
    ← MemLp.toLp_const_smul]
  refine MemLp.toLp_congr _ _ (Eventually.of_forall fun u => ?_)
  simp [lorenzFn, intQuantileFn_cdf_one hR, div_eq_inv_mul]

/-- `GL_R(1) = μ(R)`. -/
theorem genLorenzC_one (hR : Integrable id R) : genLorenzC R 1 = ∫ x, x ∂R := by
  rw [genLorenzC_eq (isIntegrableCDF_cdf hR), intQuantileFnC_apply (isIntegrableCDF_cdf hR),
    Set.Icc.coe_one, intQuantileFn_cdf_one hR]

/-- `lorenzC R = μ(R)⁻¹ GL_R` in `C([0, 1])` for a law with a finite mean. -/
theorem lorenzC_eq_smul_genLorenzC (hR : Integrable id R) :
    lorenzC R = (∫ x, x ∂R)⁻¹ • genLorenzC R := by
  rw [lorenzC, lorenzFnC, intQuantileFn_cdf_one hR, genLorenzC_eq (isIntegrableCDF_cdf hR)]

/-- `C([0, 1]) ⊆ L¹(0, 1)` maps the Lorenz curve to the Lorenz curve. -/
theorem contToL1_lorenzC (hR : Integrable id R) : contToL1 (lorenzC R) = lorenzL1 R := by
  rw [lorenzC_eq_smul_genLorenzC hR, map_smul,
    ← effRemark_genLorenzL1_eq_contToL1 (isIntegrableCDF_cdf hR), lorenzL1_eq_smul_genLorenzL1 hR]

/-- `∫_0^1 GL_G` through the primitive (`0` if `GL_G ∉ L¹(0, 1)`, as is the integral). -/
theorem primL1_genLorenzL1_one (G : ℝ → ℝ) :
    primL1 (genLorenzL1 G) 1 = ∫ u in Ioo 0 1, intQuantileFn G u := by
  rw [primL1_apply, Set.Icc.coe_one]
  by_cases hG : MemLp (intQuantileFn G) 1 unifP
  · rw [effInt_genLorenzL1_of_memLp hG]
    exact integral_congr_ae hG.coeFn_toLp
  · have h0 : genLorenzL1 G = 0 := by
      unfold genLorenzL1
      simp [hG]
    have hG' : ¬ Integrable (intQuantileFn G) (volume.restrict (Ioo (0 : ℝ) 1)) := by
      rwa [memLp_one_iff_integrable] at hG
    rw [h0, integral_undef hG']
    exact (integral_congr_ae (Lp.coeFn_zero (E := ℝ) (p := 1) (μ := unifP))).trans
      (integral_zero _ _)

/-- **The Gini coefficient through the Lorenz curve**: `giniCoef R = 1 - 2 ∫_0^1 L_R` for a
probability measure `R` with a finite mean. -/
theorem giniCoef_eq_one_add_giniFunctional (hR : Integrable id R) :
    giniCoef R = 1 + giniFunctional (lorenzL1 R) := by
  rw [lorenzL1_eq_smul_genLorenzL1 hR, map_smul, giniFunctional_apply, smul_eq_mul,
    primL1_genLorenzL1_one, giniCoef, areaS]
  ring

end Parameter

/-! ### Bounded tilts -/

section Tilt

variable {P : Measure ℝ} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- Every bounded tilt `P_{n,h}` has a finite mean when `P` does. -/
theorem integrable_id_pathLaw (hP1 : Integrable id P) {h : ℝ → ℝ} (hh : BddScore P h) (n : ℕ) :
    Integrable id (pathLaw P h n) := by
  unfold pathLaw
  split_ifs with hc
  · have hs0 := supNorm_nonneg hh
    have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.mpr ((pow_nonneg hs0 2).trans_lt hc.1)
    have ht : |(√(n : ℝ))⁻¹| * supNorm h < 1 := by
      rw [abs_of_pos (inv_pos.mpr hsq), inv_mul_lt_iff₀ hsq, mul_one]
      exact (Real.lt_sqrt hs0).mpr hc.1
    exact Core.integrable_tilt hh ht hP1
  · exact hP1

/-- The mean along a bounded tilt: `(μ(P_{t,h}) - μ)/t = P[h x]` for small `t ≠ 0`. -/
theorem tendsto_mean_tilt (hP1 : Integrable id P) {h : ℝ → ℝ} (hh : BddScore P h) :
    Tendsto (fun t : ℝ => t⁻¹ * (∫ x, x ∂(tilt P h t) - ∫ x, x ∂P)) (𝓝[≠] 0)
      (𝓝 (∫ x, h x * x ∂P)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_tilt_ne hh] with t ⟨ht0, ht⟩
  rw [gini_integral_tilt_id hP1 hh ht, add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ ht0,
    one_mul]

end Tilt

/-! ### Stochastic lemmas in the sample model -/

/-- **The quotient remainder.** If `√n |m_n - μ|` and `‖Z_n‖` are bounded in probability,
`Δ_n → 0` in probability and `D_n = m_n⁻¹ Δ_n + (m_n⁻¹ - μ⁻¹) Z_n` where `m_n ≠ 0`, then
`D_n → 0` in probability. -/
theorem quotient_remainder_small {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (Q : ∀ n : ℕ, Measure (Fin n → ℝ)) {μ : ℝ} (hμ : μ ≠ 0)
    (m : ∀ n : ℕ, (Fin n → ℝ) → ℝ) (Δ Z D : ∀ n : ℕ, (Fin n → ℝ) → B)
    (hV : ∀ η : ℝ≥0∞, η ≠ 0 → ∃ R : ℝ, ∀ n,
      Q n {x | R < √(n : ℝ) * |m n x - μ|} ≤ η)
    (hZ : ∀ η : ℝ≥0∞, η ≠ 0 → ∃ R : ℝ, ∀ n, Q n {x | R < ‖Z n x‖} ≤ η)
    (hΔ : ∀ ε > 0, Tendsto (fun n => Q n {x | ε ≤ ‖Δ n x‖}) atTop (𝓝 0))
    (hD : ∀ n x, m n x ≠ 0 → D n x = (m n x)⁻¹ • Δ n x + ((m n x)⁻¹ - μ⁻¹) • Z n x) :
    ∀ ε > 0, Tendsto (fun n => Q n {x | ε ≤ ‖D n x‖}) atTop (𝓝 0) := by
  intro ε hε
  rw [ENNReal.tendsto_atTop_zero]
  intro η hη
  have hη3 : 0 < η / 3 := ENNReal.div_pos hη.ne' (by norm_num)
  obtain ⟨R₁, hR₁⟩ := hV _ hη3.ne'
  obtain ⟨R₂, hR₂⟩ := hZ _ hη3.ne'
  set A : ℝ := max R₁ 1 with hA
  set C : ℝ := max R₂ 0 with hC
  have hA0 : 0 < A := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hC0 : 0 ≤ C := le_max_right _ _
  have hμa : 0 < |μ| := abs_pos.mpr hμ
  have hμ2 : 0 < μ ^ 2 := by positivity
  have hδ : 0 < ε * |μ| / 4 := by positivity
  obtain ⟨N₁, hN₁⟩ := ENNReal.tendsto_atTop_zero.mp (hΔ _ hδ) _ hη3
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop
      (max (2 * A / |μ|) (4 * A * C / (ε * μ ^ 2))))
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hs : max (2 * A / |μ|) (4 * A * C / (ε * μ ^ 2)) < √(n : ℝ) :=
    hN₂ n (le_of_max_le_right hn)
  have hs1 : 2 * A < √(n : ℝ) * |μ| :=
    (div_lt_iff₀ hμa).mp (lt_of_le_of_lt (le_max_left _ _) hs)
  have hs2 : 4 * A * C < √(n : ℝ) * (ε * μ ^ 2) :=
    (div_lt_iff₀ (by positivity)).mp (lt_of_le_of_lt (le_max_right _ _) hs)
  have hspos : 0 < √(n : ℝ) := by
    by_contra hc
    push Not at hc
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hc hμa.le]
  have hsub : {x | ε ≤ ‖D n x‖} ⊆ ({x | R₁ < √(n : ℝ) * |m n x - μ|} ∪ {x | R₂ < ‖Z n x‖}) ∪
      {x | ε * |μ| / 4 ≤ ‖Δ n x‖} := by
    intro x hx
    simp only [mem_ofPred_eq] at hx
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_le] at hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    have h1' : √(n : ℝ) * |m n x - μ| ≤ A := h1.trans (le_max_left _ _)
    have h2' : ‖Z n x‖ ≤ C := h2.trans (le_max_left _ _)
    have hdev : 2 * |m n x - μ| < |μ| := by
      by_contra hc
      push Not at hc
      nlinarith [mul_le_mul_of_nonneg_left hc hspos.le]
    have hma : |μ| / 2 < |m n x| := by
      have := abs_sub_abs_le_abs_sub μ (m n x)
      rw [abs_sub_comm] at this
      linarith
    have hm0 : m n x ≠ 0 := fun h0 => by
      rw [h0, abs_zero] at hma
      linarith
    have hmpos : 0 < |m n x| := abs_pos.mpr hm0
    rw [hD n x hm0] at hx
    have hb := norm_add_le ((m n x)⁻¹ • Δ n x) (((m n x)⁻¹ - μ⁻¹) • Z n x)
    have hdiff : |(m n x)⁻¹ - μ⁻¹| = |m n x - μ| / (|m n x| * |μ|) := by
      rw [inv_sub_inv hm0 hμ, abs_div, abs_mul, abs_sub_comm]
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, hdiff] at hb
    have t1 : |m n x|⁻¹ * ‖Δ n x‖ < ε / 2 := by
      rw [inv_mul_lt_iff₀ hmpos]
      nlinarith [mul_lt_mul_of_pos_left hma (half_pos hε)]
    have t2 : |m n x - μ| / (|m n x| * |μ|) * ‖Z n x‖ < ε / 2 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (mul_pos hmpos hμa)]
      have f1 : √(n : ℝ) * |m n x - μ| * ‖Z n x‖ ≤ A * C :=
        mul_le_mul h1' h2' (norm_nonneg _) hA0.le
      have f3 : μ ^ 2 / 2 < |m n x| * |μ| := by
        have := mul_lt_mul_of_pos_right hma hμa
        rw [show |μ| / 2 * |μ| = μ ^ 2 / 2 by rw [← sq_abs μ]; ring] at this
        exact this
      have f4 : √(n : ℝ) * (ε / 2) * (μ ^ 2 / 2) < √(n : ℝ) * (ε / 2) * (|m n x| * |μ|) :=
        mul_lt_mul_of_pos_left f3 (by positivity)
      refine lt_of_mul_lt_mul_left ?_ hspos.le
      nlinarith
    linarith
  calc Q n {x | ε ≤ ‖D n x‖}
      ≤ Q n (({x | R₁ < √(n : ℝ) * |m n x - μ|} ∪ {x | R₂ < ‖Z n x‖}) ∪
          {x | ε * |μ| / 4 ≤ ‖Δ n x‖}) := measure_mono hsub
    _ ≤ Q n {x | R₁ < √(n : ℝ) * |m n x - μ|} + Q n {x | R₂ < ‖Z n x‖} +
          Q n {x | ε * |μ| / 4 ≤ ‖Δ n x‖} :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ η / 3 + η / 3 + η / 3 :=
        add_le_add (add_le_add (hR₁ n) (hR₂ n)) (hN₁ n (le_of_max_le_left hn))
    _ = η := ENNReal.add_thirds η

/-- A continuous linear image of a sequence tending to `0` in probability tends to `0`. -/
theorem small_in_prob_clm {B E : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (Q : ∀ n : ℕ, Measure (Fin n → ℝ))
    (Y : ∀ n : ℕ, (Fin n → ℝ) → B) (L : B →L[ℝ] E)
    (hY : ∀ ε > 0, Tendsto (fun n => Q n {x | ε ≤ ‖Y n x‖}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n => Q n {x | ε ≤ ‖L (Y n x)‖}) atTop (𝓝 0) := by
  intro ε hε
  have hc : 0 < ‖L‖ + 1 := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hY _ (div_pos hε hc))
    (fun _ => bot_le) fun n => measure_mono fun x hx => ?_
  simp only [mem_ofPred_eq] at hx ⊢
  rw [div_le_iff₀ hc]
  have := L.le_opNorm (Y n x)
  nlinarith [norm_nonneg (Y n x)]

/-- A continuous linear image of a sequence bounded in probability is bounded in probability. -/
theorem bounded_in_prob_clm {B E : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (Q : ∀ n : ℕ, Measure (Fin n → ℝ))
    (Y : ∀ n : ℕ, (Fin n → ℝ) → B) (L : B →L[ℝ] E)
    (hY : ∀ η : ℝ≥0∞, η ≠ 0 → ∃ R : ℝ, ∀ n, Q n {x | R < ‖Y n x‖} ≤ η) :
    ∀ η : ℝ≥0∞, η ≠ 0 → ∃ R : ℝ, ∀ n, Q n {x | R < ‖L (Y n x)‖} ≤ η := by
  intro η hη
  obtain ⟨R, hR⟩ := hY η hη
  refine ⟨‖L‖ * max R 0, fun n => (measure_mono fun x hx => ?_).trans (hR n)⟩
  simp only [mem_ofPred_eq] at hx ⊢
  by_contra hc
  push Not at hc
  have := (L.le_opNorm (Y n x)).trans
    (mul_le_mul_of_nonneg_left (hc.trans (le_max_left R 0)) (norm_nonneg L))
  linarith

/-- Convergence in distribution in the sample model gives boundedness in probability. -/
theorem bounded_in_prob_of_tendstoInDistribution {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure ℝ) [IsProbabilityMeasure P]
    (Φ : ∀ n, (Fin n → ℝ) → E) (hΦ : ∀ n, Measurable (Φ n)) (ν : Measure E)
    [IsProbabilityMeasure ν]
    (h : TendstoInDistribution Φ atTop id (fun n => sampleLaw P n) ν) :
    ∀ η : ℝ≥0∞, η ≠ 0 → ∃ R : ℝ, ∀ n, sampleLaw P n {x | R < ‖Φ n x‖} ≤ η := by
  intro η hη
  rcases eq_or_ne η ⊤ with rfl | hηt
  · exact ⟨0, fun n => le_top⟩
  have hm : ∀ n, Measurable fun ω : ℕ → ℝ => Φ n (restrictN n ω) := fun n =>
    (hΦ n).comp (measurable_restrictN n)
  have hc := (tendstoInDistribution_canon_iff P Φ hΦ ν).mpr h
  have ht := isTightMeasureSet_range_map_of_tendstoInDistribution hm hc
  obtain ⟨R, hR⟩ := exists_norm_le_of_isTightMeasureSet hm ht (ENNReal.toReal_pos hη hηt)
  refine ⟨R, fun n => ?_⟩
  have hS : MeasurableSet {x : Fin n → ℝ | R < ‖Φ n x‖} :=
    measurableSet_lt measurable_const (hΦ n).norm
  rw [← measure_restrictN_preimage P n hS]
  calc canonP P (restrictN n ⁻¹' {x | R < ‖Φ n x‖})
      = ENNReal.ofReal ((canonP P).real {ω | R < ‖Φ n (restrictN n ω)‖}) :=
        (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal η.toReal := ENNReal.ofReal_le_ofReal (hR n)
    _ = η := ENNReal.ofReal_toReal hηt

/-- `x ↦ n^{-1/2} ∑ ψ(x_i)` is continuous on `ℝⁿ` for continuous `ψ`. -/
theorem continuous_inv_sqrt_smul_sum {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {ψ : ℝ → B} (hψ : Continuous ψ) (n : ℕ) :
    Continuous fun x : Fin n → ℝ => (√(n : ℝ))⁻¹ • ∑ i, ψ (x i) :=
  (continuous_finsetSum _ fun i _ => hψ.comp (continuous_apply i)).const_smul _

/-- The central limit theorem for a continuous function, from the canonical sequence to the
samples. -/
theorem tendstoInDistribution_scaledSum_of_canon {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B] (P : Measure ℝ) [IsProbabilityMeasure P]
    {ψ : ℝ → B} (hψ : Continuous ψ) (ν : Measure B) [IsProbabilityMeasure ν]
    (h : TendstoInDistribution (fun (n : ℕ) (ω : ℕ → ℝ) =>
      (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, ψ (ω i)) atTop id (fun _ => canonP P) ν) :
    TendstoInDistribution (fun (n : ℕ) (x : Fin n → ℝ) => (√(n : ℝ))⁻¹ • ∑ i, ψ (x i))
      atTop id (fun n => sampleLaw P n) ν := by
  have hcont : ∀ n : ℕ, Continuous fun x : Fin n → ℝ => (√(n : ℝ))⁻¹ • ∑ i, ψ (x i) :=
    continuous_inv_sqrt_smul_sum hψ
  refine (tendstoInDistribution_canon_iff P _ (fun n => (hcont n).measurable) ν).mp ?_
  have he : (fun (n : ℕ) (ω : ℕ → ℝ) => (√(n : ℝ))⁻¹ • ∑ i, ψ (restrictN n ω i)) =
      fun (n : ℕ) (ω : ℕ → ℝ) => (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, ψ (ω i) := by
    funext n ω
    rw [Finset.sum_range]
    rfl
  rw [he]
  exact h

/-- Convergence in distribution to a random element `Z` is convergence to `id` under its law,
for a family of measures. -/
theorem tendstoInDistribution_map_id_family {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω' : Type*}
    [MeasurableSpace Ω'] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y : ∀ n, Ω n → E} {Z : Ω' → E}
    (h : TendstoInDistribution Y atTop Z P P') :
    TendstoInDistribution Y atTop id P (P'.map Z) where
  forall_aemeasurable := h.forall_aemeasurable
  aemeasurable_limit := measurable_id.aemeasurable
  tendsto := by
    have e : (⟨(P'.map Z).map id, inferInstance⟩ : ProbabilityMeasure E) =
        ⟨P'.map Z, inferInstance⟩ := Subtype.ext (Measure.map_id)
    rw [e]
    exact h.tendsto

/-- `√n (X̄_n - μ)` is bounded in probability under `E X² < ∞`. -/
theorem bounded_in_prob_sqrt_mean (P : Measure ℝ) [IsProbabilityMeasure P] (hP2 : MemLp id 2 P) :
    ∀ η : ℝ≥0∞, η ≠ 0 → ∃ R : ℝ, ∀ n, sampleLaw P n
      {x | R < √(n : ℝ) * |(n : ℝ)⁻¹ * ∑ i, x i - ∫ y, y ∂P|} ≤ η := by
  intro η hη
  rcases eq_or_ne η ⊤ with rfl | hηt
  · exact ⟨0, fun n => le_top⟩
  have hP1 : Integrable (fun x : ℝ => x) P := hP2.integrable one_le_two
  have hg2 : MemLp (fun x : ℝ => x - ∫ y, y ∂P) 2 P := hP2.sub (memLp_const _)
  have hg0 : ∫ x, (x - ∫ y, y ∂P) ∂P = 0 := by
    rw [integral_sub hP1 (integrable_const _)]
    simp
  obtain ⟨M, -, hM⟩ := gini_tight hg2 hg0 (ENNReal.toReal_pos hη hηt)
  refine ⟨M, fun n => (measure_mono fun x hx => ?_).trans
    ((hM n).trans_eq (ENNReal.ofReal_toReal hηt))⟩
  simp only [mem_ofPred_eq] at hx ⊢
  have e : √(n : ℝ) * |(n : ℝ)⁻¹ * ∑ i, x i - ∫ y, y ∂P| =
      |(√(n : ℝ))⁻¹ * ∑ i, (x i - ∫ y, y ∂P)| := by
    rw [← esUpper_sqrt_mean_sub x (∫ y, y ∂P), abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [e] at hx
  exact hx.le

/-- Regularity is preserved by a continuous affine map of the estimator and the parameter. -/
theorem isRegular_affine_map {B E : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [MeasurableSpace B] [BorelSpace B] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {P : Measure ℝ} [IsProbabilityMeasure P] {θ : Measure ℝ → B} {θ' : Measure ℝ → E}
    {T : ∀ n, (Fin n → ℝ) → B} {L : Measure B} [IsProbabilityMeasure L]
    (Φ : B →L[ℝ] E) (c : E)
    (hθ : ∀ h, BddScore P h → ∀ n, θ' (pathLaw P h n) = c + Φ (θ (pathLaw P h n)))
    (hreg : IsRegular P θ T L) :
    ∃ L' : Measure E, ∃ _ : IsProbabilityMeasure L',
      IsRegular P θ' (fun n x => c + Φ (T n x)) L' := by
  have : IsProbabilityMeasure (L.map Φ) :=
    (Measure.isProbabilityMeasure_map_iff Φ.continuous.measurable.aemeasurable).mpr inferInstance
  refine ⟨L.map Φ, inferInstance,
    fun n => (continuous_const.add Φ.continuous).measurable.comp (hreg.1 n), fun h hh => ?_⟩
  have h1 := (hreg.2 h hh).continuous_comp Φ.continuous
  have he : (fun (n : ℕ) => ⇑Φ ∘ fun x : Fin n → ℝ => √(n : ℝ) • (T n x - θ (pathLaw P h n))) =
      fun (n : ℕ) (x : Fin n → ℝ) => √(n : ℝ) • (c + Φ (T n x) - θ' (pathLaw P h n)) := by
    funext n x
    simp only [Function.comp_apply, hθ h hh n, map_smul, map_sub]
    congr 1
    abel
  rw [he] at h1
  exact
    { forall_aemeasurable := h1.forall_aemeasurable
      aemeasurable_limit := measurable_id.aemeasurable
      tendsto := by
        have e : (⟨(L.map Φ).map id, inferInstance⟩ : ProbabilityMeasure E) =
            ⟨L.map (⇑Φ ∘ id), inferInstance⟩ := Subtype.ext Measure.map_id
        rw [e]
        exact h1.tendsto }

/-- An algebraic identity for the quotient. -/
theorem quotient_alg_identity {B : Type*} [AddCommGroup B] [Module ℝ B] {s m μ V : ℝ}
    (G g S : B) (hm : m ≠ 0) (hμ : μ ≠ 0) (hV : V = s * (m - μ)) :
    s • (m⁻¹ • G - μ⁻¹ • g) - μ⁻¹ • (S - (V * μ⁻¹) • g) =
      m⁻¹ • (s • (G - g) - S) + (m⁻¹ - μ⁻¹) • (μ • (μ⁻¹ • (S - (V * μ⁻¹) • g))) := by
  rw [smul_smul μ μ⁻¹, mul_inv_cancel₀ hμ, one_smul]
  have key : s * (m⁻¹ - μ⁻¹) = -(V * m⁻¹ * μ⁻¹) := by
    rw [hV, inv_sub_inv hm hμ, div_eq_mul_inv, mul_inv]
    ring
  linear_combination (norm := module) key • g

/-! ### `L¹(0, 1)` -/

section L1

variable (P : Measure ℝ) [IsProbabilityMeasure P]

/-- The three ingredients of `asympLin_regular_efficient` for `L̂_n` in `L¹(0, 1)`: asymptotic
linearity with influence function `ℓ`, the central limit theorem for `ℓ`, and the derivative
`P[hℓ]` along bounded tilts. -/
theorem lorenz_l1_efficiency_data (hP2 : MemLp id 2 P) (hμ : 0 < ∫ x, x ∂P) :
    (∀ ε > 0, Tendsto (fun n : ℕ => sampleLaw P n {x | ε ≤
      ‖√(n : ℝ) • (empLorenzL1 (finSeq x) n - lorenzL1 P) -
        (√(n : ℝ))⁻¹ • ∑ i, ellL1 P (x i)‖}) atTop (𝓝 0)) ∧
    (∃ ν : Measure (Lp ℝ 1 unifP), ∃ _ : IsGaussian ν,
      TendstoInDistribution (fun (n : ℕ) (x : Fin n → ℝ) =>
        (√(n : ℝ))⁻¹ • ∑ i, ellL1 P (x i)) atTop id (fun n => sampleLaw P n) ν) ∧
    ∀ h, BddScore P h → Tendsto (fun t : ℝ => t⁻¹ •
      (lorenzL1 (tilt P h t) - lorenzL1 P)) (𝓝[≠] 0) (𝓝 (∫ x, h x • ellL1 P x ∂P)) := by
  have hP1 : Integrable id P := hP2.integrable one_le_two
  set μ := ∫ x, x ∂P with hμdef
  have hμ0 : μ ≠ 0 := hμ.ne'
  have hW : CondW P := condW_of_integrable hP1
  set g := genLorenzL1 (cdf P) with hg
  have hLg : lorenzL1 P = μ⁻¹ • g := lorenzL1_eq_smul_genLorenzL1 hP1
  have hell : ∀ x, ellL1 P x = μ⁻¹ • (psiL1 P x - (x - μ) • (μ⁻¹ • g)) := fun x => by
    rw [ellL1, hLg]
  have hψc := continuous_ellL1 hP1
  -- the central limit theorem
  obtain ⟨ν, hG, -, hS, -⟩ := lorenz_l1_clt (iidSample_canonP P) hμ0 hP2
  have hSs := tendstoInDistribution_scaledSum_of_canon P hψc ν hS
  refine ⟨?_, ⟨ν, hG, hSs⟩, ?_⟩
  · -- asymptotic linearity
    have hL : LeftSecondMoment P :=
      hP2.of_le (continuous_neg.max continuous_const).measurable.aestronglyMeasurable
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
          exact max_le (neg_le_abs x) (abs_nonneg x))
    obtain ⟨-, -, hi⟩ := efficiency_integral_reg P hP1 hL
    have hSm : ∀ n : ℕ, Measurable fun x : Fin n → ℝ =>
        (√(n : ℝ))⁻¹ • ∑ i, ellL1 P (x i) := fun n =>
      (continuous_inv_sqrt_smul_sum hψc n).measurable
    have hT := bounded_in_prob_of_tendstoInDistribution P _ hSm ν hSs
    have hZ := bounded_in_prob_clm (fun n => sampleLaw P n) _
      (μ • ContinuousLinearMap.id ℝ (Lp ℝ 1 unifP)) hT
    have hsum : ∀ (n : ℕ) (x : Fin n → ℝ),
        (√(n : ℝ))⁻¹ • ∑ i, ellL1 P (x i) =
          μ⁻¹ • ((√(n : ℝ))⁻¹ • ∑ i, psiL1 P (x i) -
            (((√(n : ℝ))⁻¹ * ∑ i, (x i - μ)) * μ⁻¹) • g) := by
      intro n x
      simp only [hell, ← Finset.smul_sum, Finset.sum_sub_distrib, ← Finset.sum_smul]
      module
    refine quotient_remainder_small (fun n => sampleLaw P n) hμ0
      (fun n x => (n : ℝ)⁻¹ * ∑ i, x i)
      (fun n x => √(n : ℝ) • (genLorenzL1 (empCdf (finSeq x) n) - g) -
        (√(n : ℝ))⁻¹ • ∑ i, psiL1 P (x i))
      (fun n x => (μ • ContinuousLinearMap.id ℝ (Lp ℝ 1 unifP))
        ((√(n : ℝ))⁻¹ • ∑ i, ellL1 P (x i)))
      _ (bounded_in_prob_sqrt_mean P hP2) hZ hi ?_
    intro n x hm
    have hsm : sampleMean (finSeq x) n = (n : ℝ)⁻¹ * ∑ i, x i := sampleMean_finSeq x
    have hm' : sampleMean (finSeq x) n ≠ 0 := by rw [hsm]; exact hm
    rw [empLorenzL1_of_ne hm', hsm, hLg, hsum n x, smul_apply,
      ContinuousLinearMap.id_apply]
    exact quotient_alg_identity _ _ _ hm hμ0 (esUpper_sqrt_mean_sub x μ).symm
  · -- the derivative
    intro h hh
    obtain ⟨C, hC⟩ := hh.2.1
    have hψi := (effInt_integral_smul_psiL1_ae_eq hW hh.1 hC).1
    have hhx : Integrable (fun x => h x * x) P :=
      hP1.bdd_mul hh.1.aestronglyMeasurable
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact abs_le_supNorm hh x)
    have hh1 : Integrable h P := integrable_score hh
    have hsplit : (fun x => h x * (x - μ)) = fun x => h x * x - h x * μ := by
      funext x
      ring
    have hhxμ : Integrable (fun x => h x * (x - μ)) P := by
      rw [hsplit]
      exact hhx.sub (hh1.mul_const μ)
    have hq := tendsto_inv_smul_quotient hμ0 (tendsto_mean_tilt hP1 hh)
      (wIntegral_tendsto_genLorenzL1_tilt hW hh)
    have e1 : (fun x => h x • ellL1 P x) = fun x =>
        μ⁻¹ • (h x • psiL1 P x - (h x * (x - μ)) • (μ⁻¹ • g)) := by
      funext x
      rw [hell]
      module
    have e2 : ∫ x, h x * (x - μ) ∂P = ∫ x, h x * x ∂P := by
      rw [hsplit, integral_sub hhx (hh1.mul_const μ), integral_mul_const, hh.2.2, zero_mul,
        sub_zero]
    have e3 : ∫ x, h x • ellL1 P x ∂P =
        μ⁻¹ • ((∫ x, h x • psiL1 P x ∂P) - ((∫ x, h x * x ∂P) * μ⁻¹) • g) := by
      rw [e1, integral_smul, integral_sub hψi (hhxμ.smul_const _), integral_smul_const, e2,
        smul_smul]
    rw [e3]
    refine hq.congr' ?_
    filter_upwards [eventually_tilt_ne hh] with t ⟨_, ht⟩
    have := isProbabilityMeasure_tilt hh ht
    rw [lorenzL1_eq_smul_genLorenzL1 (Core.integrable_tilt hh ht hP1), hLg]

/-- **Efficiency of the empirical Lorenz curve in `L¹(0, 1)`.** If `E X² < ∞` and
`0 < μ = E X`, the empirical Lorenz curve `L̂_n` is regular and efficient for the Lorenz curve
`L` in `L¹(0, 1)`, with the centered Gaussian limit `ν` of `n^{-1/2} ∑ ℓ_{X_i}`, and
asymptotically linear with the influence function `ℓ_x = (ψ_x - (x - μ) L)/μ` (`ellL1`).
Nonnegativity is not used. -/
theorem lorenz_efficient_l1 (hP2 : MemLp id 2 P) (hμ : 0 < ∫ x, x ∂P) :
    ∃ ν : Measure (Lp ℝ 1 unifP), ∃ _ : IsGaussian ν,
      IsRegular P lorenzL1 (fun n x => empLorenzL1 (finSeq x) n) ν ∧
      IsEfficient P lorenzL1 (fun n x => empLorenzL1 (finSeq x) n) ∧
      (∀ b : StrongDual ℝ (Lp ℝ 1 unifP),
        ν.map b = gaussianReal 0 (∫ x, b (ellL1 P x) ^ 2 ∂P).toNNReal) ∧
      ∀ ε > 0, Tendsto (fun n : ℕ => sampleLaw P n {x | ε ≤
        ‖√(n : ℝ) • (empLorenzL1 (finSeq x) n - lorenzL1 P) - (√(n : ℝ))⁻¹ •
          ∑ i, ellL1 P (x i)‖}) atTop (𝓝 0) := by
  have hP1 : Integrable id P := hP2.integrable one_le_two
  obtain ⟨hi, ⟨ν, hG, hS⟩, hiii⟩ := lorenz_l1_efficiency_data P hP2 hμ
  have hA := asympLin_regular_efficient P lorenzL1 (ellL1 P) (continuous_ellL1 hP1).measurable
    (memLp_two_ellL1 hP1 hP2) (integrable_ellL1_and_integral_eq_zero hP1).2
    (fun n x => empLorenzL1 (finSeq x) n) measurable_empLorenzL1_finSeq hi ν hS hiii
  exact ⟨ν, hG, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.1, hi⟩

/-- **Efficiency of the empirical Lorenz curve in `A(0, 1)`.** Under the hypotheses of
`lorenz_efficient_l1`, `L̂_n` is regular and efficient for `L` in `A(0, 1)` (primitives in
`C([0, 1])`, through `primL1`), with the centered Gaussian limit `ν.map primL1`. -/
theorem lorenz_efficient_alex (hP2 : MemLp id 2 P) (hμ : 0 < ∫ x, x ∂P) :
    ∃ ν : Measure C(unitInterval, ℝ), ∃ _ : IsGaussian ν,
      IsRegular P (fun R => primL1 (lorenzL1 R)) (fun n x => primL1 (empLorenzL1 (finSeq x) n))
        ν ∧
      IsEfficient P (fun R => primL1 (lorenzL1 R))
        (fun n x => primL1 (empLorenzL1 (finSeq x) n)) ∧
      ∀ b : StrongDual ℝ C(unitInterval, ℝ),
        ν.map b = gaussianReal 0 (∫ x, b (primL1 (ellL1 P x)) ^ 2 ∂P).toNNReal := by
  have hP1 : Integrable id P := hP2.integrable one_le_two
  obtain ⟨hi, ⟨ν, hG, hS⟩, hiii⟩ := lorenz_l1_efficiency_data P hP2 hμ
  have hψc : Continuous (ellL1 P) := continuous_ellL1 hP1
  have hψ2 : MemLp (ellL1 P) 2 P := memLp_two_ellL1 hP1 hP2
  have hψ0 : ∫ x, ellL1 P x ∂P = 0 := (integrable_ellL1_and_integral_eq_zero hP1).2
  have hψ0' : ∫ x, primL1 (ellL1 P x) ∂P = 0 := by
    rw [primL1.integral_comp_comm (hψ2.integrable one_le_two), hψ0, map_zero]
  have hi' : ∀ ε > 0, Tendsto (fun n : ℕ => sampleLaw P n {x | ε ≤
      ‖√(n : ℝ) • (primL1 (empLorenzL1 (finSeq x) n) - primL1 (lorenzL1 P)) -
        (√(n : ℝ))⁻¹ • ∑ i, primL1 (ellL1 P (x i))‖}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hi ε hε)
      (fun _ => bot_le) fun n => measure_mono fun x hx => ?_
    simp only [mem_ofPred_eq] at hx ⊢
    have he : √(n : ℝ) • (primL1 (empLorenzL1 (finSeq x) n) - primL1 (lorenzL1 P)) -
        (√(n : ℝ))⁻¹ • ∑ i, primL1 (ellL1 P (x i)) =
        primL1 (√(n : ℝ) • (empLorenzL1 (finSeq x) n - lorenzL1 P) -
          (√(n : ℝ))⁻¹ • ∑ i, ellL1 P (x i)) := by
      simp only [map_sub, map_smul, map_sum]
    rw [he] at hx
    exact hx.trans (norm_primL1_apply_le _)
  have hSA : TendstoInDistribution (fun (n : ℕ) (x : Fin n → ℝ) =>
      (√(n : ℝ))⁻¹ • ∑ i, primL1 (ellL1 P (x i))) atTop id (fun n => sampleLaw P n)
      (ν.map primL1) := by
    have h' := tendstoInDistribution_map_id_family (hS.continuous_comp primL1.continuous)
    have he : (fun (n : ℕ) => ⇑primL1 ∘ fun x : Fin n → ℝ =>
        (√(n : ℝ))⁻¹ • ∑ i, ellL1 P (x i)) =
        fun (n : ℕ) (x : Fin n → ℝ) => (√(n : ℝ))⁻¹ • ∑ i, primL1 (ellL1 P (x i)) := by
      funext n x
      simp only [Function.comp_apply, map_smul, map_sum]
    rw [he, Function.comp_id] at h'
    exact h'
  have hiii' : ∀ h, BddScore P h →
      Tendsto (fun t : ℝ => t⁻¹ • (primL1 (lorenzL1 (tilt P h t)) -
        primL1 (lorenzL1 P))) (𝓝[≠] 0) (𝓝 (∫ x, h x • primL1 (ellL1 P x) ∂P)) := by
    intro h hh
    have he : ∫ x, h x • primL1 (ellL1 P x) ∂P = primL1 (∫ x, h x • ellL1 P x ∂P) := by
      rw [← primL1.integral_comp_comm (asympLin_integrable_smul hψ2 hh)]
      simp only [map_smul]
    rw [he]
    refine ((primL1.continuous.tendsto _).comp (hiii h hh)).congr fun t => ?_
    simp only [Function.comp_apply, map_smul, map_sub]
  have hA := asympLin_regular_efficient P (fun R => primL1 (lorenzL1 R)) (fun x => primL1 (ellL1 P x))
    (primL1.continuous.comp hψc).measurable (primL1.comp_memLp' hψ2) hψ0'
    (fun n x => primL1 (empLorenzL1 (finSeq x) n))
    (fun n => primL1.continuous.measurable.comp (measurable_empLorenzL1_finSeq n)) hi'
    (ν.map primL1) hSA hiii'
  exact ⟨ν.map primL1, inferInstance, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.1⟩

end L1

/-! ### `C([0, 1])` -/

/-- The continuous influence function `φ_x = φ'(-(h_x - E h_X))` of `GL_n` in `C([0, 1])`
(`efficiency_uniform_psi`) at the endpoints: `φ_x(0) = 0`, and `φ_x(1) = x - μ` for `x` in the
support (when `Q` is continuous on `(0, 1)`). -/
theorem uniform_psi_endpoints {P : Measure ℝ} [IsProbabilityMeasure P] (hP1 : Integrable id P)
    (hQ : ContinuousOn (quantileFn (cdf P)) (Ioo 0 1)) (x : ℝ) :
    invDeriv (cdf P) (-(hC x - meanC P)) 0 = 0 ∧
      (InSupport (cdf P) x → invDeriv (cdf P) (-(hC x - meanC P)) 1 = x - ∫ y, y ∂P) := by
  refine ⟨invDeriv_apply_zero _ _, fun hx => ?_⟩
  rw [invDeriv_apply (isCDF_cdf P) hQ]
  simp only [invDerivFun, ContinuousMap.neg_apply, ContinuousMap.sub_apply, hC_apply,
    meanC_apply hP1, Set.Icc.coe_one, extQuantile_one]
  rw [← hIdx_lowerEnd_eq hP1 hx]
  have h := hIdx_upperEnd_sub_integral hP1 hx
  linarith

/-- **Efficiency of the empirical Lorenz curve in `C([0, 1])`.** If `E X² < ∞`, `0 < μ = E X`
and `Q` is continuous on `(0, 1)`, the empirical Lorenz curve `L̂_n` is regular and efficient for
`L` in `C([0, 1])`. The influence function is `ψ_x = (φ_x - φ_x(1) L)/μ`, with `φ_x` the
continuous influence function of `GL_n` (`efficiency_uniform_reg`:
`φ_x(u) = min(x, Q(u)) - E min(X, Q(u))` for `x` in the support and `u ∈ (0, 1)`, `φ_x(0) = 0`,
and `φ_x(1) = x - μ` for `x` in the support; so `ψ_x` is the influence function `ℓ_x`,
`lorenz_efficient_unif_ell`). -/
theorem lorenz_efficient_unif
    (P : Measure ℝ) [IsProbabilityMeasure P] (hP2 : MemLp id 2 P) (hμ : 0 < ∫ x, x ∂P)
    (hQ : ContinuousOn (quantileFn (cdf P)) (Ioo 0 1)) :
    IsEfficient P lorenzC (fun n x => empLorenzC (finSeq x) n) ∧
    ∃ φ ψ : ℝ → C(unitInterval, ℝ), Measurable ψ ∧ MemLp ψ 2 P ∧ ∫ x, ψ x ∂P = 0 ∧
      (∀ x (u : unitInterval), InSupport (cdf P) x → (u : ℝ) ∈ Ioo 0 1 →
        φ x u = min x (quantileFn (cdf P) u) - ∫ y, min y (quantileFn (cdf P) u) ∂P) ∧
      (∀ x, φ x 0 = 0) ∧ (∀ x, InSupport (cdf P) x → φ x 1 = x - ∫ y, y ∂P) ∧
      (∀ x (u : unitInterval),
        ψ x u = (∫ y, y ∂P)⁻¹ * (φ x u - φ x 1 * lorenz P u)) ∧
      (∃ V : Measure C(unitInterval, ℝ), ∃ _ : IsProbabilityMeasure V,
        IsRegular P lorenzC (fun n x => empLorenzC (finSeq x) n) V ∧
        ∀ b : StrongDual ℝ C(unitInterval, ℝ),
          V.map b = gaussianReal 0 (∫ x, b (ψ x) ^ 2 ∂P).toNNReal) ∧
      ∀ ε > 0, Tendsto (fun n : ℕ => sampleLaw P n {x | ε ≤
        ‖√(n : ℝ) • (empLorenzC (finSeq x) n - lorenzC P) - (√(n : ℝ))⁻¹ • ∑ i, ψ (x i)‖})
        atTop (𝓝 0) := by
  have hP1 : Integrable id P := hP2.integrable one_le_two
  have hF : IsIntegrableCDF (cdf P) := isIntegrableCDF_cdf hP1
  obtain ⟨hψc, hψ2, hψ0, hψform, hψtilt⟩ := efficiency_uniform_psi hP1 hP2 hF hQ
  set ψ : ℝ → C(unitInterval, ℝ) := fun y => invDeriv (cdf P) (-(hC y - meanC P)) with hψdef
  obtain ⟨hX₀, hX2, hm⟩ := canon_moments hP2
  obtain ⟨hi, V, hV, hii⟩ := linear_repr (iidSample_canonP P) hX₀ hX2 hQ (meanC P)
    fun x => (meanC_apply hP1 x).trans (hm x)
  have hi' : ∀ ε > 0, Tendsto (fun n : ℕ => sampleLaw P n {x | ε ≤
      ‖√(n : ℝ) • (empIntQuantileC (finSeq x) n - genLorenzC P) - (√(n : ℝ))⁻¹ • ∑ i, ψ (x i)‖})
      atTop (𝓝 0) := fun ε hε => by
    rw [genLorenzC_eq hF]
    exact (hi ε hε).congr fun n => (sampleLaw_remainder_eq hψc _ ε n).symm
  have hiii : ∀ h, BddScore P h → Tendsto (fun t : ℝ => t⁻¹ •
      (genLorenzC (tilt P h t) - genLorenzC P)) (𝓝[≠] 0) (𝓝 (∫ x, h x • ψ x ∂P)) :=
    fun h hh => by
      rw [← hψtilt h hh]
      exact tendsto_genLorenzC_tilt hP1 hF hQ hh
  -- the Lorenz map
  set μ := ∫ x, x ∂P with hμdef
  have hμ0 : μ ≠ 0 := hμ.ne'
  set g := genLorenzC P with hg
  have hg1 : g 1 = μ := genLorenzC_one hP1
  have hLC : lorenzC P = μ⁻¹ • g := lorenzC_eq_smul_genLorenzC hP1
  set M := lorenzMapC (cdf P) with hMdef
  have hMw : ∀ w, M w = μ⁻¹ • (w - (w 1 * μ⁻¹) • g) := fun w => by
    rw [hMdef, lorenzMapC_cdf_apply hP1, hLC, smul_smul]
  set ψC : ℝ → C(unitInterval, ℝ) := fun x => M (ψ x) with hψCdef
  have hψCc : Continuous ψC := M.continuous.comp hψc
  have hψC2 : MemLp ψC 2 P := M.comp_memLp' hψ2
  have hψC0 : ∫ x, ψC x ∂P = 0 := by
    show ∫ x, M (ψ x) ∂P = 0
    rw [M.integral_comp_comm (hψ2.integrable one_le_two), hψ0, map_zero]
  -- the central limit theorems
  have hii' : TendstoInDistribution (fun (n : ℕ) (ω : ℕ → ℝ) =>
      (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, ψ (ω i)) atTop id (fun _ => canonP P) V := hii
  have hSψ := tendstoInDistribution_scaledSum_of_canon P hψc V hii'
  have hiiM : TendstoInDistribution (fun (n : ℕ) (ω : ℕ → ℝ) =>
      (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, ψC (ω i)) atTop id (fun _ => canonP P)
      (V.map M) := by
    have h' := Core.tendstoInDistribution_map_id (hii'.continuous_comp M.continuous)
    have he : (fun (n : ℕ) => ⇑M ∘ fun ω : ℕ → ℝ =>
        (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, ψ (ω i)) =
        fun (n : ℕ) (ω : ℕ → ℝ) => (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, ψC (ω i) := by
      funext n ω
      simp only [Function.comp_apply, map_smul, map_sum, hψCdef]
    rw [he, Function.comp_id] at h'
    exact h'
  have hSC := tendstoInDistribution_scaledSum_of_canon P hψCc (V.map M) hiiM
  -- asymptotic linearity
  have hSm : ∀ n : ℕ, Measurable fun x : Fin n → ℝ => (√(n : ℝ))⁻¹ • ∑ i, ψ (x i) := fun n =>
    (continuous_inv_sqrt_smul_sum hψc n).measurable
  have hT := bounded_in_prob_of_tendstoInDistribution P _ hSm V hSψ
  have hZ := bounded_in_prob_clm (fun n => sampleLaw P n) _ (μ • M) hT
  have hΔ := small_in_prob_clm (fun n => sampleLaw P n) _ (μ • M) hi'
  have hAL : ∀ ε > 0, Tendsto (fun n : ℕ => sampleLaw P n {x | ε ≤
      ‖√(n : ℝ) • (empLorenzC (finSeq x) n - lorenzC P) - (√(n : ℝ))⁻¹ • ∑ i, ψC (x i)‖})
      atTop (𝓝 0) := by
    refine quotient_remainder_small (fun n => sampleLaw P n) hμ0
      (fun n x => (n : ℝ)⁻¹ * ∑ i, x i) _ _ _ (bounded_in_prob_sqrt_mean P hP2) hZ hΔ ?_
    intro n x hm
    have hsm : sampleMean (finSeq x) n = (n : ℝ)⁻¹ * ∑ i, x i := sampleMean_finSeq x
    have hm' : sampleMean (finSeq x) n ≠ 0 := by rw [hsm]; exact hm
    have hn : 0 < n := pos_of_sampleMean_ne_zero hm'
    have hG1 : empIntQuantileC (finSeq x) n 1 = (n : ℝ)⁻¹ * ∑ i, x i := by
      rw [empIntQuantileC_one hn, hsm]
    have hT : empLorenzC (finSeq x) n =
        ((n : ℝ)⁻¹ * ∑ i, x i)⁻¹ • empIntQuantileC (finSeq x) n := by
      rw [empLorenzC, hsm, ite_eq_right_of_eq_false _ _ (eq_false hm)]
    have hsum : (√(n : ℝ))⁻¹ • ∑ i, ψC (x i) = M ((√(n : ℝ))⁻¹ • ∑ i, ψ (x i)) := by
      simp only [hψCdef, map_smul, map_sum]
    have hsum0 : ∑ i, x i ≠ 0 := fun h0 => hm (by rw [h0, mul_zero])
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [smul_apply]
    rw [hT, hsum, map_sub, hLC]
    simp only [hMw]
    ext u
    simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.add_apply,
      smul_eq_mul, hG1, hg1]
    field_simp
    ring
  -- the derivative
  have hiiiC : ∀ h, BddScore P h → Tendsto (fun t : ℝ => t⁻¹ •
      (lorenzC (tilt P h t) - lorenzC P)) (𝓝[≠] 0) (𝓝 (∫ x, h x • ψC x ∂P)) := by
    intro h hh
    have hq := tendsto_inv_smul_quotient hμ0 (tendsto_mean_tilt hP1 hh) (hiii h hh)
    have hD1 : (∫ x, h x • ψ x ∂P) 1 = ∫ x, h x * x ∂P := by
      have h1 := ((continuous_eval_const (1 : unitInterval)).tendsto _).comp (hiii h hh)
      refine tendsto_nhds_unique h1 ((tendsto_mean_tilt hP1 hh).congr' ?_)
      filter_upwards [eventually_tilt_ne hh] with t ⟨_, ht⟩
      have := isProbabilityMeasure_tilt hh ht
      simp only [Function.comp_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
        smul_eq_mul, genLorenzC_one (Core.integrable_tilt hh ht hP1), hg1, ← hμdef]
    have e : ∫ x, h x • ψC x ∂P =
        μ⁻¹ • ((∫ x, h x • ψ x ∂P) - ((∫ x, h x * x ∂P) * μ⁻¹) • g) := by
      have e1 : ∫ x, h x • ψC x ∂P = M (∫ x, h x • ψ x ∂P) := by
        rw [← M.integral_comp_comm (asympLin_integrable_smul hψ2 hh)]
        simp only [hψCdef, map_smul]
      rw [e1, hMw, hD1]
    rw [e]
    refine hq.congr' ?_
    filter_upwards [eventually_tilt_ne hh] with t ⟨_, ht⟩
    have := isProbabilityMeasure_tilt hh ht
    rw [lorenzC_eq_smul_genLorenzC (Core.integrable_tilt hh ht hP1), hLC]
  have hA := asympLin_regular_efficient P lorenzC ψC hψCc.measurable hψC2 hψC0
    (fun n x => empLorenzC (finSeq x) n) measurable_empLorenzC_finSeq hAL (V.map M) hSC hiiiC
  refine ⟨hA.2.2.2.2.1, ψ, ψC, hψCc.measurable, hψC2, hψC0, hψform,
    fun x => (uniform_psi_endpoints hP1 hQ x).1,
    fun x hx => (uniform_psi_endpoints hP1 hQ x).2 hx, fun x u => ?_,
    ⟨V.map M, inferInstance, hA.2.2.2.1, hA.2.1⟩, hAL⟩
  simp only [hψCdef, hMdef, lorenzMapC_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
    smul_eq_mul, lorenzFnC_apply hF, intQuantileFn_cdf_one hP1]
  rfl

/-- **Efficiency of the empirical Lorenz curve in `C([0, 1])`, with the influence function
`ℓ_x`.** Under the hypotheses of `lorenz_efficient_unif`, `L̂_n` is regular and efficient for `L`
in `C([0, 1])`, asymptotically linear with an influence function `ψ` that, for every `x` in the
support, agrees on `[0, 1]` with `ℓ_x = (ψ_x - L (x - μ))/μ` (`ellL`, `0` at the endpoints): on
`(0, 1)` because `φ_x(1) = x - μ`, and at `0` and `1` because `φ_x(0) = 0`, `L(0) = 0` and
`L(1) = 1`. -/
theorem lorenz_efficient_unif_ell
    (P : Measure ℝ) [IsProbabilityMeasure P] (hP2 : MemLp id 2 P) (hμ : 0 < ∫ x, x ∂P)
    (hQ : ContinuousOn (quantileFn (cdf P)) (Ioo 0 1)) :
    IsEfficient P lorenzC (fun n x => empLorenzC (finSeq x) n) ∧
    ∃ ψ : ℝ → C(unitInterval, ℝ), Measurable ψ ∧ MemLp ψ 2 P ∧ ∫ x, ψ x ∂P = 0 ∧
      (∀ x (u : unitInterval), InSupport (cdf P) x → ψ x u = ellL P x u) ∧
      (∃ V : Measure C(unitInterval, ℝ), ∃ _ : IsProbabilityMeasure V,
        IsRegular P lorenzC (fun n x => empLorenzC (finSeq x) n) V ∧
        ∀ b : StrongDual ℝ C(unitInterval, ℝ),
          V.map b = gaussianReal 0 (∫ x, b (ψ x) ^ 2 ∂P).toNNReal) ∧
      ∀ ε > 0, Tendsto (fun n : ℕ => sampleLaw P n {x | ε ≤
        ‖√(n : ℝ) • (empLorenzC (finSeq x) n - lorenzC P) - (√(n : ℝ))⁻¹ • ∑ i, ψ (x i)‖})
        atTop (𝓝 0) := by
  obtain ⟨hE, φ, ψ, hψm, hψ2, hψ0, hφ, hφ0, hφ1, hψ, hV, hAL⟩ :=
    lorenz_efficient_unif P hP2 hμ hQ
  refine ⟨hE, ψ, hψm, hψ2, hψ0, fun x u hx => ?_, hV, hAL⟩
  have hP1 : Integrable id P := hP2.integrable one_le_two
  have hμF : intQuantileFn (cdf P) 1 = ∫ y, y ∂P := intQuantileFn_cdf_one hP1
  rw [hψ x u]
  rcases eq_or_lt_of_le u.2.1 with h0 | h0
  · have hu : u = 0 := Subtype.ext h0.symm
    subst hu
    simp [hφ0, ellL, psiL, lorenzK, lorenz, lorenzFn, intQuantileFn]
  rcases eq_or_lt_of_le u.2.2 with h1 | h1
  · have hu : u = 1 := Subtype.ext h1
    subst hu
    simp [ellL, psiL, lorenzK, lorenz, lorenzFn, hμF, div_self hμ.ne']
  have hu : (u : ℝ) ∈ Ioo 0 1 := ⟨h0, h1⟩
  rw [hφ x u hx hu, hφ1 x hx]
  simp only [ellL, psiL_of_mem hu, lorenzK_of_mem hu, lorenz]

/-! ### No regular estimator under an infinite variance -/

section Irregular

variable {P : Measure ℝ} [IsProbabilityMeasure P]

/-- **No regular estimator of the Lorenz curve in `L¹(0, 1)`** if `X ≥ 0` almost surely,
`0 < μ < ∞` and `E X² = ∞`. -/
theorem lorenz_not_regular_l1 (hpos : ∀ᵐ x ∂P, 0 ≤ x) (hP1 : Integrable id P)
    (hμ : 0 < ∫ x, x ∂P) (hP2 : ¬ MemLp id 2 P) (T : ∀ n, (Fin n → ℝ) → Lp ℝ 1 unifP)
    (L : Measure (Lp ℝ 1 unifP)) [IsProbabilityMeasure L] :
    ¬ IsRegular P lorenzL1 T L := by
  intro hreg
  obtain ⟨L', hL', hreg'⟩ := isRegular_affine_map (θ' := giniCoef) giniFunctional 1
    (fun h hh n => giniCoef_eq_one_add_giniFunctional (integrable_id_pathLaw hP1 hh n)) hreg
  exact gini_not_regular hpos hP1 hμ hP2 _ L' hreg'

/-- **No regular estimator of the Lorenz curve in `A(0, 1)`** under the hypotheses of
`lorenz_not_regular_l1`. -/
theorem lorenz_not_regular_alex (hpos : ∀ᵐ x ∂P, 0 ≤ x) (hP1 : Integrable id P)
    (hμ : 0 < ∫ x, x ∂P) (hP2 : ¬ MemLp id 2 P) (T : ∀ n, (Fin n → ℝ) → C(unitInterval, ℝ))
    (L : Measure C(unitInterval, ℝ)) [IsProbabilityMeasure L] :
    ¬ IsRegular P (fun R => primL1 (lorenzL1 R)) T L := by
  intro hreg
  obtain ⟨L', hL', hreg'⟩ := isRegular_affine_map (θ' := giniCoef)
    ((-2 : ℝ) • ContinuousMap.evalCLM ℝ (1 : unitInterval)) 1
    (fun h hh n => by
      rw [giniCoef_eq_one_add_giniFunctional (integrable_id_pathLaw hP1 hh n),
        giniFunctional_apply]
      rfl) hreg
  exact gini_not_regular hpos hP1 hμ hP2 _ L' hreg'

/-- **No regular estimator of the Lorenz curve in `C([0, 1])`** under the hypotheses of
`lorenz_not_regular_l1`. -/
theorem lorenz_not_regular_unif (hpos : ∀ᵐ x ∂P, 0 ≤ x) (hP1 : Integrable id P)
    (hμ : 0 < ∫ x, x ∂P) (hP2 : ¬ MemLp id 2 P) (T : ∀ n, (Fin n → ℝ) → C(unitInterval, ℝ))
    (L : Measure C(unitInterval, ℝ)) [IsProbabilityMeasure L] :
    ¬ IsRegular P lorenzC T L := by
  intro hreg
  obtain ⟨L', hL', hreg'⟩ := isRegular_affine_map (θ' := giniCoef)
    (giniFunctional.comp contToL1) 1 (fun h hh n => by
      rw [giniCoef_eq_one_add_giniFunctional (integrable_id_pathLaw hP1 hh n),
        ContinuousLinearMap.comp_apply, contToL1_lorenzC (integrable_id_pathLaw hP1 hh n)])
    hreg
  exact gini_not_regular hpos hP1 hμ hP2 _ L' hreg'

/-- **No regular estimator of the Lorenz curve under an infinite variance**: if `X ≥ 0` almost
surely, `0 < μ < ∞` and `E X² = ∞`, no estimator sequence of the Lorenz curve is regular in
`L¹(0, 1)`, in `A(0, 1)`, or in `C([0, 1])`. -/
theorem lorenz_no_regular_of_not_memLp (hpos : ∀ᵐ x ∂P, 0 ≤ x) (hP1 : Integrable id P)
    (hμ : 0 < ∫ x, x ∂P) (hP2 : ¬ MemLp id 2 P) :
    (∀ (T : ∀ n, (Fin n → ℝ) → Lp ℝ 1 unifP) (L : Measure (Lp ℝ 1 unifP))
      [IsProbabilityMeasure L], ¬ IsRegular P lorenzL1 T L) ∧
    (∀ (T : ∀ n, (Fin n → ℝ) → C(unitInterval, ℝ)) (L : Measure C(unitInterval, ℝ))
      [IsProbabilityMeasure L], ¬ IsRegular P (fun R => primL1 (lorenzL1 R)) T L) ∧
    (∀ (T : ∀ n, (Fin n → ℝ) → C(unitInterval, ℝ)) (L : Measure C(unitInterval, ℝ))
      [IsProbabilityMeasure L], ¬ IsRegular P lorenzC T L) :=
  ⟨fun T L _ => lorenz_not_regular_l1 hpos hP1 hμ hP2 T L,
    fun T L _ => lorenz_not_regular_alex hpos hP1 hμ hP2 T L,
    fun T L _ => lorenz_not_regular_unif hpos hP1 hμ hP2 T L⟩

end Irregular

end QuantileProcess.IntegratedQuantile
