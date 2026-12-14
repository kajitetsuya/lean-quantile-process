/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.ParetoStableCharFun

/-!
# The stable limit for the Pareto law, and the Pareto Lorenz example

* `ParetoStableCLT α`: for an i.i.d. sample with law `μ`, `μ(x, ∞) = x^{-α}` for `x ≥ 1`, the
  normalized sums `n^{-1/α} ∑_{i<n} (X_i - E X)` converge in distribution to a law with
  characteristic function `t ↦ exp(α ∫_0^∞ (e^{itx} - 1 - itx) x^{-α-1} dx)`;
* `paretoStableCLT`: `ParetoStableCLT α` holds for `1 < α < 2` (proved here from mathlib's
  Lévy convergence theorem and Prokhorov's theorem);
* `lorenzSlow_pareto`: the Pareto example of the slower-rate Lorenz limit, with
  `r_n = n^{1 - 1/α}`;
* `lorenz_of_paretoTail`, `integral_lorenz_of_paretoTail`, `gini_of_paretoTail`: the Pareto
  Lorenz curve `L(u) = 1 - (1 - u)^{1 - 1/α}`, `∫_0^1 L = (α - 1)/(2α - 1)` and the Gini
  coefficient `g = 1/(2α - 1)`.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

/-- **The stable limit for Pareto tails.** For every i.i.d. sample `X` with law `μ` such that
`μ(x, ∞) = x^{-α}` for `x ≥ 1`, there is a probability law `ν` on `ℝ` with characteristic
function `t ↦ exp(α ∫_0^∞ (e^{itx} - 1 - itx) x^{-α-1} dx)` such that
`n^{-1/α} ∑_{i<n} (X_i - E X) ⇝ ν`. This is the convergence of normalized sums in the domain of
attraction of a stable law with index `α ∈ (1, 2)`, centred at the mean, with Lévy measure
`α x^{-α-1} dx` on `(0, ∞)`; it is proved for `1 < α < 2` (`paretoStableCLT`). -/
def ParetoStableCLT (α : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure ℝ)
    (X : ℕ → Ω → ℝ), IIDSample μ P X →
    (∀ x : ℝ, 1 ≤ x → μ (Ioi x) = ENNReal.ofReal (x ^ (-α))) →
    ∃ ν : ProbabilityMeasure ℝ,
      (∀ t : ℝ, charFun (ν : Measure ℝ) t =
        Complex.exp (α * ∫ x in Ioi (0 : ℝ), paretoStableKernel α t x)) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω => (n : ℝ) ^ (-1 / α) * ∑ i ∈ Finset.range n, (X i ω - ∫ x, x ∂μ))
        atTop id (fun _ => P) (ν : Measure ℝ)

/-- `n · (n^{-1/α})² = n^{1 - 2/α}` for `n ≥ 1`. -/
theorem natCast_mul_rpow_neg_one_div_sq {α : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * ((n : ℝ) ^ (-1 / α)) ^ 2 = (n : ℝ) ^ (1 - 2 / α) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le,
    show (1 : ℝ) - 2 / α = 1 + (-1 / α) * ((2 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_add hn0, Real.rpow_one]

/-- `n · (n^{-1/α})^α = 1` for `n ≥ 1`. -/
theorem natCast_mul_rpow_neg_one_div_rpow {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * ((n : ℝ) ^ (-1 / α)) ^ α = 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.rpow_mul hn0.le, show -1 / α * α = -1 by field_simp, Real.rpow_neg_one,
    mul_inv_cancel₀ hn0.ne']

/-- **The stable limit for Pareto tails** holds for `1 < α < 2`. -/
theorem paretoStableCLT {α : ℝ} (h1 : 1 < α) (h2 : α < 2) : ParetoStableCLT α := by
  intro Ω _ P _ μ X hX hPar
  have := hX.isProbabilityMeasure
  have hα0 : 0 < α := by linarith
  set m := ∫ x, x ∂μ with hmdef
  have hint := integrable_of_paretoTail h1 hPar
  have hmap : P.map (X 0) = paretoMeasure 1 α :=
    hX.map_eq.trans (eq_paretoMeasure_of_paretoTail hα0 hPar)
  have hiρ : Integrable id (P.map (X 0)) := hX.map_eq ▸ hint
  have hμρ : ∫ y, y ∂(P.map (X 0)) = m := by rw [hX.map_eq]
  -- the characteristic function of `X - m`
  have hY0 : ∀ s : ℝ, charFun (P.map (fun ω => X 0 ω - m)) s =
      Complex.exp (-(↑s * ↑m * Complex.I)) * (1 + ↑s * ↑m * Complex.I +
        ∫ x, (Complex.exp (↑s * ↑x * Complex.I) - 1 - ↑s * ↑x * Complex.I)
          ∂(paretoMeasure 1 α)) := by
    intro s
    have hm2 : P.map (fun ω => X 0 ω - m) =
        (P.map (X 0)).map (fun x => x - ∫ y, y ∂(P.map (X 0))) := by
      rw [hμρ, Measure.map_map (measurable_sub_const m) (hX.measurable 0)]
      rfl
    rw [hm2, charFun_map_sub_integral _ hiρ, hμρ, hmap]
  -- the characteristic function of the normalized sum
  have mY : ∀ i, AEMeasurable (fun ω => X i ω - m) P := fun i =>
    ((hX.measurable i).sub_const m).aemeasurable
  have hYind : iIndepFun (fun i ω => X i ω - m) P :=
    hX.indep.comp (fun _ x => x - m) (fun _ => measurable_sub_const m)
  have hYid : ∀ i, IdentDistrib (fun ω => X i ω - m) (fun ω => X 0 ω - m) P P :=
    fun i => (hX.identDistrib i).comp (measurable_sub_const m)
  have hSm : ∀ n : ℕ, AEMeasurable
      (fun ω => (n : ℝ) ^ (-1 / α) * ∑ i ∈ Finset.range n, (X i ω - m)) P :=
    fun n => (Finset.aemeasurable_fun_sum _ fun i _ => mY i).const_mul _
  have hsum : ∀ (n : ℕ) (t : ℝ),
      charFun (P.map (fun ω => (n : ℝ) ^ (-1 / α) * ∑ i ∈ Finset.range n, (X i ω - m))) t =
        charFun (P.map (fun ω => X 0 ω - m)) ((n : ℝ) ^ (-1 / α) * t) ^ n := by
    intro n t
    rw [charFun_map_mul_comp (Finset.aemeasurable_fun_sum _ fun i _ => mY i),
      (iIndepFun_iff_finset.mp hYind (Finset.range n)).charFun_map_fun_finsetSum_eq_prod
        (fun i _ => mY i)]
    simp [fun i => (hYid i).map_eq]
  -- convergence of the characteristic functions
  have hcf : ∀ t, Tendsto (fun n : ℕ => charFun (P.map
      (fun ω => (n : ℝ) ^ (-1 / α) * ∑ i ∈ Finset.range n, (X i ω - m))) t) atTop
      (𝓝 (paretoStableCharFun α t)) := by
    intro t
    set r : ℕ → ℝ := fun n => (n : ℝ) ^ (-1 / α) with hrdef
    have hr0 : ∀ n, 0 ≤ r n := fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
    have hrpos : ∀ n : ℕ, 1 ≤ n → 0 < r n := fun n hn =>
      Real.rpow_pos_of_pos (by exact_mod_cast hn) _
    have hrt : Tendsto r atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (by positivity : 0 < 1 / α)).comp
        tendsto_natCast_atTop_atTop
      refine this.congr (fun n => ?_)
      simp [hrdef, neg_div]
    set g : ℕ → ℂ := fun n => charFun (P.map (fun ω => X 0 ω - m)) (r n * t) - 1 with hgdef
    set e1 : ℕ → ℂ := fun n => Complex.exp (-(↑(r n * t) * ↑m * Complex.I)) with he1
    set A : ℕ → ℂ := fun n => (n : ℂ) *
      ∫ x, (Complex.exp (↑(r n * t) * ↑x * Complex.I) - 1 - ↑(r n * t) * ↑x * Complex.I)
        ∂(paretoMeasure 1 α) with hA
    set B : ℕ → ℂ := fun n => (n : ℂ) *
      (Complex.exp (↑(r n * t) * ↑m * Complex.I) - 1 - ↑(r n * t) * ↑m * Complex.I) with hB
    have hid' : ∀ n : ℕ, (n : ℂ) * g n = e1 n * (A n - B n) := by
      intro n
      simp only [hgdef, he1, hA, hB]
      rw [hY0]
      have hee : Complex.exp (-(↑(r n * t) * ↑m * Complex.I)) *
          Complex.exp (↑(r n * t) * ↑m * Complex.I) = 1 := by
        rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      linear_combination (n : ℂ) * hee
    have he1t : Tendsto e1 atTop (𝓝 1) := by
      have hc : Continuous (fun v : ℝ => Complex.exp (-(↑v * ↑m * Complex.I))) := by fun_prop
      have hs : Tendsto (fun n => r n * t) atTop (𝓝 0) := by
        simpa using hrt.mul_const t
      have h0 : Complex.exp (-(((0 : ℝ) : ℂ) * ↑m * Complex.I)) = 1 := by simp
      have h3 := (hc.tendsto 0).comp hs
      rw [h0] at h3
      exact h3
    have hAt : Tendsto A atTop (𝓝 (↑α * paretoStableIntegral α t)) := by
      have hT := (tendsto_setIntegral_Ioi_of_tendsto_zero
        (integrableOn_paretoStableKernel h1 h2 t) hr0 hrt).const_mul (α : ℂ)
      refine hT.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp only [hA]
      rw [integral_paretoMeasure_exp_sub_scale hα0 (hrpos n hn) t, ← mul_assoc]
      congr 1
      have h := natCast_mul_rpow_neg_one_div_rpow hα0 hn
      have hreal : (n : ℝ) * (α * r n ^ α) = α := by
        rw [mul_left_comm, h, mul_one]
      exact_mod_cast hreal.symm
    have hBt : Tendsto B atTop (𝓝 0) := by
      have hb : Tendsto (fun n : ℕ => 3 * (t * m) ^ 2 * (n : ℝ) ^ (1 - 2 / α)) atTop
          (𝓝 0) := by
        have hy : 0 < 2 / α - 1 := by
          have : 1 < 2 / α := (one_lt_div hα0).mpr h2
          linarith
        have := ((tendsto_rpow_neg_atTop hy).comp tendsto_natCast_atTop_atTop).const_mul
          (3 * (t * m) ^ 2)
        rw [mul_zero] at this
        refine this.congr (fun n => ?_)
        simp only [Function.comp_apply]
        congr 2
        ring
      refine squeeze_zero_norm' ?_ hb
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp only [hB]
      have hE := norm_exp_mul_I_sub_one_sub_le_sq (r n * t * m)
      rw [Complex.ofReal_mul (r n * t) m] at hE
      rw [norm_mul, Complex.norm_natCast]
      calc (n : ℝ) * ‖Complex.exp (↑(r n * t) * ↑m * Complex.I) - 1 -
            ↑(r n * t) * ↑m * Complex.I‖ ≤ n * (3 * (r n * t * m) ^ 2) :=
            mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg n)
        _ = 3 * (t * m) ^ 2 * ((n : ℝ) * (r n) ^ 2) := by ring
        _ = 3 * (t * m) ^ 2 * (n : ℝ) ^ (1 - 2 / α) := by
          rw [hrdef, natCast_mul_rpow_neg_one_div_sq hn]
    have key : Tendsto (fun n : ℕ => (n : ℂ) * g n) atTop
        (𝓝 (↑α * paretoStableIntegral α t)) := by
      have := he1t.mul (hAt.sub hBt)
      rw [one_mul, sub_zero] at this
      exact this.congr (fun n => (hid' n).symm)
    have hpow := Complex.tendsto_one_add_pow_exp_of_tendsto key
    refine hpow.congr (fun n => ?_)
    rw [hsum]
    simp [hgdef, hrdef]
  obtain ⟨ν, hν, hconv⟩ := exists_tendstoInDistribution_of_tendsto_charFun hSm
    (continuousAt_paretoStableCharFun_zero h1 h2) hcf
  exact ⟨ν, hν, hconv⟩

section Pareto

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} {X : ℕ → Ω → ℝ} {α : ℝ}

/-- **The Pareto example of the slower-rate Lorenz limit, given the stable limit.** Let `X` be
an i.i.d. sample with law `μ`, `μ(x, ∞) = x^{-α}` for `x ≥ 1`, `1 < α < 2`, and
`r_n = n^{1 - 1/α}`. If `ParetoStableCLT α` holds, then the conclusions of `lorenzSlow_pareto`
hold. -/
theorem lorenzSlow_pareto_of_paretoStableCLT (hα1 : 1 < α) (hα2 : α < 2)
    (hCLT : ParetoStableCLT α) (hX : IIDSample μ P X)
    (hPar : ∀ x : ℝ, 1 ≤ x → μ (Ioi x) = ENNReal.ofReal (x ^ (-α))) :
    Integrable id μ ∧ (∀ᵐ x ∂μ, 1 < x) ∧ ¬ MemLp id 2 μ ∧ ∫ x, x ∂μ = α / (α - 1) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, lorenz μ u = 1 - (1 - u) ^ ((α - 1) / α)) ∧
      Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - 1 / α) / √(n : ℝ)) atTop (𝓝 0) ∧
      ∃ ν : ProbabilityMeasure ℝ,
        (∀ t : ℝ, charFun (ν : Measure ℝ) t =
          Complex.exp (α * ∫ x in Ioi (0 : ℝ), paretoStableKernel α t x)) ∧
        (¬ ∀ᵐ x ∂(ν : Measure ℝ), x = 0) ∧
        TendstoInDistribution
          (fun (n : ℕ) ω => (lorenzSlowProcL1 μ (fun n : ℕ => (n : ℝ) ^ (1 - 1 / α))
              (fun i => X i ω) n,
            (n : ℝ) ^ (1 - 1 / α) * (sampleMean (fun i => X i ω) n - ∫ x, x ∂μ))) atTop
          (fun x => ((-x / ∫ x, x ∂μ) • lorenzL1 μ, x))
          (fun _ => P) (ν : Measure ℝ) ∧
        TendstoInDistribution
          (fun (n : ℕ) ω => (primL1
            (lorenzSlowProcL1 μ (fun n : ℕ => (n : ℝ) ^ (1 - 1 / α)) (fun i => X i ω) n),
            (n : ℝ) ^ (1 - 1 / α) * (sampleMean (fun i => X i ω) n - ∫ x, x ∂μ))) atTop
          (fun x => ((-x / ∫ x, x ∂μ) • primL1 (lorenzL1 μ), x))
          (fun _ => P) (ν : Measure ℝ) ∧
        TendstoInDistribution
          (fun (n : ℕ) ω => ((n : ℝ) ^ (1 - 1 / α) * (empGini (fun i => X i ω) n - gini μ),
            (n : ℝ) ^ (1 - 1 / α) * (sampleMean (fun i => X i ω) n - ∫ x, x ∂μ))) atTop
          (fun x => ((1 - gini μ) / (∫ x, x ∂μ) * x, x))
          (fun _ => P) (ν : Measure ℝ) ∧
        ¬ IsUnifAsympTight P
          (fun n ω => lorenzSlowProc μ (fun n : ℕ => (n : ℝ) ^ (1 - 1 / α)) (fun i => X i ω) n) := by
  have := hX.isProbabilityMeasure
  have hα0 : 0 < α := by linarith
  have hp0 : (1 : ℝ) - 1 / α ≠ 0 := by
    have : 1 / α < 1 := (div_lt_one hα0).mpr hα1
    linarith
  have hint := integrable_of_paretoTail hα1 hPar
  have hgt := ae_one_lt_of_paretoTail hPar
  have hpos : ∀ᵐ x ∂μ, 0 ≤ x := hgt.mono fun x h => by linarith
  have h2 : LeftSecondMoment μ := by
    refine MemLp.zero.ae_eq ?_
    filter_upwards [hpos] with x hx
    rw [Pi.zero_apply]
    exact (max_eq_right (by linarith)).symm
  have hGL1 : genLorenz μ 1 = α / (α - 1) := by
    rw [genLorenz_of_paretoTail hα1 hPar ⟨zero_le_one, le_rfl⟩, sub_self,
      Real.zero_rpow hp0, sub_zero]
    field_simp
  have hμval : ∫ x, x ∂μ = α / (α - 1) := by
    rw [← genLorenz_one hint, hGL1]
  have hμne : ∫ x, x ∂μ ≠ 0 := by
    rw [hμval]
    exact (div_pos hα0 (by linarith)).ne'
  have hL : ∀ u ∈ Icc (0 : ℝ) 1, lorenz μ u = 1 - (1 - u) ^ ((α - 1) / α) := by
    intro u hu
    rw [lorenz_apply, genLorenz_of_paretoTail hα1 hPar hu, hGL1,
      show (α - 1) / α = 1 - 1 / α by field_simp]
    have hα1' : α - 1 ≠ 0 := by linarith
    field_simp
  have hr : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - 1 / α) / √(n : ℝ)) atTop (𝓝 0) := by
    have hy : 0 < 1 / α - 1 / 2 := by
      have : 1 / 2 < 1 / α := by
        rw [div_lt_div_iff₀ (by norm_num) hα0]
        linarith
      linarith
    have h := (tendsto_rpow_neg_atTop hy).comp tendsto_natCast_atTop_atTop
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [Function.comp_apply]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn0]
    congr 1
    ring
  obtain ⟨ν, hcf, hconv⟩ := hCLT P μ X hX hPar
  have hseq : (fun (n : ℕ) ω => (n : ℝ) ^ (-1 / α) *
      ∑ i ∈ Finset.range n, (X i ω - ∫ x, x ∂μ)) =
      fun (n : ℕ) ω => (fun n : ℕ => (n : ℝ) ^ (1 - 1 / α)) n *
        (sampleMean (fun i => X i ω) n - ∫ x, x ∂μ) := by
    funext n ω
    simp only [sampleMean]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hp0' : (1 : ℝ) - α⁻¹ ≠ 0 := by rwa [one_div] at hp0
      simp [Real.zero_rpow hp0']
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have e : (n : ℝ) ^ (1 - 1 / α) = n * n ^ (-1 / α) := by
        rw [show (1 : ℝ) - 1 / α = 1 + (-1 / α) by ring, Real.rpow_add hn0, Real.rpow_one]
      rw [e]
      field_simp
  rw [hseq] at hconv
  have hnd := not_ae_eq_zero_of_charFun_paretoStable hα1 hα2 ν (hcf 1)
  exact ⟨hint, hgt, not_memLp_two_of_paretoTail hα1 hα2 hPar, hμval, hL, hr, ν, hcf, hnd,
    lorenzSlow_tendsto_L1 (r := fun n : ℕ => (n : ℝ) ^ (1 - 1 / α)) hX hint h2 hμne hr hconv,
    lorenzSlow_tendsto_A (r := fun n : ℕ => (n : ℝ) ^ (1 - 1 / α)) hX hint h2 hμne hr hconv,
    lorenzSlow_gini (r := fun n : ℕ => (n : ℝ) ^ (1 - 1 / α)) hX hint h2 hμne hr hconv,
    lorenzSlow_not_unifAsympTight (r := fun n : ℕ => (n : ℝ) ^ (1 - 1 / α)) hX hint h2
      hμne hr hconv hnd⟩

/-- **The Pareto example of the slower-rate Lorenz limit.** Let `X` be an i.i.d. sample with law
`μ`, `μ(x, ∞) = x^{-α}` for `x ≥ 1`, `1 < α < 2`, and `r_n = n^{1 - 1/α}`. Then `E|X| < ∞`,
`X > 1` a.s., `E X² = ∞`, `m = E X = α/(α - 1)`, `L(u) = 1 - (1 - u)^{(α-1)/α}` on `[0, 1]`,
`r_n/√n → 0`, and with `S_α ∼ ν` the stable law with characteristic function
`exp(α ∫_0^∞ (e^{itx} - 1 - itx) x^{-α-1} dx)` (not a point mass):
`(r_n (L̂_n - L), r_n (X̄_n - m)) ⇝ (-L S_α/m, S_α)` in `L¹(0, 1) × ℝ` and `A(0, 1) × ℝ`,
`(r_n (ĝ_n - g), r_n (X̄_n - m)) ⇝ ((1 - g) S_α/m, S_α)`, and `r_n (L̂_n - L)` is not
asymptotically tight in the uniform norm. -/
theorem lorenzSlow_pareto (hα1 : 1 < α) (hα2 : α < 2) (hX : IIDSample μ P X)
    (hPar : ∀ x : ℝ, 1 ≤ x → μ (Ioi x) = ENNReal.ofReal (x ^ (-α))) :
    Integrable id μ ∧ (∀ᵐ x ∂μ, 1 < x) ∧ ¬ MemLp id 2 μ ∧ ∫ x, x ∂μ = α / (α - 1) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, lorenz μ u = 1 - (1 - u) ^ ((α - 1) / α)) ∧
      Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - 1 / α) / √(n : ℝ)) atTop (𝓝 0) ∧
      ∃ ν : ProbabilityMeasure ℝ,
        (∀ t : ℝ, charFun (ν : Measure ℝ) t =
          Complex.exp (α * ∫ x in Ioi (0 : ℝ), paretoStableKernel α t x)) ∧
        (¬ ∀ᵐ x ∂(ν : Measure ℝ), x = 0) ∧
        TendstoInDistribution
          (fun (n : ℕ) ω => (lorenzSlowProcL1 μ (fun n : ℕ => (n : ℝ) ^ (1 - 1 / α))
              (fun i => X i ω) n,
            (n : ℝ) ^ (1 - 1 / α) * (sampleMean (fun i => X i ω) n - ∫ x, x ∂μ))) atTop
          (fun x => ((-x / ∫ x, x ∂μ) • lorenzL1 μ, x))
          (fun _ => P) (ν : Measure ℝ) ∧
        TendstoInDistribution
          (fun (n : ℕ) ω => (primL1
            (lorenzSlowProcL1 μ (fun n : ℕ => (n : ℝ) ^ (1 - 1 / α)) (fun i => X i ω) n),
            (n : ℝ) ^ (1 - 1 / α) * (sampleMean (fun i => X i ω) n - ∫ x, x ∂μ))) atTop
          (fun x => ((-x / ∫ x, x ∂μ) • primL1 (lorenzL1 μ), x))
          (fun _ => P) (ν : Measure ℝ) ∧
        TendstoInDistribution
          (fun (n : ℕ) ω => ((n : ℝ) ^ (1 - 1 / α) * (empGini (fun i => X i ω) n - gini μ),
            (n : ℝ) ^ (1 - 1 / α) * (sampleMean (fun i => X i ω) n - ∫ x, x ∂μ))) atTop
          (fun x => ((1 - gini μ) / (∫ x, x ∂μ) * x, x))
          (fun _ => P) (ν : Measure ℝ) ∧
        ¬ IsUnifAsympTight P
          (fun n ω => lorenzSlowProc μ (fun n : ℕ => (n : ℝ) ^ (1 - 1 / α)) (fun i => X i ω) n) :=
  lorenzSlow_pareto_of_paretoStableCLT hα1 hα2 (paretoStableCLT hα1 hα2) hX hPar

end Pareto

section ParetoLorenz

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}

/-- The Pareto Lorenz curve `L(u) = 1 - (1 - u)^{1 - 1/α}` on `[0, 1]`. -/
theorem lorenz_of_paretoTail (hα : 1 < α)
    (hPar : ∀ x : ℝ, 1 ≤ x → μ (Ioi x) = ENNReal.ofReal (x ^ (-α))) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    lorenz μ u = 1 - (1 - u) ^ (1 - 1 / α) := by
  have hα0 : 0 < α := by linarith
  have hp : 0 < 1 - 1 / α := by
    have : 1 / α < 1 := (div_lt_one hα0).mpr hα
    linarith
  rw [lorenz_apply, genLorenz_of_paretoTail hα hPar hu,
    genLorenz_of_paretoTail hα hPar ⟨zero_le_one, le_rfl⟩, sub_self,
    Real.zero_rpow hp.ne', sub_zero]
  field_simp

/-- `∫_0^1 L = (α - 1)/(2α - 1)` for the Pareto law. -/
theorem integral_lorenz_of_paretoTail (hα : 1 < α)
    (hPar : ∀ x : ℝ, 1 ≤ x → μ (Ioi x) = ENNReal.ofReal (x ^ (-α))) :
    ∫ u in (0 : ℝ)..1, lorenz μ u = (α - 1) / (2 * α - 1) := by
  have hα0 : 0 < α := by linarith
  have hp : 0 < 1 - 1 / α := by
    have : 1 / α < 1 := (div_lt_one hα0).mpr hα
    linarith
  have e : ∫ u in (0 : ℝ)..1, lorenz μ u = ∫ u in (0 : ℝ)..1, (1 - (1 - u) ^ (1 - 1 / α)) := by
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    rw [uIcc_of_le zero_le_one] at hu
    exact lorenz_of_paretoTail hα hPar hu
  have hi : IntervalIntegrable (fun u : ℝ => (1 - u) ^ (1 - 1 / α)) volume 0 1 := by
    have h1 : IntervalIntegrable (fun x : ℝ => x ^ (1 - 1 / α)) volume 1 0 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h2 := h1.comp_sub_left 1
    simpa using h2
  rw [e, intervalIntegral.integral_sub intervalIntegrable_const hi, intervalIntegral.integral_const]
  have e2 := intervalIntegral.integral_comp_sub_left (f := fun x : ℝ => x ^ (1 - 1 / α))
    (a := 0) (b := 1) 1
  simp only [sub_zero, sub_self] at e2
  rw [e2, integral_rpow (Or.inl (by linarith)), Real.one_rpow, Real.zero_rpow (by linarith)]
  have h2 : (2 : ℝ) * α - 1 ≠ 0 := by linarith
  have e3 : 1 - 1 / α + 1 = (2 * α - 1) / α := by field_simp; ring
  rw [e3, div_div_eq_mul_div]
  simp only [sub_zero, smul_eq_mul, mul_one, one_mul]
  rw [eq_div_iff h2, sub_mul, div_mul_cancel₀ _ h2]
  field_simp
  ring

/-- The Pareto Gini coefficient `g = 1/(2α - 1)`. -/
theorem gini_of_paretoTail (hα : 1 < α)
    (hPar : ∀ x : ℝ, 1 ≤ x → μ (Ioi x) = ENNReal.ofReal (x ^ (-α))) :
    gini μ = 1 / (2 * α - 1) := by
  rw [gini_eq, integral_lorenz_of_paretoTail hα hPar]
  have h2 : (2 : ℝ) * α - 1 ≠ 0 := by linarith
  field_simp
  ring

end ParetoLorenz

end QuantileProcess.IntegratedQuantile
