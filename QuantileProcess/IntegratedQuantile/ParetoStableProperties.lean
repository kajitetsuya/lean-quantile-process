/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.ParetoStableLimit

/-!
# The Pareto stable limit: scaling, strict stability, nondegeneracy, continuity

Let `1 < α < 2` and `Ψ(t) = α ∫_0^∞ (e^{itx} - 1 - itx) x^{-α-1} dx` (`paretoStableExponent`),
the exponent of the limit law `ν` of `paretoStableCLT` (`charFun ν t = exp Ψ(t)`).

* `paretoStableExponent_scale`: `Ψ(c t) = c^α Ψ(t)` for `c > 0` (change of variables `x ↦ x/c`);
* `re_paretoStableExponent_lt_zero`: `Re Ψ(t) < 0` for `t ≠ 0`;
* `continuous_paretoStableExponent`: `Ψ` is continuous on `ℝ`;
* `norm_charFun_lt_one_of_paretoStable`, `ne_dirac_of_paretoStable`: `|charFun ν t| < 1` for
  `t ≠ 0`, so `ν` is not a point mass;
* `charFun_pow_of_paretoStable`, `charFun_mul_of_paretoStable`: strict stability,
  `(charFun ν t)^n = charFun ν (n^{1/α} t)`;
* `paretoRate_pos`: `n^{1 - 1/α} > 0` for `n ≥ 1`;
* `lorenzSlow_pareto_stable_properties`: `lorenzSlow_pareto` together with the properties above
  of `ν`.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory ComplexConjugate QuantileProcess.Core
open scoped ENNReal

/-- The exponent `Ψ(t) = α ∫_0^∞ (e^{itx} - 1 - itx) x^{-α-1} dx`. -/
noncomputable def paretoStableExponent (α t : ℝ) : ℂ :=
  (α : ℂ) * ∫ x in Ioi (0 : ℝ), paretoStableKernel α t x

theorem paretoStableExponent_eq (α t : ℝ) :
    paretoStableExponent α t = (α : ℂ) * paretoStableIntegral α t := rfl

/-! ### Scaling and conjugation -/

theorem paretoStableKernel_scale {α c : ℝ} (hc : 0 < c) (t : ℝ) {y : ℝ} (hy : 0 < y) :
    paretoStableKernel α (c * t) (c⁻¹ * y) =
      ((c ^ (α + 1) : ℝ) : ℂ) * paretoStableKernel α t y := by
  unfold paretoStableKernel
  rw [Real.mul_rpow (inv_nonneg.mpr hc.le) hy.le, Real.inv_rpow hc.le, ← Real.rpow_neg hc.le,
    show -(-α - 1) = α + 1 by ring]
  have e : ((c * t : ℝ) : ℂ) * ((c⁻¹ * y : ℝ) : ℂ) = (t : ℂ) * (y : ℂ) := by
    have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    push_cast
    field_simp
  rw [e]
  push_cast
  ring

/-- `I(c t) = c^α I(t)` for `c > 0`. -/
theorem paretoStableIntegral_scale {α c : ℝ} (hc : 0 < c) (t : ℝ) :
    paretoStableIntegral α (c * t) = ((c ^ α : ℝ) : ℂ) * paretoStableIntegral α t := by
  unfold paretoStableIntegral
  have h := integral_comp_mul_left_Ioi (paretoStableKernel α (c * t)) 0 (inv_pos.mpr hc)
  rw [mul_zero, inv_inv,
    setIntegral_congr_fun measurableSet_Ioi (fun y hy => paretoStableKernel_scale hc t hy),
    integral_const_mul, Complex.real_smul] at h
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hpow : ((c ^ (α + 1) : ℝ) : ℂ) = (c : ℂ) * ((c ^ α : ℝ) : ℂ) := by
    rw [Real.rpow_add hc, Real.rpow_one]
    push_cast
    ring
  rw [hpow, mul_assoc] at h
  exact (mul_left_cancel₀ hcC h).symm

theorem paretoStableKernel_neg (α t x : ℝ) :
    paretoStableKernel α (-t) x = conj (paretoStableKernel α t x) := by
  unfold paretoStableKernel
  rw [map_mul, Complex.conj_ofReal, map_sub, map_sub, map_one, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring_nf

/-- `I(-t) = conj I(t)`. -/
theorem paretoStableIntegral_neg (α t : ℝ) :
    paretoStableIntegral α (-t) = conj (paretoStableIntegral α t) := by
  unfold paretoStableIntegral
  simp_rw [paretoStableKernel_neg]
  exact integral_conj

/-- **Scaling**: `Ψ(c t) = c^α Ψ(t)` for `c > 0`. -/
theorem paretoStableExponent_scale {α c : ℝ} (hc : 0 < c) (t : ℝ) :
    paretoStableExponent α (c * t) = ((c ^ α : ℝ) : ℂ) * paretoStableExponent α t := by
  rw [paretoStableExponent_eq, paretoStableExponent_eq, paretoStableIntegral_scale hc]
  ring

/-! ### The real part -/

theorem re_paretoStableIntegral_lt_zero {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) {t : ℝ}
    (ht : t ≠ 0) : (paretoStableIntegral α t).re < 0 := by
  have h1 : (paretoStableIntegral α 1).re < 0 :=
    re_integral_paretoStableKernel_one_lt_zero hα1 hα2
  have pos : ∀ s : ℝ, 0 < s → (paretoStableIntegral α s).re < 0 := by
    intro s hs
    have h := paretoStableIntegral_scale (α := α) hs 1
    rw [mul_one] at h
    rw [h, Complex.re_ofReal_mul]
    exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hs _) h1
  rcases lt_or_gt_of_ne ht with h | h
  · have h' := pos (-t) (by linarith)
    rwa [paretoStableIntegral_neg, Complex.conj_re] at h'
  · exact pos t h

/-- **`Re Ψ(t) < 0` for `t ≠ 0`.** -/
theorem re_paretoStableExponent_lt_zero {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) {t : ℝ}
    (ht : t ≠ 0) : (paretoStableExponent α t).re < 0 := by
  rw [paretoStableExponent_eq, Complex.re_ofReal_mul]
  exact mul_neg_of_pos_of_neg (by linarith) (re_paretoStableIntegral_lt_zero hα1 hα2 ht)

/-! ### Continuity -/

theorem continuous_paretoStableIntegral {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    Continuous (paretoStableIntegral α) := by
  have hα0 : 0 ≤ α := by linarith
  rw [continuous_iff_continuousAt]
  intro t0
  rcases lt_trichotomy t0 0 with h | rfl | h
  · have heq : (fun t : ℝ => (((-t) ^ α : ℝ) : ℂ) * conj (paretoStableIntegral α 1)) =ᶠ[𝓝 t0]
        paretoStableIntegral α := by
      filter_upwards [Iio_mem_nhds h] with t ht
      have hs := paretoStableIntegral_scale (α := α) (c := -t) (by linarith [mem_Iio.mp ht]) 1
      rw [mul_one] at hs
      have e := paretoStableIntegral_neg α (-t)
      rw [neg_neg] at e
      rw [e, hs, map_mul, Complex.conj_ofReal]
    have hc : Continuous (fun t : ℝ => (((-t) ^ α : ℝ) : ℂ) * conj (paretoStableIntegral α 1)) :=
      (Complex.continuous_ofReal.comp
        ((Real.continuous_rpow_const hα0).comp continuous_neg)).mul continuous_const
    exact hc.continuousAt.congr heq
  · unfold ContinuousAt
    rw [paretoStableIntegral_zero]
    exact tendsto_paretoStableIntegral_zero hα1 hα2
  · have heq : (fun t : ℝ => ((t ^ α : ℝ) : ℂ) * paretoStableIntegral α 1) =ᶠ[𝓝 t0]
        paretoStableIntegral α := by
      filter_upwards [Ioi_mem_nhds h] with t ht
      have hs := paretoStableIntegral_scale (α := α) (c := t) (mem_Ioi.mp ht) 1
      rw [mul_one] at hs
      exact hs.symm
    have hc : Continuous (fun t : ℝ => ((t ^ α : ℝ) : ℂ) * paretoStableIntegral α 1) :=
      (Complex.continuous_ofReal.comp (Real.continuous_rpow_const hα0)).mul continuous_const
    exact hc.continuousAt.congr heq

/-- **`Ψ` is continuous on `ℝ`.** -/
theorem continuous_paretoStableExponent {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    Continuous (paretoStableExponent α) :=
  continuous_const.mul (continuous_paretoStableIntegral hα1 hα2)

/-! ### The law with characteristic function `exp Ψ` -/

section Law

variable {α : ℝ} {ν : Measure ℝ}

/-- **`|charFun ν t| < 1` for `t ≠ 0`.** -/
theorem norm_charFun_lt_one_of_paretoStable (hα1 : 1 < α) (hα2 : α < 2)
    (hcf : ∀ t : ℝ, charFun ν t =
      Complex.exp (α * ∫ x in Ioi (0 : ℝ), paretoStableKernel α t x))
    {t : ℝ} (ht : t ≠ 0) : ‖charFun ν t‖ < 1 := by
  rw [hcf, Complex.norm_exp, ← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (re_paretoStableExponent_lt_zero hα1 hα2 ht)

/-- **`ν` is not a point mass.** -/
theorem ne_dirac_of_paretoStable (hα1 : 1 < α) (hα2 : α < 2)
    (hcf : ∀ t : ℝ, charFun ν t =
      Complex.exp (α * ∫ x in Ioi (0 : ℝ), paretoStableKernel α t x))
    (c : ℝ) : ν ≠ Measure.dirac c := by
  intro h
  have h1 := norm_charFun_lt_one_of_paretoStable hα1 hα2 hcf one_ne_zero
  rw [h, charFun_dirac, Complex.norm_exp_ofReal_mul_I] at h1
  exact lt_irrefl _ h1

/-- `charFun ν (c t) = exp(c^α Ψ(t))` for `c > 0`. -/
theorem charFun_mul_of_paretoStable
    (hcf : ∀ t : ℝ, charFun ν t =
      Complex.exp (α * ∫ x in Ioi (0 : ℝ), paretoStableKernel α t x))
    {c : ℝ} (hc : 0 < c) (t : ℝ) :
    charFun ν (c * t) = Complex.exp (((c ^ α : ℝ) : ℂ) * paretoStableExponent α t) := by
  rw [hcf, ← paretoStableExponent_scale hc]
  rfl

/-- **Strict stability**: `(charFun ν t)^n = charFun ν (n^{1/α} t)` for `n ≥ 1`. -/
theorem charFun_pow_of_paretoStable (hα0 : 0 < α)
    (hcf : ∀ t : ℝ, charFun ν t =
      Complex.exp (α * ∫ x in Ioi (0 : ℝ), paretoStableKernel α t x))
    {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    charFun ν t ^ n = charFun ν ((n : ℝ) ^ (1 / α) * t) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [charFun_mul_of_paretoStable hcf (Real.rpow_pos_of_pos hn0 _), ← Real.rpow_mul hn0.le,
    one_div_mul_cancel hα0.ne', Real.rpow_one, hcf, ← Complex.exp_nat_mul]
  rfl

end Law

/-- `r_n = n^{1 - 1/α} > 0` for `n ≥ 1`. -/
theorem paretoRate_pos (α : ℝ) {n : ℕ} (hn : 1 ≤ n) : 0 < (n : ℝ) ^ (1 - 1 / α) :=
  Real.rpow_pos_of_pos (by exact_mod_cast hn) _

/-! ### The Pareto example with the properties of the limit law -/

section Pareto

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} {X : ℕ → Ω → ℝ} {α : ℝ}

/-- **The Pareto example of the slower-rate Lorenz limit, with the properties of the limit
law**: `lorenzSlow_pareto`, and in addition, with
`Ψ(t) = α ∫_0^∞ (e^{itx} - 1 - itx) x^{-α-1} dx`: `Re Ψ(t) < 0` for `t ≠ 0`;
`|charFun ν t| < 1` for `t ≠ 0`; `ν` is not a point mass;
`(charFun ν t)^n = charFun ν (n^{1/α} t)` for `n ≥ 1` (strict stability); `Ψ` is continuous. -/
theorem lorenzSlow_pareto_stable_properties (hα1 : 1 < α) (hα2 : α < 2) (hX : IIDSample μ P X)
    (hPar : ∀ x : ℝ, 1 ≤ x → μ (Ioi x) = ENNReal.ofReal (x ^ (-α))) :
    Integrable id μ ∧ (∀ᵐ x ∂μ, 1 < x) ∧ ¬ MemLp id 2 μ ∧ ∫ x, x ∂μ = α / (α - 1) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, lorenz μ u = 1 - (1 - u) ^ ((α - 1) / α)) ∧
      Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - 1 / α) / √(n : ℝ)) atTop (𝓝 0) ∧
      ∃ ν : ProbabilityMeasure ℝ,
        (∀ t : ℝ, charFun (ν : Measure ℝ) t =
          Complex.exp (α * ∫ x in Ioi (0 : ℝ), paretoStableKernel α t x)) ∧
        (¬ ∀ᵐ x ∂(ν : Measure ℝ), x = 0) ∧
        (∀ t : ℝ, t ≠ 0 → ((α : ℂ) * ∫ x in Ioi (0 : ℝ), paretoStableKernel α t x).re < 0) ∧
        (∀ t : ℝ, t ≠ 0 → ‖charFun (ν : Measure ℝ) t‖ < 1) ∧
        (∀ c : ℝ, (ν : Measure ℝ) ≠ Measure.dirac c) ∧
        (∀ n : ℕ, 1 ≤ n → ∀ t : ℝ,
          charFun (ν : Measure ℝ) t ^ n = charFun (ν : Measure ℝ) ((n : ℝ) ^ (1 / α) * t)) ∧
        Continuous (fun t : ℝ => (α : ℂ) * ∫ x in Ioi (0 : ℝ), paretoStableKernel α t x) ∧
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
  obtain ⟨hint, hgt, hL2, hμ, hL, hr, ν, hcf, hnd, hL1, hA, hG, hNT⟩ :=
    lorenzSlow_pareto hα1 hα2 hX hPar
  exact ⟨hint, hgt, hL2, hμ, hL, hr, ν, hcf, hnd,
    fun t ht => re_paretoStableExponent_lt_zero hα1 hα2 ht,
    fun t ht => norm_charFun_lt_one_of_paretoStable hα1 hα2 hcf ht,
    ne_dirac_of_paretoStable hα1 hα2 hcf,
    fun n hn t => charFun_pow_of_paretoStable (by linarith) hcf hn t,
    continuous_paretoStableExponent hα1 hα2, hL1, hA, hG, hNT⟩

end Pareto

end QuantileProcess.IntegratedQuantile
