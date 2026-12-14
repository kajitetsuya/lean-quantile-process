/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.Distribution
import QuantileProcess.IntegratedQuantile.EmpiricalCLT
import QuantileProcess.Core.Empirical.Cdf

/-!
# The empirical process as an element of `A`

* `distPair_empPrim`: `L_φ(J𝔽_n) = ∫ φ 𝔽_n` for every test function `φ`, i.e.
  `𝔽_n = (J𝔽_n)' ∈ A`.
* `empPrimCe`: `J𝔽_n` as an element of `C_e`.
* `empirical_clt_Ce`: `J𝔽_n` converges in distribution in `C_e` if and only if `E X₁² < ∞`, and
  then to a centered Gaussian law on `C_e` with covariance `Cov(h_x(X₁), h_y(X₁))`. Since
  `J : A → C_e` is an isometric isomorphism, this is the convergence `𝔽_n ⇝ J⁻¹Z` in `A`.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

variable {μ : Measure ℝ}

/-- `𝔽_n = (J𝔽_n)'`: `L_φ(J𝔽_n) = ∫ φ 𝔽_n`, for a law with a finite first moment. -/
theorem distPair_empPrim [IsProbabilityMeasure μ] (hμ : Integrable id μ) {φ : ℝ → ℝ}
    (hφ : IsTest φ) (x : ℕ → ℝ) (n : ℕ) :
    distPair φ (empPrim μ x n) = ∫ t, φ t * empProc μ x n t := by
  set f : ℝ → ℝ := empProc μ x n with hf
  have hfm : Measurable f :=
    measurable_const.mul ((monotone_empCdf x n).measurable.sub (monotone_cdf μ).measurable)
  have hG : ∀ t : ℝ, empPrim μ x n t = ∫ s in Iic t, f s :=
    fun t => empPrim_eq_integral hμ x n t
  obtain ⟨R, hR⟩ := exists_bound_of_hasCompactSupport hφ.2.deriv
  have hle : ∀ x, deriv φ x ≠ 0 → x ≤ R := fun x hx => by
    by_contra hc
    exact hx (hR x (lt_of_lt_of_le (not_le.mp hc) (le_abs_self x)))
  have hfR : IntegrableOn f (Iic R) := integrableOn_empProc hμ x n R
  set k : ℝ → ℝ → ℝ := fun x t => deriv φ x * (if t ≤ x then f t else 0) with hk
  have hφ'm : Measurable (deriv φ) := (hφ.1.continuous_deriv one_le_infty).measurable
  have hkint : Integrable (Function.uncurry k) (volume.prod volume) := by
    have hb : Integrable
        (fun z : ℝ × ℝ => |deriv φ z.1| * (Iic R).indicator (fun t => |f t|) z.2)
        (volume.prod volume) :=
      (IsTest.integrable_deriv hφ).abs.mul_prod
        (IntegrableOn.integrable_indicator (f := fun t => |f t|) hfR.abs measurableSet_Iic)
    refine hb.mono' ?_ (ae_of_all _ ?_)
    · exact ((hφ'm.comp measurable_fst).mul (Measurable.ite
        (measurableSet_le measurable_snd measurable_fst) (hfm.comp measurable_snd)
        measurable_const)).aestronglyMeasurable
    · rintro ⟨x, t⟩
      simp only [Function.uncurry_apply_pair, hk, Real.norm_eq_abs, abs_mul]
      have hind : 0 ≤ (Iic R).indicator (fun t => |f t|) t :=
        indicator_nonneg (fun _ _ => abs_nonneg _) _
      by_cases hx0 : deriv φ x = 0
      · simp [hx0]
      · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        split_ifs with htx
        · rw [indicator_of_mem (show t ∈ Iic R from mem_Iic.mpr (htx.trans (hle x hx0)))]
        · rw [abs_zero]
          exact hind
  have hin1 : ∀ x' : ℝ, ∫ t, k x' t = empPrim μ x n x' * deriv φ x' := by
    intro x'
    have : (fun t => k x' t) = fun t => deriv φ x' * (Iic x').indicator f t := by
      funext t
      simp only [hk, indicator, mem_Iic]
    rw [this, integral_const_mul, integral_indicator measurableSet_Iic, hG, mul_comm]
  have hin2 : ∀ t : ℝ, ∫ x', k x' t = -(φ t * f t) := by
    intro t
    have : (fun x' => k x' t) = fun x' => (Ici t).indicator (deriv φ) x' * f t := by
      funext x'
      simp only [hk, indicator, mem_Ici]
      split_ifs <;> simp
    have hdiff : Differentiable ℝ φ := hφ.1.differentiable (by simp)
    have hlim : Tendsto φ atTop (𝓝 0) := hφ.2.is_zero_at_infty.mono_left atTop_le_cocompact
    rw [this, integral_mul_const, integral_indicator measurableSet_Ici,
      integral_Ici_eq_integral_Ioi,
      integral_Ioi_of_hasDerivAt_of_tendsto hφ.1.continuous.continuousWithinAt
        (fun x _ => (hdiff x).hasDerivAt) (IsTest.integrable_deriv hφ).integrableOn hlim]
    ring
  calc distPair φ (empPrim μ x n)
      = -∫ x', ∫ t, k x' t := by
        rw [distPair]
        congr 1
        exact integral_congr_ae (ae_of_all _ fun x' => (hin1 x').symm)
    _ = -∫ t, ∫ x', k x' t := by rw [integral_integral_swap hkint]
    _ = ∫ t, φ t * empProc μ x n t := by
        simp_rw [hin2, integral_neg, neg_neg, hf]

/-- `J𝔽_n` as an element of `C_e`. -/
noncomputable def empPrimCe (μ : Measure ℝ) (x : ℕ → ℝ) (n : ℕ) : Ce :=
  ⟨empPrim μ x n, empPrim_mem_Ce μ x n⟩

theorem measurable_empPrimCe {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (μ : Measure ℝ) (n : ℕ) :
    Measurable fun ω => empPrimCe μ (fun i => X i ω) n :=
  (measurable_empPrim hX μ n).subtype_mk

/-- Convergence in distribution of `J𝔽_n` in `C(EReal, ℝ)` to a law carried by `C_e` transfers to
`C_e` (Tietze extension of bounded continuous functions). -/
theorem tendstoInDistribution_Ce_of {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (ν : Measure C(EReal, ℝ)) [IsProbabilityMeasure ν] (ν' : Measure Ce)
    [IsProbabilityMeasure ν'] (hmap : ν'.map Subtype.val = ν)
    (hconv : TendstoInDistribution (fun n ω => empPrim μ (fun i => X i ω) n) atTop id
      (fun _ => P) ν) :
    TendstoInDistribution (fun n ω => empPrimCe μ (fun i => X i ω) n) atTop id
      (fun _ => P) ν' := by
  have hme := measurableEmbedding_Ce_val
  have hm : ∀ n, Measurable fun ω => empPrimCe μ (fun i => X i ω) n := fun n =>
    measurable_empPrimCe hX μ n
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n => (hm n).aemeasurable) aemeasurable_id]
  have hamb := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n => (measurable_empPrim hX μ n).aemeasurable) aemeasurable_id).mp hconv
  intro F
  obtain ⟨G, -, hG⟩ :=
    BoundedContinuousFunction.exists_extension_norm_eq_of_isClosedEmbedding F
      isClosedEmbedding_Ce_val
  have hlim : ∫ ω, F (id ω) ∂ν' = ∫ ω, G (id ω) ∂ν := by
    rw [← hmap, hme.integral_map]
    exact integral_congr_ae (ae_of_all _ fun x => (congrFun hG x).symm)
  rw [hlim]
  refine (hamb G).congr fun n => integral_congr_ae (ae_of_all _ fun ω => ?_)
  exact congrFun hG (empPrimCe μ (fun i => X i ω) n)

/-- **Weak convergence of `J𝔽_n` in `C_e`, equivalently of `𝔽_n` in `A`**: `J𝔽_n` converges in
distribution in `C_e` iff `E X₁² < ∞`; then the limit is a centered Gaussian law on `C_e` with
covariance `Cov(h_x(X₁), h_y(X₁))`. -/
theorem empirical_clt_Ce {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ}
    (hX : IIDSample μ P X) (hX₀ : Integrable (X 0) P) :
    ((∃ ν : Measure Ce, ∃ _ : IsProbabilityMeasure ν,
      TendstoInDistribution (fun n ω => empPrimCe μ (fun i => X i ω) n) atTop id
        (fun _ => P) ν) ↔
      MemLp (X 0) 2 P) ∧
    (MemLp (X 0) 2 P → ∃ ν : Measure Ce, ∃ _ : IsGaussian ν,
      (∀ x, ∫ f, (f : C(EReal, ℝ)) x ∂ν = 0) ∧
      (∀ x y, ∫ f, (f : C(EReal, ℝ)) x * (f : C(EReal, ℝ)) y ∂ν =
        cov[fun ω => hIdx x (X 0 ω), fun ω => hIdx y (X 0 ω); P]) ∧
      TendstoInDistribution (fun n ω => empPrimCe μ (fun i => X i ω) n) atTop id
        (fun _ => P) ν) := by
  have hme := measurableEmbedding_Ce_val
  have key : MemLp (X 0) 2 P → ∃ ν : Measure C(EReal, ℝ), ∃ ν' : Measure Ce,
      ∃ _ : IsGaussian ν', ν'.map Subtype.val = ν ∧ (∀ x, ∫ f, f x ∂ν = 0) ∧
      (∀ x y, ∫ f, f x * f y ∂ν =
        cov[fun ω => hIdx x (X 0 ω), fun ω => hIdx y (X 0 ω); P]) ∧
      TendstoInDistribution (fun n ω => empPrimCe μ (fun i => X i ω) n) atTop id
        (fun _ => P) ν' := by
    intro hX2
    obtain ⟨ν, hG, hmean, hcov, hsupp, hconv⟩ :=
      tendstoInDistribution_of_memLp_two hX hX₀ hX2
    have hmap : (ν.comap Subtype.val : Measure Ce).map Subtype.val = ν := by
      rw [hme.map_comap, Subtype.range_coe_subtype]
      exact Measure.restrict_eq_self_of_ae_mem (hsupp.mono fun f hf => mem_Ce.mpr hf)
    have hprob : IsProbabilityMeasure (ν.comap Subtype.val : Measure Ce) := ⟨by
      rw [← Set.preimage_univ (f := (Subtype.val : Ce → C(EReal, ℝ))),
        ← Measure.map_apply hme.measurable MeasurableSet.univ, hmap, measure_univ]⟩
    exact ⟨ν, ν.comap Subtype.val, isGaussian_of_map_val ν _ hmap, hmap, hmean, hcov,
      tendstoInDistribution_Ce_of hX.measurable ν (ν.comap Subtype.val) hmap hconv⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨ν, _, hconv⟩
    have h2 := hconv.continuous_comp continuous_subtype_val
    exact memLp_two_of_tendstoInDistribution hX hX₀ h2
  · intro hX2
    obtain ⟨ν, ν', hG', -, -, -, hconv'⟩ := key hX2
    exact ⟨ν', inferInstance, hconv'⟩
  · intro hX2
    obtain ⟨ν, ν', hG', hmap, hmean, hcov, hconv'⟩ := key hX2
    refine ⟨ν', hG', fun x => ?_, fun x y => ?_, hconv'⟩
    · have := hmean x
      rw [← hmap, hme.integral_map] at this
      exact this
    · have := hcov x y
      rw [← hmap, hme.integral_map] at this
      exact this

end QuantileProcess.IntegratedQuantile
