/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.LorenzDefs
import QuantileProcess.IntegratedQuantile.TailsL1
import QuantileProcess.IntegratedQuantile.TailsFiniteMean
import QuantileProcess.IntegratedQuantile.InverseMap
import QuantileProcess.Core.CLT.SecondMoment
import QuantileProcess.Core.Spaces.Separable
import Mathlib.Probability.StrongLaw

/-!
# The Lorenz process: the normalization identity and measurability

Let `F` be a cdf with `GL = intQuantileFn F`, `L = GL/GL(1)` its Lorenz curve (`lorenzFn F`),
and let `x : ℕ → ℝ` be data with sample mean `X̄_n`, empirical integrated quantile
`GL_n = intQuantileFn (empCdf x n)` and empirical Lorenz curve `L̂_n = GL_n/X̄_n` (`L̂_n(u) = u`
when `X̄_n = 0`).

* `intQuantileFn_empCdf_eq_zero_of_sampleMean`: for nonnegative data with `X̄_n = 0`, `GL_n = 0`
  on `[0, 1]`.
* `lorenz_identity`: the normalization identity with rate `√n`,
  `X̄_n √n (L̂_n - L) = √n (GL_n - GL) - √n (X̄_n - GL(1)) L` on `[0, 1]`, for nonnegative data
  (including data with `X̄_n = 0`) and `GL(1) ≠ 0`.

## Elements of `L¹(0, 1)`

All definitions are total and take no proof arguments; each is `0` when the function it
represents is not in `L¹(0, 1)`:

* `lorenzK F`: `L` on `(0, 1)`, extended by `0`, as a function;
* `lorenzLp F`: the class of `L = lorenzFn F` (`coeFn_lorenzLp`, under
  `GL ∈ L¹(0, 1)`, which holds for every integrable cdf);
* `lorenzLpOf F x n`: the class of `√n (L̂_n - L)` (`coeFn_lorenzLpOf`); it is the same element
  for all data with `X̄_n = 0` (`lorenzLpOf_eq_of_sampleMean_eq_zero`, no hypothesis);
* for a law `μ`, `lorenzL1 μ = lorenzLp (cdf μ)` and
  `lorenzProcL1 μ x n = lorenzLpOf (cdf μ) x n` (definitions); under `E|X| < ∞`, `lorenzProcL1 μ x n` is the class of the Lorenz
  process `lorenzProc μ x n` (`coeFn_lorenzProcL1`).

The normalization identity in `L¹(0, 1)`: `lorenzLpOf_of_ne` (divided by `X̄_n ≠ 0`, for all
data) and `sampleMean_smul_lorenzLpOf` (for nonnegative data), with the class of
`√n (GL_n - GL)` written as an explicit `toLp`; for a law `μ` with `E|X| < ∞` and `E X ≠ 0` the
same identities with the integrated quantile process `iqProcL1 μ x n`
(`lorenzProcL1_eq_of_sampleMean_ne`, `sampleMean_smul_lorenzProcL1_eq`), and their forms for a
sample `X` evaluated at `ω`, with `√n (X̄_n - E X) = normSum X (E X) n ω`
(`lorenzProcL1_of_ne`, `sampleMean_smul_lorenzProcL1`). The map `x ↦ √n (L̂_n - L)` is Borel
measurable on `ℕ → ℝ` (`measurable_lorenzLpOf`), so `lorenzProcL1 μ (fun i => X i ω) n` is a
Borel random element of `L¹(0, 1)` for a measurable sample (`measurable_lorenzProcL1`).

## Samples

For an i.i.d. sample `X` with law `μ` (`IIDSample μ P X`): the strong law
`ae_tendsto_sampleMean`, `tendstoInMeasure_sampleMean`, and `P(X̄_n = 0) → 0` when `E X ≠ 0`
(`tendsto_measure_sampleMean_eq_zero`); `ae_forall_nonneg_of_iidSample`: `X ≥ 0` `μ`-a.s. gives
`X i ω ≥ 0` for all `i`, `P`-a.s.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

/-! ### Deterministic facts -/

section Deterministic

variable {F : ℝ → ℝ}

theorem sampleMean_zero (x : ℕ → ℝ) : sampleMean x 0 = 0 := by
  simp [sampleMean]

theorem sampleMean_zero_seq (n : ℕ) : sampleMean (0 : ℕ → ℝ) n = 0 := by
  simp [sampleMean]

theorem pos_of_sampleMean_ne_zero {x : ℕ → ℝ} {n : ℕ} (h : sampleMean x n ≠ 0) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd (sampleMean_zero x) h
  · exact hn

/-- `x ↦ X̄_n` is measurable on `ℕ → ℝ` (product σ-algebra). -/
theorem measurable_sampleMean (n : ℕ) : Measurable fun x : ℕ → ℝ => sampleMean x n :=
  measurable_const.mul (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)

/-- `√n (X̄_n - m) = n^{-1/2} ∑_{i<n} (x_i - m)`. -/
theorem sqrt_mul_sampleMean_sub (x : ℕ → ℝ) (n : ℕ) (m : ℝ) :
    √(n : ℝ) * (sampleMean x n - m) = (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (x i - m) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sampleMean]
  have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  have hsq : (n : ℝ) = √(n : ℝ) * √(n : ℝ) := (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sampleMean]
  generalize √(n : ℝ) = s at hs hsq ⊢
  rw [hsq]
  field_simp

/-- For nonnegative data with `X̄_n = 0`, the empirical quantile vanishes on `(0, 1]`. -/
theorem quantileFn_empCdf_eq_zero_of_sampleMean {x : ℕ → ℝ} {n : ℕ} (hx : ∀ i, 0 ≤ x i)
    (h : sampleMean x n = 0) {v : ℝ} (hv : v ∈ Ioc (0 : ℝ) 1) :
    quantileFn (empCdf x n) v = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have e : {t : ℝ | v ≤ empCdf x 0 t} = ∅ := by
      ext t
      simp [empCdf, not_le.mpr hv.1]
    simp only [quantileFn, e, Real.sInf_empty]
  · have hs : ∑ i ∈ Finset.range n, x i = 0 := by
      have hn' : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hn.ne')
      exact (mul_eq_zero.mp h).resolve_left hn'
    have hz : ∀ i ∈ Finset.range n, x i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hx i).mp hs
    have hb := abs_quantile_empCdf_le (x := x) hn hv
    have h0 : ∑ i ∈ Finset.range n, |x i| = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hz i hi, abs_zero]
    rw [h0] at hb
    exact abs_nonpos_iff.mp hb

/-- For nonnegative data with `X̄_n = 0`, `GL_n = 0` on `[0, 1]`. -/
theorem intQuantileFn_empCdf_eq_zero_of_sampleMean {x : ℕ → ℝ} {n : ℕ} (hx : ∀ i, 0 ≤ x i)
    (h : sampleMean x n = 0) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    intQuantileFn (empCdf x n) u = 0 := by
  rw [intQuantileFn, intervalIntegral.integral_of_le hu0]
  refine (setIntegral_congr_fun (g := fun _ => (0 : ℝ)) measurableSet_Ioc fun v hv => ?_).trans
    (integral_zero _ _)
  exact quantileFn_empCdf_eq_zero_of_sampleMean hx h ⟨hv.1, hv.2.trans hu1⟩

/-- **The normalization identity** with rate `√n`, on `[0, 1]`:
`X̄_n · √n (L̂_n - L) = √n (GL_n - GL) - √n (X̄_n - GL(1)) L`, for nonnegative data (when
`X̄_n = 0` both sides vanish, since then `GL_n = 0`) and `GL(1) ≠ 0`. -/
theorem lorenz_identity {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (hμ : intQuantileFn F 1 ≠ 0) (n : ℕ)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    sampleMean x n * (√(n : ℝ) * (empLorenz x n u - lorenzFn F u)) =
      √(n : ℝ) * (intQuantileFn (empCdf x n) u - intQuantileFn F u) -
        √(n : ℝ) * (sampleMean x n - intQuantileFn F 1) * lorenzFn F u := by
  simp only [empLorenz, lorenzFn]
  split_ifs with h
  · rw [h, intQuantileFn_empCdf_eq_zero_of_sampleMean hx h hu0 hu1]
    field_simp
    ring
  · field_simp
    ring

/-- For an integrable cdf, `GL ∈ L¹(0, 1)` (it is continuous on `[0, 1]`). -/
theorem _root_.QuantileProcess.Core.IsIntegrableCDF.integrableOn_intQuantileFn
    (hF : IsIntegrableCDF F) : IntegrableOn (intQuantileFn F) (Ioo 0 1) :=
  ((continuousOn_intQuantileFn hF).integrableOn_Icc).mono_set Ioo_subset_Icc_self

/-- `L` on `(0, 1)`, extended by `0`. -/
noncomputable def lorenzK (F : ℝ → ℝ) (u : ℝ) : ℝ :=
  if u ∈ Ioo (0 : ℝ) 1 then lorenzFn F u else 0

theorem lorenzK_of_mem {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : lorenzK F u = lorenzFn F u := by
  simp [lorenzK, hu]

theorem lorenzK_ae_eq : lorenzK F =ᵐ[unifP] lorenzFn F := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact lorenzK_of_mem hu

theorem measurable_lorenzK (hF : IsIntegrableCDF F) : Measurable (lorenzK F) := by
  classical
  have e : lorenzK F = (Ioo (0 : ℝ) 1).piecewise (lorenzFn F) (fun _ => 0) := by
    funext u
    simp only [lorenzK, Set.piecewise]
  rw [e]
  exact ContinuousOn.measurable_piecewise
    (((continuousOn_intQuantileFn hF).mono Ioo_subset_Icc_self).div_const _) continuousOn_const
    measurableSet_Ioo

/-- If `GL ∈ L¹(0, 1)`, then `L ∈ L¹(0, 1)`. -/
theorem memLp_lorenzFn (hGL : IntegrableOn (intQuantileFn F) (Ioo 0 1)) :
    MemLp (lorenzFn F) 1 unifP := by
  rw [memLp_one_iff_integrable]
  exact hGL.div_const _

theorem memLp_lorenzK (hGL : IntegrableOn (intQuantileFn F) (Ioo 0 1)) :
    MemLp (lorenzK F) 1 unifP :=
  (memLp_lorenzFn hGL).ae_eq lorenzK_ae_eq.symm

theorem memLp_id_unifP : MemLp (fun u : ℝ => u) 1 unifP := by
  rw [memLp_one_iff_integrable]
  exact (continuous_id.integrableOn_Icc (a := (0 : ℝ)) (b := 1)).mono_set Ioo_subset_Icc_self

/-- `L̂_n ∈ L¹(0, 1)` for all data. -/
theorem memLp_empLorenz (x : ℕ → ℝ) (n : ℕ) : MemLp (empLorenz x n) 1 unifP := by
  by_cases h : sampleMean x n = 0
  · have e : empLorenz x n = fun u => u := funext fun u => by simp [empLorenz, h]
    rw [e]
    exact memLp_id_unifP
  · have hn := pos_of_sampleMean_ne_zero h
    have e : empLorenz x n = fun u => intQuantileFn (empCdf x n) u / sampleMean x n :=
      funext fun u => by simp [empLorenz, h]
    rw [e, memLp_one_iff_integrable]
    exact (integrableOn_intQuantileFn_empCdf x hn).div_const _

/-- `√n (L̂_n - L) ∈ L¹(0, 1)` when `GL ∈ L¹(0, 1)`. -/
theorem memLp_sqrt_mul_empLorenz_sub (hGL : IntegrableOn (intQuantileFn F) (Ioo 0 1))
    (x : ℕ → ℝ) (n : ℕ) :
    MemLp (fun u => √(n : ℝ) * (empLorenz x n u - lorenzFn F u)) 1 unifP :=
  ((memLp_empLorenz x n).sub (memLp_lorenzFn hGL)).const_mul _

/-- `√n (GL_n - GL) ∈ L¹(0, 1)` when `GL ∈ L¹(0, 1)`. -/
theorem memLp_sqrt_mul_intQuantileFn_sub (hGL : IntegrableOn (intQuantileFn F) (Ioo 0 1))
    (x : ℕ → ℝ) (n : ℕ) :
    MemLp (fun u => √(n : ℝ) * (intQuantileFn (empCdf x n) u - intQuantileFn F u)) 1 unifP := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have e : (fun u => √((0 : ℕ) : ℝ) *
        (intQuantileFn (empCdf x 0) u - intQuantileFn F u)) = fun _ => 0 := by
      funext u
      simp
    rw [e]
    exact MemLp.zero'
  · rw [memLp_one_iff_integrable]
    exact ((integrableOn_intQuantileFn_empCdf x hn).sub hGL).const_mul _

open Classical in
/-- The Lorenz curve `L = lorenzFn F` as an element of `L¹(0, 1)` (`0` when `L ∉ L¹(0, 1)`). -/
noncomputable def lorenzLp (F : ℝ → ℝ) : Lp ℝ 1 unifP :=
  if h : MemLp (lorenzFn F) 1 unifP then h.toLp _ else 0

open Classical in
/-- `√n (L̂_n - L)` for the data `x` as an element of `L¹(0, 1)`, `L = lorenzFn F` (`0` when it
is not in `L¹(0, 1)`). -/
noncomputable def lorenzLpOf (F : ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ) : Lp ℝ 1 unifP :=
  if h : MemLp (fun u => √(n : ℝ) * (empLorenz x n u - lorenzFn F u)) 1 unifP then h.toLp _
  else 0

theorem lorenzLp_eq_toLp (h : MemLp (lorenzFn F) 1 unifP) : lorenzLp F = h.toLp _ := by
  simp only [lorenzLp, h, ↓reduceDIte]

theorem coeFn_lorenzLp_of_memLp (h : MemLp (lorenzFn F) 1 unifP) :
    (lorenzLp F : ℝ → ℝ) =ᵐ[unifP] lorenzFn F := by
  rw [lorenzLp_eq_toLp h]
  exact h.coeFn_toLp

theorem coeFn_lorenzLp (hGL : IntegrableOn (intQuantileFn F) (Ioo 0 1)) :
    (lorenzLp F : ℝ → ℝ) =ᵐ[unifP] lorenzFn F :=
  coeFn_lorenzLp_of_memLp (memLp_lorenzFn hGL)

theorem lorenzLpOf_eq_toLp (hGL : IntegrableOn (intQuantileFn F) (Ioo 0 1)) (x : ℕ → ℝ)
    (n : ℕ) : lorenzLpOf F x n = (memLp_sqrt_mul_empLorenz_sub hGL x n).toLp _ := by
  simp only [lorenzLpOf, memLp_sqrt_mul_empLorenz_sub hGL x n, ↓reduceDIte]

theorem coeFn_lorenzLpOf (hGL : IntegrableOn (intQuantileFn F) (Ioo 0 1)) (x : ℕ → ℝ)
    (n : ℕ) :
    (lorenzLpOf F x n : ℝ → ℝ) =ᵐ[unifP] fun u => √(n : ℝ) * (empLorenz x n u - lorenzFn F u) := by
  rw [lorenzLpOf_eq_toLp hGL]
  exact (memLp_sqrt_mul_empLorenz_sub hGL x n).coeFn_toLp

/-- On data with `X̄_n = 0`, `√n (L̂_n - L) = √n (id - L)` does not depend on the data. -/
theorem lorenzLpOf_eq_of_sampleMean_eq_zero {n : ℕ} {x y : ℕ → ℝ}
    (hx : sampleMean x n = 0) (hy : sampleMean y n = 0) :
    lorenzLpOf F x n = lorenzLpOf F y n := by
  have e : (fun u => √(n : ℝ) * (empLorenz x n u - lorenzFn F u)) =
      fun u => √(n : ℝ) * (empLorenz y n u - lorenzFn F u) := by
    funext u
    simp [empLorenz, hx, hy]
  unfold lorenzLpOf
  rw [e]

/-- **The normalization identity divided by `X̄_n ≠ 0`**, for all data:
`√n (L̂_n - L) = X̄_n⁻¹ (√n (GL_n - GL) - √n (X̄_n - GL(1)) L)` in `L¹(0, 1)`. -/
theorem lorenzLpOf_of_ne (hGL : IntegrableOn (intQuantileFn F) (Ioo 0 1))
    (hμ : intQuantileFn F 1 ≠ 0) {n : ℕ} {x : ℕ → ℝ} (h : sampleMean x n ≠ 0) :
    lorenzLpOf F x n = (sampleMean x n)⁻¹ •
      ((memLp_sqrt_mul_intQuantileFn_sub hGL x n).toLp _ -
        (√(n : ℝ) * (sampleMean x n - intQuantileFn F 1)) • lorenzLp F) := by
  rw [lorenzLpOf_eq_toLp hGL, lorenzLp_eq_toLp (memLp_lorenzFn hGL), ← MemLp.toLp_const_smul,
    ← MemLp.toLp_sub, ← MemLp.toLp_const_smul]
  refine MemLp.toLp_congr _ _ (Eventually.of_forall fun u => ?_)
  simp only [empLorenz, h, ↓reduceIte, lorenzFn, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  field_simp
  ring

/-- **The normalization identity in `L¹(0, 1)`** for nonnegative data:
`X̄_n · √n (L̂_n - L) = √n (GL_n - GL) - √n (X̄_n - GL(1)) L`. -/
theorem sampleMean_smul_lorenzLpOf (hGL : IntegrableOn (intQuantileFn F) (Ioo 0 1))
    (hμ : intQuantileFn F 1 ≠ 0) (n : ℕ) {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) :
    sampleMean x n • lorenzLpOf F x n =
      (memLp_sqrt_mul_intQuantileFn_sub hGL x n).toLp _ -
        (√(n : ℝ) * (sampleMean x n - intQuantileFn F 1)) • lorenzLp F := by
  by_cases h : sampleMean x n = 0
  · rw [h, zero_smul, lorenzLp_eq_toLp (memLp_lorenzFn hGL), ← MemLp.toLp_const_smul,
      ← MemLp.toLp_sub]
    refine (Lp.eq_zero_iff_ae_eq_zero.mpr ?_).symm
    filter_upwards [MemLp.coeFn_toLp ((memLp_sqrt_mul_intQuantileFn_sub hGL x n).sub
        ((memLp_lorenzFn hGL).const_smul (√(n : ℝ) * (0 - intQuantileFn F 1)))),
      ae_restrict_mem measurableSet_Ioo] with u e hu
    rw [e]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, lorenzFn,
      intQuantileFn_empCdf_eq_zero_of_sampleMean hx h hu.1.le hu.2.le]
    field_simp
    ring
  · rw [lorenzLpOf_of_ne hGL hμ h, smul_smul, mul_inv_cancel₀ h, one_smul]

/-- If `|x i - y i| ≤ ε` for `i < n`, the classes of `√n (GL_n - GL)` for `x` and `y` are at
`L¹` distance at most `√n ε`. -/
theorem norm_toLp_sqrt_mul_intQuantileFn_sub_le
    (hGL : IntegrableOn (intQuantileFn F) (Ioo 0 1)) {n : ℕ} {x y : ℕ → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ i < n, |x i - y i| ≤ ε) :
    ‖(memLp_sqrt_mul_intQuantileFn_sub hGL x n).toLp _ -
      (memLp_sqrt_mul_intQuantileFn_sub hGL y n).toLp _‖ ≤ √(n : ℝ) * ε := by
  set A := (memLp_sqrt_mul_intQuantileFn_sub hGL x n).toLp _ with hA
  set B := (memLp_sqrt_mul_intQuantileFn_sub hGL y n).toLp _ with hB
  have hb := Lp.norm_le_of_ae_bound (μ := unifP) (p := 1) (f := A - B)
    (C := √(n : ℝ) * ε) (by positivity) ?_
  · have hU : measureUnivNNReal unifP = 1 := by simp [measureUnivNNReal]
    simpa [hU] using hb
  filter_upwards [Lp.coeFn_sub A B, (memLp_sqrt_mul_intQuantileFn_sub hGL x n).coeFn_toLp,
    (memLp_sqrt_mul_intQuantileFn_sub hGL y n).coeFn_toLp, ae_restrict_mem measurableSet_Ioo]
    with u h1 h2 h3 hu
  rw [h1, Pi.sub_apply, hA, hB, h2, h3]
  simp only [Real.norm_eq_abs]
  rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have e : intQuantileFn (empCdf x n) u - intQuantileFn F u -
        (intQuantileFn (empCdf y n) u - intQuantileFn F u) =
        intQuantileFn (empCdf x n) u - intQuantileFn (empCdf y n) u := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (abs_intQuantileFn_empCdf_sub_le hn hu.1.le hu.2.le h)
      (Real.sqrt_nonneg _)

/-- `x ↦ √n (GL_n - GL)` is continuous from `ℕ → ℝ` (product topology) into `L¹(0, 1)`. -/
theorem continuous_toLp_sqrt_mul_intQuantileFn_sub
    (hGL : IntegrableOn (intQuantileFn F) (Ioo 0 1)) (n : ℕ) :
    Continuous fun x : ℕ → ℝ => (memLp_sqrt_mul_intQuantileFn_sub hGL x n).toLp _ := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h1 : 0 < √(n : ℝ) + 1 := by positivity
  have hδ : 0 < ε / (√(n : ℝ) + 1) := div_pos hε h1
  have hev : ∀ᶠ y in 𝓝 x, ∀ i ∈ Finset.range n, dist (y i) (x i) < ε / (√(n : ℝ) + 1) := by
    rw [eventually_all_finset]
    intro i _
    exact Metric.tendsto_nhds.mp ((continuous_apply i).tendsto x) _ hδ
  filter_upwards [hev] with y hy
  rw [dist_eq_norm]
  refine (norm_toLp_sqrt_mul_intQuantileFn_sub_le hGL hδ.le fun i hi => ?_).trans_lt ?_
  · rw [← Real.dist_eq]
    exact (hy i (Finset.mem_range.mpr hi)).le
  · rw [← mul_div_assoc, div_lt_iff₀ h1]
    nlinarith

/-- `x ↦ √n (L̂_n - L)` is Borel measurable on `ℕ → ℝ` (product σ-algebra). -/
theorem measurable_lorenzLpOf (hGL : IntegrableOn (intQuantileFn F) (Ioo 0 1))
    (hμ : intQuantileFn F 1 ≠ 0) (n : ℕ) : Measurable fun x => lorenzLpOf F x n := by
  have hS := measurable_sampleMean n
  have e : (fun x => lorenzLpOf F x n) = fun x => if sampleMean x n = 0 then lorenzLpOf F 0 n
      else (sampleMean x n)⁻¹ • ((memLp_sqrt_mul_intQuantileFn_sub hGL x n).toLp _ -
        (√(n : ℝ) * (sampleMean x n - intQuantileFn F 1)) • lorenzLp F) := by
    funext x
    split_ifs with h
    · exact lorenzLpOf_eq_of_sampleMean_eq_zero h (sampleMean_zero_seq n)
    · exact lorenzLpOf_of_ne hGL hμ h
  rw [e]
  refine Measurable.ite (measurableSet_eq_fun hS measurable_const) measurable_const ?_
  exact hS.inv.smul ((continuous_toLp_sqrt_mul_intQuantileFn_sub hGL n).measurable.sub
    ((measurable_const.mul (hS.sub_const _)).smul_const _))

end Deterministic

/-! ### The law versions -/

section Law

variable {μ : Measure ℝ}

/-- The Lorenz curve `L` of the law `μ` as an element of `L¹(0, 1)`. -/
noncomputable def lorenzL1 (μ : Measure ℝ) : Lp ℝ 1 unifP := lorenzLp (cdf μ)

/-- The Lorenz process `𝕃_n = √n (L̂_n - L)` of the data `x`, `L` the Lorenz curve of `μ`, as an
element of `L¹(0, 1)`. -/
noncomputable def lorenzProcL1 (μ : Measure ℝ) (x : ℕ → ℝ) (n : ℕ) : Lp ℝ 1 unifP :=
  lorenzLpOf (cdf μ) x n

/-- `√n (X̄_n - m) = normSum X m n ω` for a sample `X` evaluated at `ω`. -/
theorem sqrt_mul_sampleMean_sub_eq_normSum {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (m : ℝ) : √(n : ℝ) * (sampleMean (fun i => X i ω) n - m) = normSum X m n ω :=
  sqrt_mul_sampleMean_sub _ n m

theorem measurable_normSum {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (m : ℝ) (n : ℕ) : Measurable (normSum X m n) :=
  measurable_const.mul (Finset.measurable_sum _ fun i _ => (hX i).sub_const m)

variable [IsProbabilityMeasure μ]

/-- Under `E|X| < ∞`, `GL ∈ L¹(0, 1)`. -/
theorem integrableOn_genLorenz_of_integrable (hint : Integrable id μ) :
    IntegrableOn (intQuantileFn (cdf μ)) (Ioo 0 1) :=
  (isIntegrableCDF_cdf hint).integrableOn_intQuantileFn

/-- `GL(1) = E X ≠ 0`. -/
theorem intQuantileFn_cdf_one_ne_zero (hint : Integrable id μ) (hμ : ∫ x, x ∂μ ≠ 0) :
    intQuantileFn (cdf μ) 1 ≠ 0 := by
  have h := genLorenz_one hint
  rw [genLorenz] at h
  rw [h]
  exact hμ

theorem coeFn_lorenzL1 (hint : Integrable id μ) : (lorenzL1 μ : ℝ → ℝ) =ᵐ[unifP] lorenz μ :=
  coeFn_lorenzLp (integrableOn_genLorenz_of_integrable hint)

theorem coeFn_lorenzProcL1 (hint : Integrable id μ) (x : ℕ → ℝ) (n : ℕ) :
    (lorenzProcL1 μ x n : ℝ → ℝ) =ᵐ[unifP] lorenzProc μ x n :=
  coeFn_lorenzLpOf (integrableOn_genLorenz_of_integrable hint) x n

/-- Under `E|X| < ∞`, the integrated quantile process `iqProcL1 μ x n` is the explicit class
of `√n (GL_n - GL)`. -/
theorem iqProcL1_eq_toLp_intQuantileFn (hint : Integrable id μ) (x : ℕ → ℝ) (n : ℕ) :
    iqProcL1 μ x n =
      (memLp_sqrt_mul_intQuantileFn_sub (integrableOn_genLorenz_of_integrable hint) x n).toLp _ := by
  rw [iqProcL1_eq (integrableOn_genLorenz_of_integrable hint)]
  rfl

/-- The normalization identity divided by `X̄_n ≠ 0`, for all data:
`𝕃_n = X̄_n⁻¹ (W_n - √n (X̄_n - E X) L)` in `L¹(0, 1)`, `W_n = iqProcL1 μ x n`. -/
theorem lorenzProcL1_eq_of_sampleMean_ne (hint : Integrable id μ) (hμ : ∫ x, x ∂μ ≠ 0)
    {n : ℕ} {x : ℕ → ℝ} (h : sampleMean x n ≠ 0) :
    lorenzProcL1 μ x n = (sampleMean x n)⁻¹ • (iqProcL1 μ x n -
      (√(n : ℝ) * (sampleMean x n - ∫ y, y ∂μ)) • lorenzL1 μ) := by
  have e := lorenzLpOf_of_ne (integrableOn_genLorenz_of_integrable hint)
    (intQuantileFn_cdf_one_ne_zero hint hμ) h
  have h1 := genLorenz_one hint
  rw [genLorenz] at h1
  rw [h1, ← iqProcL1_eq_toLp_intQuantileFn hint] at e
  exact e

/-- The normalization identity in `L¹(0, 1)` for nonnegative data:
`X̄_n 𝕃_n = W_n - √n (X̄_n - E X) L`. -/
theorem sampleMean_smul_lorenzProcL1_eq (hint : Integrable id μ) (hμ : ∫ x, x ∂μ ≠ 0) (n : ℕ)
    {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) :
    sampleMean x n • lorenzProcL1 μ x n =
      iqProcL1 μ x n - (√(n : ℝ) * (sampleMean x n - ∫ y, y ∂μ)) • lorenzL1 μ := by
  have e := sampleMean_smul_lorenzLpOf (integrableOn_genLorenz_of_integrable hint)
    (intQuantileFn_cdf_one_ne_zero hint hμ) n hx
  have h1 := genLorenz_one hint
  rw [genLorenz] at h1
  rw [h1, ← iqProcL1_eq_toLp_intQuantileFn hint] at e
  exact e

/-- The normalization identity for a sample at `ω`, divided by `X̄_n ≠ 0`:
`𝕃_n = X̄_n⁻¹ (W_n - V_n L)`, `V_n = normSum X (E X) n ω = √n (X̄_n - E X)`. -/
theorem lorenzProcL1_of_ne {Ω : Type*} {X : ℕ → Ω → ℝ} (hint : Integrable id μ)
    (hμ : ∫ x, x ∂μ ≠ 0) {n : ℕ} {ω : Ω} (h : sampleMean (fun i => X i ω) n ≠ 0) :
    lorenzProcL1 μ (fun i => X i ω) n = (sampleMean (fun i => X i ω) n)⁻¹ •
      (iqProcL1 μ (fun i => X i ω) n - normSum X (∫ x, x ∂μ) n ω • lorenzL1 μ) := by
  rw [lorenzProcL1_eq_of_sampleMean_ne hint hμ h, sqrt_mul_sampleMean_sub_eq_normSum]

/-- **The normalization identity for the process**: at every `ω` where the observations are
nonnegative, `X̄_n 𝕃_n = W_n - V_n L` in `L¹(0, 1)`, `V_n = normSum X (E X) n ω`, for every
`n`. -/
theorem sampleMean_smul_lorenzProcL1 {Ω : Type*} {X : ℕ → Ω → ℝ} (hint : Integrable id μ)
    (hμ : ∫ x, x ∂μ ≠ 0) (n : ℕ) {ω : Ω} (hpos : ∀ i, 0 ≤ X i ω) :
    sampleMean (fun i => X i ω) n • lorenzProcL1 μ (fun i => X i ω) n =
      iqProcL1 μ (fun i => X i ω) n - normSum X (∫ x, x ∂μ) n ω • lorenzL1 μ := by
  rw [sampleMean_smul_lorenzProcL1_eq hint hμ n hpos, sqrt_mul_sampleMean_sub_eq_normSum]

/-- `x ↦ 𝕃_n` is Borel measurable on `ℕ → ℝ`. -/
theorem measurable_lorenzProcL1_data (hint : Integrable id μ) (hμ : ∫ x, x ∂μ ≠ 0) (n : ℕ) :
    Measurable fun x => lorenzProcL1 μ x n :=
  measurable_lorenzLpOf (integrableOn_genLorenz_of_integrable hint)
    (intQuantileFn_cdf_one_ne_zero hint hμ) n

/-- For a measurable sample, `𝕃_n` is a Borel random element of `L¹(0, 1)`. -/
theorem measurable_lorenzProcL1 {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hint : Integrable id μ) (hμ : ∫ x, x ∂μ ≠ 0) (n : ℕ) :
    Measurable fun ω => lorenzProcL1 μ (fun i => X i ω) n :=
  (measurable_lorenzProcL1_data hint hμ n).comp (measurable_pi_iff.mpr hX)

end Law

/-! ### Samples -/

section Process

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ} {X : ℕ → Ω → ℝ}

/-- Almost sure nonnegativity of `X 0` gives, for identically distributed `X i`, almost surely
`X i ≥ 0` for every `i`. -/
theorem ae_forall_nonneg_of_identDistrib (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hpos : ∀ᵐ ω ∂P, 0 ≤ X 0 ω) : ∀ᵐ ω ∂P, ∀ i, 0 ≤ X i ω :=
  ae_all_iff.mpr fun i => (hid i).symm.ae_snd (p := fun x : ℝ => 0 ≤ x) measurableSet_Ici hpos

/-- For an i.i.d. sample with law `μ`, `X ≥ 0` `μ`-a.s. gives, `P`-a.s., `X i ≥ 0` for every
`i`. -/
theorem ae_forall_nonneg_of_iidSample (hX : IIDSample μ P X) (hpos : ∀ᵐ x ∂μ, 0 ≤ x) :
    ∀ᵐ ω ∂P, ∀ i, 0 ≤ X i ω := by
  refine ae_forall_nonneg_of_identDistrib hX.identDistrib ?_
  rw [← hX.map_eq] at hpos
  exact ae_of_ae_map (hX.measurable 0).aemeasurable hpos

theorem measurable_sampleMean_comp (hX : ∀ i, Measurable (X i)) (n : ℕ) :
    Measurable fun ω => sampleMean (fun i => X i ω) n :=
  (measurable_sampleMean n).comp (measurable_pi_iff.mpr hX)

theorem integrable_zero_of_iidSample (hX : IIDSample μ P X) (hint : Integrable id μ) :
    Integrable (X 0) P := by
  have h : Integrable id (P.map (X 0)) := hX.map_eq ▸ hint
  exact (integrable_map_measure aestronglyMeasurable_id (hX.measurable 0).aemeasurable).mp h

theorem integral_zero_of_iidSample (hX : IIDSample μ P X) : ∫ ω, X 0 ω ∂P = ∫ x, x ∂μ := by
  rw [← hX.map_eq]
  exact (integral_map (hX.measurable 0).aemeasurable aestronglyMeasurable_id).symm

/-- The strong law: `X̄_n → E X` almost surely. -/
theorem ae_tendsto_sampleMean (hX : IIDSample μ P X) (hint : Integrable id μ) :
    ∀ᵐ ω ∂P, Tendsto (fun n => sampleMean (fun i => X i ω) n) atTop (𝓝 (∫ x, x ∂μ)) := by
  filter_upwards [strong_law_ae_real X (integrable_zero_of_iidSample hX hint)
    (fun i j hij => hX.indep.indepFun hij) hX.identDistrib] with ω hω
  rw [← integral_zero_of_iidSample hX]
  refine hω.congr fun n => ?_
  simp only [sampleMean, div_eq_inv_mul]

/-- `X̄_n → E X` in probability. -/
theorem tendstoInMeasure_sampleMean [IsFiniteMeasure P] (hX : IIDSample μ P X)
    (hint : Integrable id μ) :
    TendstoInMeasure P (fun n ω => sampleMean (fun i => X i ω) n) atTop
      (fun _ => ∫ x, x ∂μ) :=
  tendstoInMeasure_of_tendsto_ae
    (fun n => (measurable_sampleMean_comp hX.measurable n).aestronglyMeasurable)
    (ae_tendsto_sampleMean hX hint)

/-- `P(X̄_n = 0) → 0` when `E X ≠ 0`. -/
theorem tendsto_measure_sampleMean_eq_zero [IsFiniteMeasure P] (hX : IIDSample μ P X)
    (hint : Integrable id μ) (hμ : ∫ x, x ∂μ ≠ 0) :
    Tendsto (fun n => P {ω | sampleMean (fun i => X i ω) n = 0}) atTop (𝓝 0) := by
  have h := tendstoInMeasure_iff_norm.mp (tendstoInMeasure_sampleMean hX hint) _
    (norm_pos_iff.mpr hμ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    fun n => measure_mono fun ω hω => ?_
  simp only [mem_ofPred_eq] at hω ⊢
  rw [hω, zero_sub, norm_neg]

end Process

end QuantileProcess.IntegratedQuantile
