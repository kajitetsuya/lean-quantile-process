/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.LorenzL1
import QuantileProcess.IntegratedQuantile.UniformExact
import QuantileProcess.IntegratedQuantile.BootstrapIntegral

/-!
# The Lorenz process in the uniform norm

Let `F` be a cdf with `GL = intQuantileFn F` and Lorenz curve `L = GL/GL(1)`, and let `x` be data
with sample mean `X̄_n`, `GL_n = intQuantileFn (empCdf x n)` and `L̂_n = GL_n/X̄_n`
(`L̂_n(u) = u` when `X̄_n = 0`). All definitions are total and take no proof arguments.

* `empLorenzC x n`, `lorenzFnC F`, `lorenzC μ = lorenzFnC (cdf μ)`: `L̂_n` and `L` as elements of
  `C([0, 1])`.
* `lorenzCOf F x n = √n (L̂_n - L)` and, for a law `μ`, `lorenzProcC μ x n = lorenzCOf (cdf μ) x n`,
  the Lorenz process `𝕃_n` in `C([0, 1])`. It vanishes at `0` for all data
  (`lorenzProcC_apply_zero`) and at `1` when `E X ≠ 0` (`lorenzProcC_apply_one`), so it lies in
  the closed subspace `C₀([0, 1])`. It is a Borel function of the data (`measurable_lorenzCOf`).
* `lorenzProjC F w = w - w(1) L` and `lorenzMapC F w = (w - w(1) L)/GL(1)`, continuous linear on
  `C([0, 1])`. With `W = lim W_n`, `W_n = √n (GL_n - GL)`, and `V = W(1) = lim √n (X̄_n - E X)`,
  the limit is `𝕃 = (W - L V)/E X`.
* `lorenz_uniform_of_tendsto`: if `W_n ⇝ ν_W` in `C([0, 1])`, then `𝕃_n ⇝ ν_W ∘ lorenzMapC⁻¹`
  (no continuity of `Q`, no sign condition).
* `lorenz_uniform_necessity`: for `X ≥ 0`, tightness of `𝕃_n` in `C([0, 1])` forces `E X² < ∞` and
  continuity of `Q` on `(0, 1)`.
* `lorenz_exact_uniform`: for `X ≥ 0` and `0 < E X < ∞`, convergence in distribution of `𝕃_n` in
  `C([0, 1])`, its tightness, and `E X² < ∞` with `Q` continuous on `(0, 1)` are equivalent;
  sufficiency goes through `uniform_exact`.
* `lorenz_exact_uniform_limit`: the limit and its image in `L¹(0, 1)`, which is the `L¹` limit
  (`contToL1_lorenzProcC`: the uniform and the `L¹` processes agree).
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal NNReal

section Deterministic

variable {F : ℝ → ℝ}

/-- `u ↦ u` on `[0, 1]`. -/
noncomputable def unitIdC : C(unitInterval, ℝ) := ⟨fun u => (u : ℝ), continuous_subtype_val⟩

/-- `L̂_n` on `[0, 1]`, with `L̂_n(u) = u` when `X̄_n = 0`. -/
noncomputable def empLorenzC (x : ℕ → ℝ) (n : ℕ) : C(unitInterval, ℝ) :=
  if sampleMean x n = 0 then unitIdC else (sampleMean x n)⁻¹ • empIntQuantileC x n

theorem empLorenzC_apply (x : ℕ → ℝ) (n : ℕ) (u : unitInterval) :
    empLorenzC x n u = empLorenz x n u := by
  unfold empLorenzC empLorenz
  split_ifs
  · rfl
  · simp [div_eq_inv_mul]

theorem measurable_empLorenzC (n : ℕ) : Measurable fun x : ℕ → ℝ => empLorenzC x n := by
  unfold empLorenzC
  exact Measurable.ite (measurableSet_eq_fun (measurable_sampleMean n) measurable_const)
    measurable_const ((measurable_sampleMean n).inv.smul (continuous_empIntQuantileC n).measurable)

/-- `L = GL/GL(1)` on `[0, 1]`, `GL = intQuantileFn F`. -/
noncomputable def lorenzFnC (F : ℝ → ℝ) : C(unitInterval, ℝ) :=
  (intQuantileFn F 1)⁻¹ • intQuantileFnC F

theorem lorenzFnC_apply (hF : IsIntegrableCDF F) (u : unitInterval) :
    lorenzFnC F u = lorenzFn F u := by
  simp only [lorenzFnC, ContinuousMap.smul_apply, intQuantileFnC_apply hF, smul_eq_mul, lorenzFn,
    div_eq_inv_mul]

theorem lorenzFnC_one (hF : IsIntegrableCDF F) (hμ : intQuantileFn F 1 ≠ 0) :
    lorenzFnC F 1 = 1 := by
  rw [lorenzFnC_apply hF, lorenzFn, Set.Icc.coe_one, div_self hμ]

/-- `√n (L̂_n - L)` on `[0, 1]`. -/
noncomputable def lorenzCOf (F : ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ) : C(unitInterval, ℝ) :=
  √(n : ℝ) • (empLorenzC x n - lorenzFnC F)

theorem lorenzCOf_apply (hF : IsIntegrableCDF F) (x : ℕ → ℝ) (n : ℕ) (u : unitInterval) :
    lorenzCOf F x n u = √(n : ℝ) * (empLorenz x n u - lorenzFn F u) := by
  simp only [lorenzCOf, ContinuousMap.smul_apply, ContinuousMap.sub_apply, empLorenzC_apply,
    lorenzFnC_apply hF, smul_eq_mul]

/-- `√n (L̂_n - L)` vanishes at `0`, for every `F` and all data. -/
theorem lorenzCOf_apply_zero (F : ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ) : lorenzCOf F x n 0 = 0 := by
  have h1 : empLorenzC x n 0 = 0 := by
    rw [empLorenzC_apply, empLorenz, Set.Icc.coe_zero]
    split_ifs <;> simp [intQuantileFn]
  have h2 : intQuantileFnC F 0 = 0 := by
    rw [intQuantileFnC]
    split_ifs
    · show intQuantileFn F ((0 : unitInterval) : ℝ) = 0
      simp [intQuantileFn]
    · rfl
  simp [lorenzCOf, lorenzFnC, h1, h2]

/-- `√n (L̂_n - L)` vanishes at `1` when `GL(1) ≠ 0`. -/
theorem lorenzCOf_apply_one (hF : IsIntegrableCDF F) (hμ : intQuantileFn F 1 ≠ 0) (x : ℕ → ℝ)
    (n : ℕ) : lorenzCOf F x n 1 = 0 := by
  rw [lorenzCOf_apply hF, Set.Icc.coe_one, empLorenz, lorenzFn, div_self hμ]
  split_ifs with h
  · simp
  · rw [intQuantileFn_empCdf_one (pos_of_sampleMean_ne_zero h),
      show (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, x i = sampleMean x n from rfl, div_self h, sub_self,
      mul_zero]

/-- `x ↦ √n (L̂_n - L)` is Borel measurable on `ℕ → ℝ`, for every `F`. -/
theorem measurable_lorenzCOf (F : ℝ → ℝ) (n : ℕ) :
    Measurable fun x : ℕ → ℝ => lorenzCOf F x n := by
  have hc : Continuous fun c : C(unitInterval, ℝ) => √(n : ℝ) • (c - lorenzFnC F) := by fun_prop
  exact hc.measurable.comp (measurable_empLorenzC n)

/-- `w ↦ w - w(1) L`. -/
noncomputable def lorenzProjC (F : ℝ → ℝ) : C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ) :=
  ContinuousLinearMap.id ℝ _ - (ContinuousMap.evalCLM ℝ (1 : unitInterval)).smulRight (lorenzFnC F)

theorem lorenzProjC_apply (F : ℝ → ℝ) (w : C(unitInterval, ℝ)) :
    lorenzProjC F w = w - w 1 • lorenzFnC F := rfl

/-- The limit map `w ↦ (w - w(1) L)/GL(1)`. -/
noncomputable def lorenzMapC (F : ℝ → ℝ) : C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ) :=
  (intQuantileFn F 1)⁻¹ • lorenzProjC F

theorem lorenzMapC_apply (F : ℝ → ℝ) (w : C(unitInterval, ℝ)) :
    lorenzMapC F w = (intQuantileFn F 1)⁻¹ • (w - w 1 • lorenzFnC F) := rfl

/-- For `X̄_n ≠ 0`: `√n (L̂_n - L) = X̄_n⁻¹ (√n (GL_n - GL) - √n (X̄_n - GL(1)) L)` in
`C([0, 1])`. -/
theorem lorenzCOf_of_ne (hF : IsIntegrableCDF F) (hμ : intQuantileFn F 1 ≠ 0) {n : ℕ}
    {x : ℕ → ℝ} (h : sampleMean x n ≠ 0) :
    lorenzCOf F x n = (sampleMean x n)⁻¹ • (√(n : ℝ) • (empIntQuantileC x n - intQuantileFnC F) -
      (√(n : ℝ) * (sampleMean x n - intQuantileFn F 1)) • lorenzFnC F) := by
  ext u
  rw [lorenzCOf_apply hF]
  simp only [ContinuousMap.smul_apply, ContinuousMap.sub_apply, empIntQuantileC_apply,
    lorenzFnC_apply hF, intQuantileFnC_apply hF, smul_eq_mul, empLorenz, h, ↓reduceIte, lorenzFn]
  field_simp
  ring

/-- For nonnegative data: `√n (GL_n - GL) = X̄_n √n (L̂_n - L) + √n (X̄_n - GL(1)) L` in
`C([0, 1])`. -/
theorem sqrt_smul_empIntQuantileC_sub_eq (hF : IsIntegrableCDF F) (hμ : intQuantileFn F 1 ≠ 0)
    (n : ℕ) {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) :
    √(n : ℝ) • (empIntQuantileC x n - intQuantileFnC F) = sampleMean x n • lorenzCOf F x n +
      (√(n : ℝ) * (sampleMean x n - intQuantileFn F 1)) • lorenzFnC F := by
  ext u
  have h := lorenz_identity (F := F) hx hμ n u.2.1 u.2.2
  simp only [ContinuousMap.smul_apply, ContinuousMap.sub_apply, ContinuousMap.add_apply,
    empIntQuantileC_apply, intQuantileFnC_apply hF, lorenzFnC_apply hF, lorenzCOf_apply hF,
    smul_eq_mul]
  linarith

end Deterministic

/-! ### The law versions -/

section Law

variable {μ : Measure ℝ}

/-- The Lorenz curve `L` of the law `μ` on `[0, 1]`. -/
noncomputable def lorenzC (μ : Measure ℝ) : C(unitInterval, ℝ) := lorenzFnC (cdf μ)

/-- The Lorenz process `𝕃_n = √n (L̂_n - L)` of the data `x` in `C([0, 1])`, `L` the Lorenz
curve of `μ`. -/
noncomputable def lorenzProcC (μ : Measure ℝ) (x : ℕ → ℝ) (n : ℕ) : C(unitInterval, ℝ) :=
  lorenzCOf (cdf μ) x n

/-- `𝕃_n(0) = 0`, for every law and all data. -/
theorem lorenzProcC_apply_zero (μ : Measure ℝ) (x : ℕ → ℝ) (n : ℕ) : lorenzProcC μ x n 0 = 0 :=
  lorenzCOf_apply_zero _ x n

/-- `𝕃_n` is a Borel function of the data. -/
theorem measurable_lorenzProcC_data (μ : Measure ℝ) (n : ℕ) :
    Measurable fun x : ℕ → ℝ => lorenzProcC μ x n :=
  measurable_lorenzCOf _ n

/-- For a measurable sample, `𝕃_n` is a Borel random element of `C([0, 1])`. -/
theorem measurable_lorenzProcC {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (n : ℕ) :
    Measurable fun ω => lorenzProcC μ (fun i => X i ω) n :=
  (measurable_lorenzProcC_data μ n).comp (measurable_pi_iff.mpr hX)

variable [IsProbabilityMeasure μ]

theorem intQuantileFn_cdf_one (hint : Integrable id μ) :
    intQuantileFn (cdf μ) 1 = ∫ x, x ∂μ := genLorenz_one hint

theorem lorenzProcC_apply (hint : Integrable id μ) (x : ℕ → ℝ) (n : ℕ) (u : unitInterval) :
    lorenzProcC μ x n u = lorenzProc μ x n u :=
  lorenzCOf_apply (isIntegrableCDF_cdf hint) x n u

/-- `𝕃_n(1) = 0` when `E X ≠ 0`. -/
theorem lorenzProcC_apply_one (hint : Integrable id μ) (hμ : ∫ x, x ∂μ ≠ 0) (x : ℕ → ℝ)
    (n : ℕ) : lorenzProcC μ x n 1 = 0 :=
  lorenzCOf_apply_one (isIntegrableCDF_cdf hint) (intQuantileFn_cdf_one_ne_zero hint hμ) x n

/-- The limit map for the law `μ`: `w ↦ (w - w(1) L)/E X`. -/
theorem lorenzMapC_cdf_apply (hint : Integrable id μ) (w : C(unitInterval, ℝ)) :
    lorenzMapC (cdf μ) w = (∫ x, x ∂μ)⁻¹ • (w - w 1 • lorenzC μ) := by
  rw [lorenzMapC_apply, intQuantileFn_cdf_one hint]
  rfl

/-- The identity for the process: if `X̄_n ≠ 0`, `𝕃_n = X̄_n⁻¹ (W_n - W_n(1) L)`, with
`W_n = iqProcC μ x n`. -/
theorem lorenzProcC_of_ne (hint : Integrable id μ) (hμ : ∫ x, x ∂μ ≠ 0) {n : ℕ} {x : ℕ → ℝ}
    (h : sampleMean x n ≠ 0) :
    lorenzProcC μ x n = (sampleMean x n)⁻¹ • lorenzProjC (cdf μ) (iqProcC μ x n) := by
  rw [lorenzProcC, lorenzCOf_of_ne (isIntegrableCDF_cdf hint)
    (intQuantileFn_cdf_one_ne_zero hint hμ) h, lorenzProjC_apply, iqProcC_one hint,
    intQuantileFn_cdf_one hint, sqrt_mul_sampleMean_sub]
  rfl

/-- The uniform and the `L¹` Lorenz processes agree: `contToL1 𝕃_n = 𝕃_n` in `L¹(0, 1)`. -/
theorem contToL1_lorenzProcC (hint : Integrable id μ) (x : ℕ → ℝ) (n : ℕ) :
    contToL1 (lorenzProcC μ x n) = lorenzProcL1 μ x n := by
  refine Lp.ext ?_
  filter_upwards [contToL1_ae_eq (lorenzProcC μ x n), coeFn_lorenzProcL1 hint x n,
    ae_restrict_mem measurableSet_Ioo] with u h1 h2 hu
  rw [h1, h2, lorenzProcC_apply hint, projIcc_of_mem _ ⟨hu.1.le, hu.2.le⟩]

end Law

/-! ### The process -/

section Process

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} {X : ℕ → Ω → ℝ}

/-- **Uniform sufficiency from the convergence of the integrated quantile process**, with no
continuity of `Q` and no sign condition: if `E|X| < ∞`, `E X ≠ 0` and `W_n ⇝ ν_W` in `C([0, 1])`,
then `𝕃_n ⇝ ν_W ∘ lorenzMapC⁻¹`, the law of `(W - W(1) L)/E X`. -/
theorem lorenz_uniform_of_tendsto (hX : IIDSample μ P X) (hint : Integrable id μ)
    (hμ : ∫ x, x ∂μ ≠ 0) {νW : Measure C(unitInterval, ℝ)} [IsProbabilityMeasure νW]
    (hconv : TendstoInDistribution (fun n ω => iqProcC μ (fun i => X i ω) n) atTop id
      (fun _ => P) νW) :
    TendstoInDistribution (fun n ω => lorenzProcC μ (fun i => X i ω) n) atTop id (fun _ => P)
      (νW.map (lorenzMapC (cdf μ))) := by
  have := hX.isProbabilityMeasure
  set m := ∫ x, x ∂μ with hmdef
  set M := lorenzMapC (cdf μ) with hMdef
  have hT : TendstoInDistribution (fun n ω => M (iqProcC μ (fun i => X i ω) n)) atTop id
      (fun _ => P) (νW.map M) :=
    tendstoInDistribution_id_of rfl (hconv.continuous_comp M.continuous)
  have hYae : ∀ᵐ ω ∂P, Tendsto (fun n => m * (sampleMean (fun i => X i ω) n)⁻¹) atTop
      (𝓝 1) := by
    filter_upwards [ae_tendsto_sampleMean hX hint] with ω hω
    have := (hω.inv₀ hμ).const_mul m
    rwa [mul_inv_cancel₀ hμ] at this
  have hYm : ∀ n, Measurable fun ω => m * (sampleMean (fun i => X i ω) n)⁻¹ := fun n =>
    measurable_const.mul (measurable_sampleMean_comp hX.measurable n).inv
  have hY : TendstoInMeasure P (fun n ω => m * (sampleMean (fun i => X i ω) n)⁻¹) atTop
      (fun _ => 1) :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hYm n).aestronglyMeasurable) hYae
  have hYT := hT.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : C(unitInterval, ℝ) × ℝ => p.2 • p.1) (continuous_snd.smul continuous_fst) hY
    (fun n => (hYm n).aemeasurable)
  have hYT' : TendstoInDistribution (fun n ω => (m * (sampleMean (fun i => X i ω) n)⁻¹) •
      M (iqProcC μ (fun i => X i ω) n)) atTop id (fun _ => P) (νW.map M) :=
    hYT.congr (fun _ => ae_of_all _ fun _ => rfl) (ae_of_all _ fun f => by simp)
  refine tendstoInDistribution_of_sub_tendstoInMeasure hYT' ?_ fun n =>
    (measurable_lorenzProcC hX.measurable n).aemeasurable
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_measure_sampleMean_eq_zero hX hint hμ) (fun _ => bot_le)
    fun n => measure_mono fun ω hω => ?_
  simp only [mem_ofPred_eq, sub_zero] at hω ⊢
  by_contra hne
  have e : (m * (sampleMean (fun i => X i ω) n)⁻¹) • M (iqProcC μ (fun i => X i ω) n) =
      lorenzProcC μ (fun i => X i ω) n := by
    change (m * (sampleMean (fun i => X i ω) n)⁻¹) • ((intQuantileFn (cdf μ) 1)⁻¹ •
      lorenzProjC (cdf μ) (iqProcC μ (fun i => X i ω) n)) = _
    rw [lorenzProcC_of_ne hint hμ hne, smul_smul, intQuantileFn_cdf_one hint]
    congr 1
    field_simp
    exact div_self hμ
  rw [e, sub_self, norm_zero] at hω
  linarith

omit [IsProbabilityMeasure P] in
/-- Tightness of `a_n f_n + b_n g` from tightness of the real sequences `a_n`, `b_n` and of
`f_n`. -/
theorem isTightMeasureSet_smul_add [IsFiniteMeasure P] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {a b : ℕ → Ω → ℝ} {f : ℕ → Ω → E} (g : E) (ham : ∀ n, Measurable (a n))
    (hfm : ∀ n, Measurable (f n)) (hbm : ∀ n, Measurable (b n))
    (ha : IsTightMeasureSet (range fun n => P.map (a n)))
    (hf : IsTightMeasureSet (range fun n => P.map (f n)))
    (hb : IsTightMeasureSet (range fun n => P.map (b n))) :
    IsTightMeasureSet (range fun n => P.map fun ω => a n ω • f n ω + b n ω • g) := by
  have hm : ∀ n, Measurable fun ω => a n ω • f n ω + b n ω • g := fun n =>
    ((ham n).smul (hfm n)).add ((hbm n).smul_const g)
  rw [isTightMeasureSet_range_map_iff hm]
  intro ε hε
  obtain ⟨Ma, hMa⟩ := exists_bound_of_isTightMeasureSet ham ha (ε / 3) (by positivity)
  obtain ⟨K, hK, hKf⟩ := (isTightMeasureSet_range_map_iff hfm).mp hf (ε / 3) (by positivity)
  obtain ⟨Mb, hMb⟩ := exists_bound_of_isTightMeasureSet hbm hb (ε / 3) (by positivity)
  set Ia := Icc (-max Ma 0) (max Ma 0)
  set Ib := Icc (-max Mb 0) (max Mb 0)
  have hc : Continuous fun p : ℝ × E × ℝ => p.1 • p.2.1 + p.2.2 • g :=
    (continuous_fst.smul (continuous_fst.comp continuous_snd)).add
      ((continuous_snd.comp continuous_snd).smul continuous_const)
  refine ⟨(fun p : ℝ × E × ℝ => p.1 • p.2.1 + p.2.2 • g) '' (Ia ×ˢ K ×ˢ Ib),
    (isCompact_Icc.prod (hK.prod isCompact_Icc)).image hc, fun n => ?_⟩
  have hsub : {ω | a n ω • f n ω + b n ω • g ∉
      (fun p : ℝ × E × ℝ => p.1 • p.2.1 + p.2.2 • g) '' (Ia ×ˢ K ×ˢ Ib)} ⊆
      ({ω | Ma < |a n ω|} ∪ {ω | f n ω ∉ K}) ∪ {ω | Mb < |b n ω|} := by
    intro ω hω
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_not] at hcon
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
    refine hω ⟨(a n ω, f n ω, b n ω), ⟨?_, h2, ?_⟩, rfl⟩
    · exact abs_le.mp (h1.trans (le_max_left _ _))
    · exact abs_le.mp (h3.trans (le_max_left _ _))
  calc _ ≤ P.real (({ω | Ma < |a n ω|} ∪ {ω | f n ω ∉ K}) ∪ {ω | Mb < |b n ω|}) :=
        measureReal_mono hsub
    _ ≤ P.real ({ω | Ma < |a n ω|} ∪ {ω | f n ω ∉ K}) + P.real {ω | Mb < |b n ω|} :=
        measureReal_union_le _ _
    _ ≤ (P.real {ω | Ma < |a n ω|} + P.real {ω | f n ω ∉ K}) + P.real {ω | Mb < |b n ω|} :=
        add_le_add (measureReal_union_le _ _) le_rfl
    _ ≤ (ε / 3 + ε / 3) + ε / 3 := add_le_add (add_le_add (hMa n) (hKf n)) (hMb n)
    _ = ε := by ring

omit [IsProbabilityMeasure P] in
/-- For an i.i.d. sample with law `μ`, `E X² < ∞` under `μ` gives `X 0 ∈ L²(P)`. -/
theorem memLp_two_zero_of_iidSample (hX : IIDSample μ P X) (h2 : MemLp id 2 μ) :
    MemLp (X 0) 2 P := by
  have h : MemLp id 2 (P.map (X 0)) := by rw [hX.map_eq]; exact h2
  exact (memLp_map_measure_iff aestronglyMeasurable_id (hX.measurable 0).aemeasurable).mp h

/-- Under `E X² < ∞`, `V_n = √n (X̄_n - E X)` is tight (classical central limit theorem). -/
theorem isTightMeasureSet_normSum_of_memLp (hX : IIDSample μ P X) (h2 : MemLp id 2 μ) :
    IsTightMeasureSet (range fun n => P.map (normSum X (∫ x, x ∂μ) n)) := by
  have hX2 := memLp_two_zero_of_iidSample hX h2
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (P' := gaussianReal 0 Var[X 0; P].toNNReal) (Y := id) HasLaw.id hX2 hX.indep hX.identDistrib
  have e : (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, X k ω - n * P[X 0])) =
      normSum X (∫ x, x ∂μ) := by
    funext n ω
    rw [normSum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      integral_zero_of_iidSample hX]
  rw [e] at hclt
  exact isTightMeasureSet_range_map_of_tendstoInDistribution
    (measurable_normSum hX.measurable _) hclt

/-- **Uniform necessity**: for `X ≥ 0` `μ`-almost surely with `0 < E X < ∞`, if `𝕃_n` is tight in
`C([0, 1])`, then `E X² < ∞` and `Q` is continuous on `(0, 1)`. Through `contToL1`, `𝕃_n` is tight
in `L¹(0, 1)`, so `E X² < ∞` (`lorenz_exact_integral`); then `W_n = X̄_n 𝕃_n + V_n L` is tight in
`C([0, 1])` and `quantile_necessity` applies. -/
theorem lorenz_uniform_necessity (hX : IIDSample μ P X) (hpos : ∀ᵐ x ∂μ, 0 ≤ x)
    (hint : Integrable id μ) (hμ : 0 < ∫ x, x ∂μ)
    (h : IsTightMeasureSet (range fun n => P.map fun ω => lorenzProcC μ (fun i => X i ω) n)) :
    MemLp id 2 μ ∧ ContinuousOn (quantileFn (cdf μ)) (Ioo 0 1) := by
  have := hX.isProbabilityMeasure
  have hm : ∀ n, Measurable fun ω => lorenzProcC μ (fun i => X i ω) n :=
    measurable_lorenzProcC hX.measurable
  have hL1 : IsTightMeasureSet
      (range fun n => P.map fun ω => lorenzProcL1 μ (fun i => X i ω) n) := by
    have h' := IsTightMeasureSet.range_map_comp hm h contToL1.continuous
    simpa only [contToL1_lorenzProcC hint] using h'
  have h2 : MemLp id 2 μ := ((lorenz_exact_integral hX hpos hint hμ).out 3 1).mp hL1
  have hX₀ := integrable_zero_of_iidSample hX hint
  have hW : IsTightMeasureSet
      (range fun n => P.map fun ω => iqProcC μ (fun i => X i ω) n) := by
    have h' := isTightMeasureSet_smul_add (lorenzC μ)
      (fun n => measurable_sampleMean_comp hX.measurable n) hm
      (measurable_normSum hX.measurable _) (isTightMeasureSet_sampleMean hX hint) h
      (isTightMeasureSet_normSum_of_memLp hX h2)
    refine isTightMeasureSet_range_map_congr_ae h' fun n => ?_
    filter_upwards [ae_forall_nonneg_of_iidSample hX hpos] with ω hω
    have e := sqrt_smul_empIntQuantileC_sub_eq (isIntegrableCDF_cdf hint)
      (intQuantileFn_cdf_one_ne_zero hint hμ.ne') n (x := fun i => X i ω) hω
    rw [intQuantileFn_cdf_one hint, sqrt_mul_sampleMean_sub_eq_normSum] at e
    exact e.symm
  exact ⟨h2, (quantile_necessity hX hX₀ hW).1⟩

/-- **Exactness of the Lorenz process in the uniform norm.** For an i.i.d. sample with law `μ`,
`X ≥ 0` `μ`-almost surely and `0 < E X < ∞`, the following are equivalent: (i) `𝕃_n` converges in
distribution in `C([0, 1])`; (ii) `𝕃_n` is tight in `C([0, 1])`; (iii) `E X² < ∞` and `Q` is
continuous on `(0, 1)`. Every `𝕃_n` vanishes at both endpoints (`lorenzProcC_apply_zero`,
`lorenzProcC_apply_one`), so this is the statement in `C₀([0, 1])`. The limit is
`ν_W ∘ lorenzMapC⁻¹` (`lorenz_uniform_of_tendsto`, `lorenz_exact_uniform_limit`). -/
theorem lorenz_exact_uniform
    (hX : IIDSample μ P X) (hpos : ∀ᵐ x ∂μ, 0 ≤ x) (hint : Integrable id μ)
    (hμ : 0 < ∫ x, x ∂μ) :
    List.TFAE
      [∃ ν : Measure C(unitInterval, ℝ), ∃ _ : IsProbabilityMeasure ν,
          TendstoInDistribution (fun n ω => lorenzProcC μ (fun i => X i ω) n) atTop id
            (fun _ => P) ν,
        IsTightMeasureSet (range fun n => P.map fun ω => lorenzProcC μ (fun i => X i ω) n),
        MemLp id 2 μ ∧ ContinuousOn (quantileFn (cdf μ)) (Ioo 0 1)] := by
  have hm : ∀ n, Measurable fun ω => lorenzProcC μ (fun i => X i ω) n :=
    measurable_lorenzProcC hX.measurable
  tfae_have 1 → 2 := by
    rintro ⟨ν, _, hconv⟩
    exact isTightMeasureSet_range_map_of_tendstoInDistribution hm hconv
  tfae_have 2 → 3 := lorenz_uniform_necessity hX hpos hint hμ
  tfae_have 3 → 1 := by
    rintro ⟨h2, hQ⟩
    obtain ⟨νW, _, hconv⟩ := ((uniform_exact hX
      (integrable_zero_of_iidSample hX hint)).out 3 1).mp
      (And.intro (memLp_two_zero_of_iidSample hX h2) hQ)
    exact ⟨_, inferInstance, lorenz_uniform_of_tendsto hX hint hμ.ne' hconv⟩
  tfae_finish

/-- **The limit in the uniform norm**: under `E X² < ∞`, `E X ≠ 0` and continuity of `Q` on `(0, 1)`
(no sign condition), with `ν_W` the centered Gaussian limit of `W_n` (the law of `W = -Z ∘ Q`,
`quantile_clt`), `𝕃_n` converges in distribution in `C([0, 1])` to the centered Gaussian law of
`(W - W(1) L)/E X` (`lorenzMapC`, which vanishes at `1`); its image in `L¹(0, 1)` is the `L¹` limit
(`IsLorenzLawL1`, covariance `E[Λ(ℓ_X) Λ'(ℓ_X)]`). -/
theorem lorenz_exact_uniform_limit
 (hX : IIDSample μ P X) (hint : Integrable id μ)
    (hμ : ∫ x, x ∂μ ≠ 0) (h2 : MemLp id 2 μ) (hQ : ContinuousOn (quantileFn (cdf μ)) (Ioo 0 1)) :
    ∃ νW : Measure C(unitInterval, ℝ), ∃ _ : IsGaussian νW,
      TendstoInDistribution (fun n ω => iqProcC μ (fun i => X i ω) n) atTop id (fun _ => P) νW ∧
      IsGaussian (νW.map (lorenzMapC (cdf μ))) ∧
      (∀ u : unitInterval, ∫ g, g u ∂(νW.map (lorenzMapC (cdf μ))) = 0) ∧
      TendstoInDistribution (fun n ω => lorenzProcC μ (fun i => X i ω) n) atTop id (fun _ => P)
        (νW.map (lorenzMapC (cdf μ))) ∧
      IsLorenzLawL1 μ ((νW.map (lorenzMapC (cdf μ))).map contToL1) := by
  have := hX.isProbabilityMeasure
  obtain ⟨νZ, hGZ, -, -, -, hqc, hGV, hcV, -⟩ := quantile_clt hX
    (integrable_zero_of_iidSample hX hint) (memLp_two_zero_of_iidSample hX h2) hQ
  set νW := νZ.map (negComp (extQuantileC (cdf μ))) with hνW
  have hW : TendstoInDistribution (fun n ω => iqProcC μ (fun i => X i ω) n) atTop id
      (fun _ => P) νW :=
    tendstoInDistribution_id_of hνW.symm hqc
  set M := lorenzMapC (cdf μ) with hM
  have hL := lorenz_uniform_of_tendsto hX hint hμ hW
  refine ⟨νW, hGV, hW, inferInstance, fun u => ?_, hL, ?_⟩
  · have hi : ∀ v : unitInterval, Integrable (fun g : C(unitInterval, ℝ) => g v) νW := fun v =>
      (IsGaussian.memLp_dual νW (ContinuousMap.evalCLM ℝ v) 2 (by norm_num)).integrable
        one_le_two
    rw [integral_map M.continuous.measurable.aemeasurable
      (continuous_eval_const u).aestronglyMeasurable]
    simp only [hM, lorenzMapC_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
      smul_eq_mul]
    rw [integral_const_mul, integral_sub (hi u) ((hi 1).mul_const _), integral_mul_const,
      hcV u, hcV 1]
    simp
  · have hc : TendstoInDistribution (fun n ω => contToL1 (lorenzProcC μ (fun i => X i ω) n))
        atTop id (fun _ => P) ((νW.map M).map contToL1) :=
      tendstoInDistribution_id_of rfl (hL.continuous_comp contToL1.continuous)
    have h1 : TendstoInDistribution (fun n ω => lorenzProcL1 μ (fun i => X i ω) n) atTop id
        (fun _ => P) ((νW.map M).map contToL1) :=
      hc.congr (fun n => ae_of_all _ fun ω => contToL1_lorenzProcC hint _ n)
        (ae_of_all _ fun _ => rfl)
    exact (lorenz_limit_l1 hX hμ h2).2 _ inferInstance h1

end Process

end QuantileProcess.IntegratedQuantile
