/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.UniformExact
import QuantileProcess.IntegratedQuantile.TailsLimitKernel

/-!
# The uniform quantile limit: covariance through `X ∧ Q(u)`, and `ℚ_n` in `A(0, 1)`

* **The covariance**: under the conditions of `uniform_exact`, every limit law `ν'` of
  `W_n = J_u𝓠_n` in `C([0, 1])` is centered Gaussian, `W(0) = 0` almost surely, and
  `Cov(W(u), W(v)) = Cov(X ∧ Q(u), X ∧ Q(v))` for `u, v ∈ (0, 1]`, with `X ∧ ∞ = X`
  (`uniform_exact_cov`). Here `X ∧ Q(u)` is `minQ F X u`: `min X (Q(u))` for `u < 1` and `X` at
  `u = 1`. At `u = 1` this is the convention `X ∧ ∞ = X` when `β_F = ∞`; when `β_F < ∞`,
  `X ∧ β_F = X` almost surely, so `minQ` is `X ∧ Q(1)` almost surely for either convention
  `Q(1) = β_F` or `Q(1) = ∞`. For `u, v ∈ (0, 1)` this covariance is `limKernel`, the kernel `κ`
  of the integral norms. `quantile_clt` states the covariance through the index functions
  `h_{Q(u)}(X)`, which differ from `X ∧ Q(u)` by constants on the support
  (`hIdx_extQuantile_eq_minQ`).
* **`ℚ_n` in `A(0, 1)`**: the quantile process `ℚ_n = √n (Q_n - Q)` is an element of
  `L¹(0, 1)` (`quantProcL1`, under `E|X_1| < ∞`) with primitive `J_0 ℚ_n = W_n`
  (`primL1_quantProcL1`). Since `A(0, 1)` is represented by primitives, with
  `‖ℚ_n‖_A = ‖J_0 ℚ_n‖_∞`, the statements "`ℚ_n` converges in distribution, resp. is tight, in
  `A(0, 1)`" are those for `primL1 ∘ ℚ_n` in `C([0, 1])`: `uniform_exact_quantProcL1` (the
  equivalences of `uniform_exact` for `ℚ_n` in `A(0, 1)`) and `uniform_exact_limit_cov`
  (`ℚ_n ⇝ J_0^{-1} W` in `A(0, 1)`, with the covariance above).

Sufficiency and the identification of the limit go through `quantile_clt`, exactly as in
`uniform_exact`, `uniform_exact_limit`.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

/-! ### `X ∧ Q(u)` with `X ∧ ∞ = X` -/

/-- `x ∧ Q(u)`, with `x ∧ Q(1) = x` (the convention `X ∧ ∞ = X`). -/
noncomputable def minQ (F : ℝ → ℝ) (x u : ℝ) : ℝ := if u < 1 then min x (quantileFn F u) else x

/-- On the support, `h_{Q(u)}(x) = x ∧ Q(u) - c_u` for `u ∈ (0, 1]`. -/
theorem hIdx_extQuantile_eq_minQ (F : ℝ → ℝ) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    ∃ c : ℝ, ∀ x : ℝ, InSupport F x → hIdx (extQuantile F u) x = minQ F x u - c := by
  rcases lt_or_eq_of_le hu.2 with h1 | h1
  · refine ⟨if quantileFn F u < 0 then quantileFn F u else 0, fun x _ => ?_⟩
    rw [extQuantile_of_mem ⟨hu.1, h1⟩, hIdx_coe, minQ, ite_eq_left h1]
  · subst h1
    refine ⟨(min (upperEnd F) 0).toReal, fun x hx => ?_⟩
    rw [extQuantile_one, hIdx_eq_sub_of_coe_le hx.2, minQ, ite_eq_right (lt_irrefl 1)]

theorem abs_min_le_abs_add_abs (a b : ℝ) : |min a b| ≤ |a| + |b| := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    linarith [abs_nonneg b]
  · rw [min_eq_right h]
    linarith [abs_nonneg a]

theorem integrable_minQ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → ℝ} (hm : Measurable X₀) (hX₀ : Integrable X₀ P)
    (F : ℝ → ℝ) (u : ℝ) : Integrable (fun ω => minQ F (X₀ ω) u) P := by
  unfold minQ
  split_ifs
  · refine Integrable.mono' (hX₀.abs.add (integrable_const |quantileFn F u|))
      (hm.min measurable_const).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact abs_min_le_abs_add_abs _ _
  · exact hX₀

theorem covariance_congr_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y Y' Z Z' : Ω → ℝ} (hY : Y =ᵐ[P] Y') (hZ : Z =ᵐ[P] Z') :
    cov[Y, Z; P] = cov[Y', Z'; P] := by
  have e1 : ∫ ω, Y ω ∂P = ∫ ω, Y' ω ∂P := integral_congr_ae hY
  have e2 : ∫ ω, Z ω ∂P = ∫ ω, Z' ω ∂P := integral_congr_ae hZ
  simp only [covariance, e1, e2]
  refine integral_congr_ae ?_
  filter_upwards [hY, hZ] with ω h1 h2
  rw [h1, h2]

/-! ### `W(0) = 0` -/

/-- A limit in distribution of processes in `C([0, 1])` vanishing at `0` vanishes at `0`
almost surely (portmanteau, closed set `{g | g 0 = 0}`). -/
theorem ae_eval_zero_of_tendstoInDistribution {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → C(unitInterval, ℝ)}
    (hY0 : ∀ n ω, Y n ω 0 = 0) {ν' : Measure C(unitInterval, ℝ)} [IsProbabilityMeasure ν']
    (h : TendstoInDistribution Y atTop id (fun _ => P) ν') : ∀ᵐ g ∂ν', g 0 = 0 := by
  set F : Set C(unitInterval, ℝ) := {g | g 0 = 0} with hFdef
  have hF : IsClosed F := isClosed_eq (continuous_eval_const 0) continuous_const
  have hl := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hF
  have hn : ∀ n, (P.map (Y n)) F = 1 := fun n => by
    rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) hF.measurableSet]
    have : Y n ⁻¹' F = univ := by
      ext ω
      simp [hFdef, hY0 n ω]
    rw [this, measure_univ]
  simp only [ProbabilityMeasure.coe_mk, hn, Measure.map_id, limsup_const] at hl
  have h1 : ν' F = 1 := le_antisymm prob_le_one hl
  rw [ae_iff]
  exact (prob_compl_eq_zero_iff hF.measurableSet).mpr h1

theorem iqProcC_zero (μ : Measure ℝ) (x : ℕ → ℝ) (n : ℕ) : iqProcC μ x n 0 = 0 := by
  simp [iqProcC, intQuantileFnC, intQuantileFn]
  split_ifs <;> simp

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} {X : ℕ → Ω → ℝ}

/-! ### The covariance of the uniform limit -/

/-- **The covariance of the uniform limit.** Under `E|X_1| < ∞`, `E X_1² < ∞` and continuity of `Q`
on `(0, 1)`, every limit law `ν'` of `W_n = J_u𝓠_n` in `C([0, 1])` is centered Gaussian, `W(0) = 0`
almost surely, and `Cov(W(u), W(v)) = Cov(X ∧ Q(u), X ∧ Q(v))` for `u, v ∈ (0, 1]`, with `X ∧ ∞ = X`
(`minQ`); for `u, v ∈ (0, 1)` this is `κ(u, v)` (`limKernel`). -/
theorem uniform_exact_cov
    (hX : IIDSample μ P X) (hX₀ : Integrable (X 0) P) (hX2 : MemLp (X 0) 2 P)
    (hQ : ContinuousOn (quantileFn (cdf μ)) (Ioo 0 1))
    {ν' : Measure C(unitInterval, ℝ)} [IsProbabilityMeasure ν']
    (h : TendstoInDistribution (fun n ω => iqProcC μ (fun i => X i ω) n) atTop id
      (fun _ => P) ν') :
    IsGaussian ν' ∧ (∀ u : unitInterval, ∫ g, g u ∂ν' = 0) ∧ (∀ᵐ g ∂ν', g 0 = 0) ∧
      (∀ u v : unitInterval, 0 < (u : ℝ) → 0 < (v : ℝ) →
        cov[fun g => g u, fun g => g v; ν'] =
          cov[fun ω => minQ (cdf μ) (X 0 ω) u, fun ω => minQ (cdf μ) (X 0 ω) v; P]) ∧
      ∀ u v : unitInterval, (u : ℝ) ∈ Ioo (0 : ℝ) 1 → (v : ℝ) ∈ Ioo (0 : ℝ) 1 →
        cov[fun g => g u, fun g => g v; ν'] = limKernel μ u v := by
  have := hX.isProbabilityMeasure
  have hμ : Integrable id μ := by
    rw [← hX.map_eq]
    exact (integrable_map_measure aestronglyMeasurable_id (hX.measurable 0).aemeasurable).mpr hX₀
  set F := cdf μ with hFdef
  have hzero := ae_eval_zero_of_tendstoInDistribution
    (fun n ω => iqProcC_zero μ (fun i => X i ω) n) h
  obtain ⟨ν, hG, -, -, -, hconv, hGV, hmeanV, hcovV⟩ := quantile_clt hX hX₀ hX2 hQ
  have e : ν' = ν.map (negComp (extQuantileC (cdf μ))) := by
    have e := tendsto_nhds_unique h.tendsto hconv.tendsto
    have e' := congrArg Subtype.val e
    simpa [Measure.map_id] using e'
  have hcov : ∀ u v : unitInterval, 0 < (u : ℝ) → 0 < (v : ℝ) →
      cov[fun g => g u, fun g => g v; ν'] =
        cov[fun ω => minQ F (X 0 ω) u, fun ω => minQ F (X 0 ω) v; P] := by
    intro u v hu hv
    have h1 : cov[fun g => g u, fun g => g v; ν'] = ∫ g, g u * g v ∂ν' := by
      rw [e]
      simp only [covariance, hmeanV, sub_zero]
    rw [h1, e, hcovV u v]
    obtain ⟨cu, hcu⟩ := hIdx_extQuantile_eq_minQ F ⟨hu, u.2.2⟩
    obtain ⟨cv, hcv⟩ := hIdx_extQuantile_eq_minQ F ⟨hv, v.2.2⟩
    have hsupp : ∀ᵐ ω ∂P, InSupport F (X 0 ω) :=
      (ae_all_inSupport hX hμ).mono fun ω hω => hω 0
    have hau : (fun ω => hIdx (extQuantile F u) (X 0 ω)) =ᵐ[P]
        fun ω => minQ F (X 0 ω) u - cu := hsupp.mono fun ω hω => hcu _ hω
    have hav : (fun ω => hIdx (extQuantile F v) (X 0 ω)) =ᵐ[P]
        fun ω => minQ F (X 0 ω) v - cv := hsupp.mono fun ω hω => hcv _ hω
    rw [covariance_congr_of_ae hau hav,
      covariance_sub_const_left (integrable_minQ (hX.measurable 0) hX₀ F u),
      covariance_sub_const_right (integrable_minQ (hX.measurable 0) hX₀ F v)]
  refine ⟨e ▸ hGV, fun u => by rw [e]; exact hmeanV u, hzero, hcov, fun u v hu hv => ?_⟩
  rw [hcov u v hu.1 hv.1]
  have hk := covariance_map_fun (μ := P) (Z := X 0)
    (X := fun y => min y (quantileFn (cdf μ) u)) (Y := fun y => min y (quantileFn (cdf μ) v))
    (measurable_id.min measurable_const).aestronglyMeasurable
    (measurable_id.min measurable_const).aestronglyMeasurable (hX.measurable 0).aemeasurable
  rw [hX.map_eq] at hk
  rw [limKernel, hk]
  simp only [minQ, ite_eq_left hu.2, ite_eq_left hv.2, hFdef]

/-! ### The quantile process `ℚ_n` in `L¹(0, 1)` and `A(0, 1)` -/

omit [IsProbabilityMeasure P] in
theorem memLp_quantProc (hF : IsIntegrableCDF (cdf μ)) (x : ℕ → ℝ) (n : ℕ) :
    MemLp (quantProc μ x n) 1 unifP := by
  rw [memLp_one_iff_integrable]
  have h : IntegrableOn (fun u => √(n : ℝ) * (empQuantile x n u - quantile μ u)) (Ioo 0 1) :=
    (((integrableOn_quantile_empCdf x n).mono_set Ioo_subset_Ioc_self).sub hF.2).const_mul _
  refine h.congr_fun (fun u hu => ?_) measurableSet_Ioo
  simp [quantProc, hu]

open Classical in
/-- The quantile process `ℚ_n = √n (Q_n - Q)` as an element of `L¹(0, 1)` (when `Q ∈ L¹(0, 1)`,
in particular under `E|X_1| < ∞`; `0` otherwise). -/
noncomputable def quantProcL1 (μ : Measure ℝ) (x : ℕ → ℝ) (n : ℕ) : Lp ℝ 1 unifP :=
  if h : MemLp (quantProc μ x n) 1 unifP then h.toLp _ else 0

omit [IsProbabilityMeasure P] in
/-- `J_0 ℚ_n = W_n`: the primitive of the quantile process is the integrated quantile process. -/
theorem primL1_quantProcL1 (hF : IsIntegrableCDF (cdf μ)) (x : ℕ → ℝ) (n : ℕ) :
    primL1 (quantProcL1 μ x n) = iqProcC μ x n := by
  ext u
  rw [primL1_apply, quantProcL1, dite_eq_left (memLp_quantProc hF x n)]
  have hcoe := (memLp_quantProc hF x n).coeFn_toLp
  have hsub : Ioo 0 (u : ℝ) ⊆ Ioo 0 1 := Ioo_subset_Ioo_right u.2.2
  have hae := ae_restrict_of_ae_restrict_of_subset hsub hcoe
  rw [integral_congr_ae hae]
  have hq : ∀ v ∈ Ioo 0 (u : ℝ), quantProc μ x n v =
      √(n : ℝ) * (quantileFn (empCdf x n) v - quantileFn (cdf μ) v) := fun v hv => by
    simp [quantProc, hsub hv, empQuantile, quantile]
  rw [setIntegral_congr_fun measurableSet_Ioo hq]
  have hn : IntegrableOn (quantileFn (empCdf x n)) (Ioo 0 (u : ℝ)) :=
    (integrableOn_quantile_empCdf x n).mono_set
      (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right u.2.2))
  have hqF : IntegrableOn (quantileFn (cdf μ)) (Ioo 0 (u : ℝ)) := hF.2.mono_set hsub
  rw [integral_const_mul, integral_sub hn hqF]
  simp only [iqProcC, ContinuousMap.smul_apply, ContinuousMap.sub_apply, empIntQuantileC_apply,
    intQuantileFnC_apply hF, smul_eq_mul, intQuantileFn]
  rw [intervalIntegral.integral_of_le u.2.1, intervalIntegral.integral_of_le u.2.1,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]

/-- **The uniform exactness for `ℚ_n` in `A(0, 1)`.** With `E|X_1| < ∞`, the following are
equivalent: `ℚ_n` converges in distribution in `A(0, 1)` (primitives in `C([0, 1])`); `ℚ_n` is tight
in `A(0, 1)`; `E X_1² < ∞` and `Q` is continuous on `(0, 1)`. -/
theorem uniform_exact_quantProcL1
 (hX : IIDSample μ P X) (hX₀ : Integrable (X 0) P) :
    List.TFAE
      [∃ ν : Measure C(unitInterval, ℝ), ∃ _ : IsProbabilityMeasure ν,
          TendstoInDistribution (fun n ω => primL1 (quantProcL1 μ (fun i => X i ω) n))
            atTop id (fun _ => P) ν,
        IsTightMeasureSet
          (range fun n => P.map (fun ω => primL1 (quantProcL1 μ (fun i => X i ω) n))),
        MemLp (X 0) 2 P ∧ ContinuousOn (quantileFn (cdf μ)) (Ioo 0 1)] := by
  have := hX.isProbabilityMeasure
  have hμ : Integrable id μ := by
    rw [← hX.map_eq]
    exact (integrable_map_measure aestronglyMeasurable_id (hX.measurable 0).aemeasurable).mpr hX₀
  have e : ∀ n ω, primL1 (quantProcL1 μ (fun i => X i ω) n) = iqProcC μ (fun i => X i ω) n :=
    fun n ω => primL1_quantProcL1 (isIntegrableCDF_cdf hμ) _ n
  simp only [e]
  exact uniform_exact hX hX₀

/-- **The uniform limit, with the covariance.** Under `E|X_1| < ∞`, `E X_1² < ∞` and continuity of
`Q` on `(0, 1)`, there is a centered Gaussian `ν'` on `C([0, 1])` with `W_n ⇝ ν'` in `C([0, 1])` and
`ℚ_n ⇝ J_0^{-1} W` in `A(0, 1)` (`primL1 ∘ ℚ_n ⇝ ν'`), `W(0) = 0` almost surely, and
`Cov(W(u), W(v)) = Cov(X ∧ Q(u), X ∧ Q(v))` for `u, v ∈ (0, 1]` (`X ∧ ∞ = X`). -/
theorem uniform_exact_limit_cov
    (hX : IIDSample μ P X) (hX₀ : Integrable (X 0) P) (hX2 : MemLp (X 0) 2 P)
    (hQ : ContinuousOn (quantileFn (cdf μ)) (Ioo 0 1)) :
    ∃ ν' : Measure C(unitInterval, ℝ), ∃ _ : IsGaussian ν',
      TendstoInDistribution (fun n ω => iqProcC μ (fun i => X i ω) n) atTop id (fun _ => P) ν' ∧
      TendstoInDistribution (fun n ω => primL1 (quantProcL1 μ (fun i => X i ω) n))
        atTop id (fun _ => P) ν' ∧
      (∀ u : unitInterval, ∫ g, g u ∂ν' = 0) ∧ (∀ᵐ g ∂ν', g 0 = 0) ∧
      ∀ u v : unitInterval, 0 < (u : ℝ) → 0 < (v : ℝ) →
        cov[fun g => g u, fun g => g v; ν'] =
          cov[fun ω => minQ (cdf μ) (X 0 ω) u, fun ω => minQ (cdf μ) (X 0 ω) v; P] := by
  have := hX.isProbabilityMeasure
  have hμ : Integrable id μ := by
    rw [← hX.map_eq]
    exact (integrable_map_measure aestronglyMeasurable_id (hX.measurable 0).aemeasurable).mpr hX₀
  obtain ⟨ν, hG, -, -, -, hconv, hGV, -, -⟩ := quantile_clt hX hX₀ hX2 hQ
  have h := Core.tendstoInDistribution_map_id hconv
  obtain ⟨-, hmean, hzero, hcov, -⟩ := uniform_exact_cov hX hX₀ hX2 hQ h
  have e : (fun n ω => primL1 (quantProcL1 μ (fun i => X i ω) n)) =
      fun n ω => iqProcC μ (fun i => X i ω) n :=
    funext fun n => funext fun ω => primL1_quantProcL1 (isIntegrableCDF_cdf hμ) _ n
  exact ⟨_, hGV, h, e ▸ h, hmean, hzero, hcov⟩

end QuantileProcess.IntegratedQuantile
