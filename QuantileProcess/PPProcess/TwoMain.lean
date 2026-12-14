/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.PPProcess.TwoCLT
import QuantileProcess.PPProcess.TwoNecessity
import QuantileProcess.PPProcess.LimitMain

/-!
# Section 4: Theorems 1–3 for two independent samples

Let `m(n) → ∞` with `n / (m(n) + n) → ρ ∈ [0, 1)`, and put `c = √(ρ / (1 - ρ))`. For two
independent samples (`Core.TwoSample`):

* `tendstoInDistribution_ppProc2` (Theorem 2, first assertion): if `R` is absolutely continuous,
  `√n (F_{m(n)} ∘ Q_n - R) → c B₁ ∘ R - r B₂` in distribution in `L¹(0, 1)`, for independent
  Brownian bridges `B₁, B₂`.
* `absolutelyContinuousOnInterval_ppCurve2_of_ratio` (Theorem 3; only the marginals enter) and
  `exists_tendstoInDistribution_ppProc2_iff` (Theorem 1).
* The unprimed forms take a Brownian bridge (`IsBrownianBridge`) as an argument;
  `absolutelyContinuousOnInterval_ppCurve2_of_brownianExists` and
  `exists_tendstoInDistribution_ppProc2_iff_of_brownianExists` obtain it from the existence of
  Brownian motion (`External.brownianExists`).
-/

namespace QuantileProcess.PPProcess

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
  QuantileProcess.QuantileL1
open scoped ENNReal

/-! ### The ratio of the sample sizes -/

theorem tendsto_sqrt_div_sqrt {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {ρ : ℝ} (hρ1 : ρ < 1)
    (hρ : Tendsto (fun n : ℕ => (n : ℝ) / ((m n : ℝ) + n)) atTop (𝓝 ρ)) :
    Tendsto (fun n : ℕ => √(n : ℝ) / √(m n : ℝ)) atTop (𝓝 √(ρ / (1 - ρ))) := by
  have h1 : Tendsto (fun n : ℕ => √((n : ℝ) / ((m n : ℝ) + n) / (1 - (n : ℝ) / ((m n : ℝ) + n))))
      atTop (𝓝 √(ρ / (1 - ρ))) :=
    (hρ.div (tendsto_const_nhds.sub hρ) (by linarith)).sqrt
  refine h1.congr' ?_
  filter_upwards [hm.eventually (eventually_gt_atTop 0)] with n hmn
  have hmR : (0 : ℝ) < m n := by exact_mod_cast hmn
  have hs : (0 : ℝ) < (m n : ℝ) + n := by positivity
  have e1 : 1 - (n : ℝ) / ((m n : ℝ) + n) = (m n : ℝ) / ((m n : ℝ) + n) := by
    field_simp; ring
  have e : (n : ℝ) / ((m n : ℝ) + n) / (1 - (n : ℝ) / ((m n : ℝ) + n)) = (n : ℝ) / m n := by
    rw [e1, div_div_div_cancel_right₀ hs.ne']
  rw [e, Real.sqrt_div' _ hmR.le]

theorem eventually_sqrt_le {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {c : ℝ}
    (hc : Tendsto (fun n : ℕ => √(n : ℝ) / √(m n : ℝ)) atTop (𝓝 c)) :
    ∀ᶠ n : ℕ in atTop, √(n : ℝ) ≤ (c + 1) * √(m n : ℝ) := by
  filter_upwards [hc.eventually (eventually_lt_nhds (lt_add_one c)),
    hm.eventually (eventually_gt_atTop 0)] with n h1 hmn
  have hs : 0 < √(m n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hmn)
  exact ((div_lt_iff₀ hs).mp h1).le

theorem prod_real_Iic_prod {μX μY : Measure ℝ} [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] (x y : ℝ) :
    (μX.prod μY).real (Iic x ×ˢ Iic y) = (fun u v => u * v) (cdf μX x) (cdf μY y) := by
  simp only [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, cdf_eq_real]

/-! ### Theorem 2 -/

variable {μX μY : Measure ℝ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ}

/-- **Theorem 2 for two samples** (first assertion): if `R` is absolutely continuous,
`m(n) → ∞` and `n / (m(n) + n) → ρ < 1`, then
`√n (F_{m(n)} ∘ Q_n - R) → √(ρ/(1-ρ)) B₁ ∘ R - r B₂` in distribution in `L¹(0, 1)`, for
independent Brownian bridges `B₁, B₂`. -/
theorem tendstoInDistribution_ppProc2 (h : Core.TwoSample μX μY P X Y)
    (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) {ρ : ℝ} (hρ1 : ρ < 1)
    (hρ : Tendsto (fun n : ℕ => (n : ℝ) / ((m n : ℝ) + n)) atTop (𝓝 ρ))
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁}
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {B₁ : ℝ → Ω₁ → ℝ} {B₂ : ℝ → Ω₂ → ℝ} (h₁ : IsBrownianBridge B₁ P₁)
    (h₂ : IsBrownianBridge B₂ P₂) :
    TendstoInDistribution
      (fun n ω => ppProc2 μX μY (fun i => X i ω) (fun i => Y i ω) (m n) n) atTop
      (limitL1 μX μY (isLimitPair_prod h₁ h₂).continuousOn₁ (isLimitPair_prod h₁ h₂).continuousOn₂
        √(ρ / (1 - ρ))) (fun _ => P) (P₁.prod P₂) := by
  set c := √(ρ / (1 - ρ))
  have hc := tendsto_sqrt_div_sqrt hm hρ1 hρ
  have hK := eventually_sqrt_le hm hc
  obtain ⟨μ₀, _, hlin, hproj⟩ := exists_tendstoInDistribution_lin2 hR h hm hc
  have hconv := tendstoInDistribution_of_tendstoInMeasure_sub _ id hlin
    (tendstoInMeasure_ppProc2_sub_lin2 h.fst h.snd h₁ hR hm hK)
    (fun n => (measurable_ppProc2 μX μY h.fst.measurable h.snd.measurable (m n) n).aemeasurable)
  have hP := isLimitPair_prod h₁ h₂
  have hν := map_limitL1_eq hR (μX.prod μY) map_fst_prod_of_isProbabilityMeasure map_snd_prod_of_isProbabilityMeasure prod_real_Iic_prod hP c
    hproj
  exact tendstoInDistribution_of_map_eq
    (measurable_limitL1 hR _ _ hP.measurable₁ hP.measurable₂ c).aemeasurable hν hconv

/-! ### Theorems 3 and 1 -/

/-- **Theorem 3 for two samples**: if `m(n) → ∞`, `n / (m(n) + n) → ρ < 1` and the two-sample
P–P process converges in distribution in `L¹(0, 1)`, then `R` is absolutely continuous. Only the
marginals enter: `X` and `Y` are i.i.d. sequences on a common space, with arbitrary dependence.
A Brownian bridge is taken as given. -/
theorem absolutelyContinuousOnInterval_ppCurve2_of_ratio (hX : IIDSample μX P X)
    (hY : IIDSample μY P Y) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) {ρ : ℝ} (hρ1 : ρ < 1)
    (hρ : Tendsto (fun n : ℕ => (n : ℝ) / ((m n : ℝ) + n)) atTop (𝓝 ρ))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : ℝ → Ω' → ℝ} (hB : IsBrownianBridge B P')
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {Z : Ω'' → L1Unit}
    (hconv : TendstoInDistribution
      (fun n ω => ppProc2 μX μY (fun i => X i ω) (fun i => Y i ω) (m n) n) atTop Z
        (fun _ => P) P'') :
    AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1 := by
  have hc := tendsto_sqrt_div_sqrt hm hρ1 hρ
  exact absolutelyContinuousOnInterval_ppCurve2 hX hY hB (by positivity)
    (eventually_sqrt_le hm hc) hconv

/-- **Theorem 1 for two samples**: the two-sample P–P process converges in distribution in
`L¹(0, 1)` if and only if `R` is absolutely continuous. A Brownian bridge is taken as given. -/
theorem exists_tendstoInDistribution_ppProc2_iff (h : Core.TwoSample μX μY P X Y) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) {ρ : ℝ} (hρ1 : ρ < 1)
    (hρ : Tendsto (fun n : ℕ => (n : ℝ) / ((m n : ℝ) + n)) atTop (𝓝 ρ))
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : ℝ → Ω' → ℝ} (hB : IsBrownianBridge B P') :
    (∃ (Ω'' : Type) (_ : MeasurableSpace Ω'') (P'' : Measure Ω'') (_ : IsProbabilityMeasure P'')
      (Z : Ω'' → L1Unit), TendstoInDistribution
        (fun n ω => ppProc2 μX μY (fun i => X i ω) (fun i => Y i ω) (m n) n) atTop Z
          (fun _ => P) P'') ↔
      AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1 := by
  constructor
  · rintro ⟨Ω'', _, P'', _, Z, hZ⟩
    exact absolutelyContinuousOnInterval_ppCurve2_of_ratio h.fst h.snd hm hρ1 hρ hB hZ
  · intro hR
    exact ⟨Ω' × Ω', inferInstance, P'.prod P', inferInstance, _,
      tendstoInDistribution_ppProc2 h hR hm hρ1 hρ hB hB⟩

/-! ### Without a Brownian bridge argument -/

/-- **Theorem 3 for two samples**, with the Brownian bridge obtained from Brownian motion. -/
theorem absolutelyContinuousOnInterval_ppCurve2_of_brownianExists
    (hX : IIDSample μX P X) (hY : IIDSample μY P Y) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) {ρ : ℝ} (hρ1 : ρ < 1)
    (hρ : Tendsto (fun n : ℕ => (n : ℝ) / ((m n : ℝ) + n)) atTop (𝓝 ρ))
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {Z : Ω'' → L1Unit}
    (hconv : TendstoInDistribution
      (fun n ω => ppProc2 μX μY (fun i => X i ω) (fun i => Y i ω) (m n) n) atTop Z
        (fun _ => P) P'') :
    AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1 := by
  obtain ⟨Ω', _, P', _, B, hB⟩ := exists_isBrownianBridge
  exact absolutelyContinuousOnInterval_ppCurve2_of_ratio hX hY hm hρ1 hρ hB hconv

/-- **Theorem 1 for two samples**, with the Brownian bridge obtained from Brownian motion. -/
theorem exists_tendstoInDistribution_ppProc2_iff_of_brownianExists
    (h : Core.TwoSample μX μY P X Y) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {ρ : ℝ} (hρ1 : ρ < 1)
    (hρ : Tendsto (fun n : ℕ => (n : ℝ) / ((m n : ℝ) + n)) atTop (𝓝 ρ)) :
    (∃ (Ω'' : Type) (_ : MeasurableSpace Ω'') (P'' : Measure Ω'') (_ : IsProbabilityMeasure P'')
      (Z : Ω'' → L1Unit), TendstoInDistribution
        (fun n ω => ppProc2 μX μY (fun i => X i ω) (fun i => Y i ω) (m n) n) atTop Z
          (fun _ => P) P'') ↔
      AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1 := by
  obtain ⟨Ω', _, P', _, B, hB⟩ := exists_isBrownianBridge
  exact exists_tendstoInDistribution_ppProc2_iff h hm hρ1 hρ hB

end QuantileProcess.PPProcess
