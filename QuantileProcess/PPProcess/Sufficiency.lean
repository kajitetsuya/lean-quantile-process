/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.PPProcess.Linearization
import QuantileProcess.PPProcess.Measurability
import QuantileProcess.Core.CLT.L1Pregaussian

/-!
# Sufficiency of absolute continuity (Theorem 2, first assertion)

`tendstoInDistribution_ppProcN`: if the P–P curve `R` is absolutely continuous on `[0, 1]`, then
the P–P process `√n (R_n - R)` converges in distribution in `L¹(0, 1)` to a centered Gaussian
measure.

The proof is not the paper's. By the linear representation (`tendstoInMeasure_ppProcN_sub_linN`),
`√n (R_n - R) = n^{-1/2} ∑ ψ(X_i, Y_i) + o_P(1)`, where `ψ` is the influence function `psi`. The
central limit theorem in `L¹` for pregaussian variables (`l1PregaussianCLT`, proved in Core)
applies to `ψ`: it is bounded by `1 + |r|`, `r ∈ L¹`, and has mean zero. Slutsky's lemma then
concludes. The paper uses the bivariate Donsker theorem and three delta methods in `ℓ^∞`.

The sample is an i.i.d. sequence of pairs (`IIDPairSample`); its marginals are i.i.d.
(`IIDPairSample.fst`, `IIDPairSample.snd`).
-/

namespace QuantileProcess.PPProcess

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
  QuantileProcess.QuantileL1
open scoped ENNReal

/-- An i.i.d. sequence of pairs `(X_i, Y_i)` with marginal laws `μX` and `μY`. -/
structure IIDPairSample {Ω : Type*} [MeasurableSpace Ω] (μX μY : Measure ℝ) (P : Measure Ω)
    (X Y : ℕ → Ω → ℝ) : Prop where
  measurableX : ∀ i, Measurable (X i)
  measurableY : ∀ i, Measurable (Y i)
  indep : iIndepFun (fun i ω => (X i ω, Y i ω)) P
  identDistrib : ∀ i, IdentDistrib (fun ω => (X i ω, Y i ω)) (fun ω => (X 0 ω, Y 0 ω)) P P
  map_fst : P.map (X 0) = μX
  map_snd : P.map (Y 0) = μY

namespace IIDPairSample

variable {Ω : Type*} [MeasurableSpace Ω] {μX μY : Measure ℝ} {P : Measure Ω} {X Y : ℕ → Ω → ℝ}

theorem fst (h : IIDPairSample μX μY P X Y) : IIDSample μX P X where
  measurable := h.measurableX
  indep := h.indep.comp (fun _ => Prod.fst) fun _ => measurable_fst
  identDistrib i := (h.identDistrib i).comp measurable_fst
  map_eq := h.map_fst

theorem snd (h : IIDPairSample μX μY P X Y) : IIDSample μY P Y where
  measurable := h.measurableY
  indep := h.indep.comp (fun _ => Prod.snd) fun _ => measurable_snd
  identDistrib i := (h.identDistrib i).comp measurable_snd
  map_eq := h.map_snd

theorem measurable_pair (h : IIDPairSample μX μY P X Y) (i : ℕ) :
    Measurable fun ω => (X i ω, Y i ω) :=
  (h.measurableX i).prodMk (h.measurableY i)

end IIDPairSample

/-! ### Mean zero and the pregaussian condition for `ψ` -/

section Psi

variable {μX μY : Measure ℝ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ}

theorem integral_ite_le {Z : Ω → ℝ} (hZ : Measurable Z) (t : ℝ) :
    ∫ ω, (if Z ω ≤ t then (1 : ℝ) else 0) ∂P = cdf (P.map Z) t := by
  have : (fun ω => if Z ω ≤ t then (1 : ℝ) else 0) = (Z ⁻¹' Iic t).indicator 1 := by
    ext ω; simp [indicator, mem_Iic]
  rw [this, integral_indicator_one (hZ measurableSet_Iic), cdf_eq_real,
    map_measureReal_apply hZ measurableSet_Iic]

omit [IsProbabilityMeasure μX] in
theorem integral_psi_eq_zero (h : IIDPairSample μX μY P X Y) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    Integrable (fun ω => psi μX μY (X 0 ω) (Y 0 ω) s) P ∧
      ∫ ω, psi μX μY (X 0 ω) (Y 0 ω) s ∂P = 0 := by
  have hm : Measurable fun ω => psi μX μY (X 0 ω) (Y 0 ω) s :=
    (measurable_psi μX μY).comp ((h.measurable_pair 0).prodMk measurable_const)
  have hint : Integrable (fun ω => psi μX μY (X 0 ω) (Y 0 ω) s) P :=
    (integrable_const (1 + |deriv (ppCurve μX μY) s|)).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact abs_psi_le μX μY _ _ s)
  refine ⟨hint, ?_⟩
  have hX0 := h.measurableX 0
  have hW0 : Measurable fun ω => cdf μX (Y 0 ω) := (measurable_cdf_coe μX).comp (h.measurableY 0)
  have hi1 : Integrable (fun ω => if X 0 ω ≤ quantile μY s then (1 : ℝ) else 0) P :=
    (integrable_const (1 : ℝ)).mono' (Measurable.ite (measurableSet_le hX0 measurable_const)
      measurable_const measurable_const).aestronglyMeasurable
      (ae_of_all _ fun ω => by split_ifs <;> simp)
  have hi2 : Integrable (fun ω => if cdf μX (Y 0 ω) ≤ ppCurve μX μY s then (1 : ℝ) else 0) P :=
    (integrable_const (1 : ℝ)).mono' (Measurable.ite (measurableSet_le hW0 measurable_const)
      measurable_const measurable_const).aestronglyMeasurable
      (ae_of_all _ fun ω => by split_ifs <;> simp)
  have hmapW : P.map (fun ω => cdf μX (Y 0 ω)) = μY.map (cdf μX) := by
    rw [← h.map_snd, Measure.map_map (measurable_cdf_coe μX) (h.measurableY 0)]; rfl
  have hA : Integrable (fun ω => (if X 0 ω ≤ quantile μY s then (1 : ℝ) else 0) -
      ppCurve μX μY s) P := hi1.sub (integrable_const _)
  have hB2 : Integrable (fun ω => deriv (ppCurve μX μY) s *
      ((if cdf μX (Y 0 ω) ≤ ppCurve μX μY s then (1 : ℝ) else 0) -
        cdf (μY.map (cdf μX)) (ppCurve μX μY s))) P :=
    (hi2.sub (integrable_const _)).const_mul _
  unfold psi
  rw [integral_sub hA hB2, integral_sub hi1 (integrable_const _), integral_const_mul,
    integral_sub hi2 (integrable_const _), integral_ite_le hX0, integral_ite_le hW0,
    h.map_fst, hmapW]
  simp [ppCurve_of_mem μX μY hs]

omit [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] in
theorem lintegral_psi_pregaussian_lt_top
    (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1) :
    ∫⁻ s, (∫⁻ ω, ENNReal.ofReal (psi μX μY (X 0 ω) (Y 0 ω) s ^ 2) ∂P) ^ ((1 : ℝ) / 2)
      ∂unifP < ∞ := by
  set r := deriv (ppCurve μX μY)
  have hb : ∀ s, (∫⁻ ω, ENNReal.ofReal (psi μX μY (X 0 ω) (Y 0 ω) s ^ 2) ∂P) ^ ((1 : ℝ) / 2) ≤
      ENNReal.ofReal (1 + |r s|) := by
    intro s
    have hsq : ∀ ω, ENNReal.ofReal (psi μX μY (X 0 ω) (Y 0 ω) s ^ 2) ≤
        ENNReal.ofReal ((1 + |r s|) ^ 2) := fun ω => by
      refine ENNReal.ofReal_le_ofReal ?_
      have := abs_psi_le μX μY (X 0 ω) (Y 0 ω) s
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    calc (∫⁻ ω, ENNReal.ofReal (psi μX μY (X 0 ω) (Y 0 ω) s ^ 2) ∂P) ^ ((1 : ℝ) / 2)
        ≤ (ENNReal.ofReal ((1 + |r s|) ^ 2)) ^ ((1 : ℝ) / 2) := by
          gcongr
          exact (lintegral_mono hsq).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
      _ = ENNReal.ofReal (1 + |r s|) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
            Real.sqrt_sq (by positivity)]
  refine (lintegral_mono hb).trans_lt ?_
  exact ((integrable_const (1 : ℝ)).add (integrableOn_deriv_ppCurve hR).abs).lintegral_lt_top

end Psi

/-! ### Theorem 2, first assertion -/

/-- **Theorem 2** (sufficiency), first assertion: if the P–P curve `R` is absolutely continuous
on `[0, 1]`, then `√n (R_n - R)` converges in distribution in `L¹(0, 1)` to a centered Gaussian
measure `ν`; `L_n = n^{-1/2} ∑ ψ(X_i, Y_i)` converges to the same `ν`. A Brownian bridge is
taken as given. -/
theorem tendstoInDistribution_ppProcN {μX μY : Measure ℝ} [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ} (h : IIDPairSample μX μY P X Y)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : ℝ → Ω' → ℝ} (hB : IsBrownianBridge B P')
    (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1) :
    ∃ ν : Measure L1Unit, ∃ _ : IsGaussian ν, (∀ L : StrongDual ℝ L1Unit, ∫ f, L f ∂ν = 0) ∧
      TendstoInDistribution (fun n ω => linN hR (fun i => X i ω) (fun i => Y i ω) n)
        atTop id (fun _ => P) ν ∧
      TendstoInDistribution (fun n ω => ppProcN μX μY (fun i => X i ω) (fun i => Y i ω) n)
        atTop id (fun _ => P) ν := by
  set g : ℕ → Ω → ℝ → ℝ := fun i ω s => psi μX μY (X i ω) (Y i ω) s with hgdef
  set K : ℝ × ℝ → ℝ → ℝ := fun q s => psi μX μY q.1 q.2 s
  have hK : Measurable K := measurable_pi_iff.mpr fun s =>
    ((measurable_psi μX μY).comp (measurable_id.prodMk measurable_const) :
      Measurable fun q : ℝ × ℝ => psi μX μY q.1 q.2 s)
  have hgm : ∀ i, Measurable (Function.uncurry (g i)) := fun i =>
    (measurable_psi μX μY).comp (((h.measurable_pair i).comp measurable_fst).prodMk measurable_snd)
  have hind : iIndepFun g P := h.indep.comp (fun _ => K) fun _ => hK
  have hid : ∀ i, IdentDistrib (g i) (g 0) P P := fun i => (h.identDistrib i).comp hK
  have hmean : ∀ᵐ s ∂unifP, Integrable (fun ω => g 0 ω s) P ∧ ∫ ω, g 0 ω s ∂P = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact integral_psi_eq_zero h hs
  have hpg := lintegral_psi_pregaussian_lt_top (P := P) (X := X) (Y := Y) hR
  obtain ⟨ν, hνG, hν0, hconv⟩ := l1PregaussianCLT P unifP g hgm hind hid hmean hpg
    (fun i ω => memLp_psi hR (X i ω) (Y i ω))
  have hlin : TendstoInDistribution (fun n ω => linN hR (fun i => X i ω) (fun i => Y i ω) n)
      atTop id (fun _ => P) ν := hconv
  refine ⟨ν, hνG, hν0, hlin, ?_⟩
  exact tendstoInDistribution_of_tendstoInMeasure_sub _ id hlin
    (tendstoInMeasure_ppProcN_sub_linN h.fst h.snd hB hR)
    (fun n => (measurable_ppProcN μX μY h.measurableX h.measurableY n).aemeasurable)

/-! ### Theorem 1 -/

/-- **Theorem 1**: the P–P process `√n (R_n - R)` converges in distribution in `L¹(0, 1)` (to some
random element) if and only if the P–P curve `R` is absolutely continuous on `[0, 1]`. A Brownian
bridge is taken as given. -/
theorem exists_tendstoInDistribution_ppProcN_iff {μX μY : Measure ℝ} [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ} (h : IIDPairSample μX μY P X Y)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : ℝ → Ω' → ℝ} (hB : IsBrownianBridge B P') :
    (∃ (Ω'' : Type) (_ : MeasurableSpace Ω'') (P'' : Measure Ω'') (_ : IsProbabilityMeasure P'')
      (Z : Ω'' → L1Unit), TendstoInDistribution
        (fun n ω => ppProcN μX μY (fun i => X i ω) (fun i => Y i ω) n) atTop Z (fun _ => P) P'') ↔
      AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1 := by
  constructor
  · rintro ⟨Ω'', _, P'', _, Z, hZ⟩
    exact absolutelyContinuousOnInterval_ppCurve h.fst h.snd hB hZ
  · intro hR
    obtain ⟨ν, hνG, -, -, hconv⟩ := tendstoInDistribution_ppProcN h hB hR
    exact ⟨L1Unit, inferInstance, ν, inferInstance, id, hconv⟩

end QuantileProcess.PPProcess
