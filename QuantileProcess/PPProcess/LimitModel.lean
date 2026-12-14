/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.PPProcess.LimitGrid

/-!
# The influence function under a model law

Let `π` be a probability measure on `ℝ²` with marginals `μX`, `μY` and copula `C`:
`π((-∞, x] × (-∞, y]) = C(F(x), G(y))`. For `t, s ∈ (0, 1)` let
`U₁(t) = 1{x ≤ Q(t)} - R(t)` and `U₂(s) = 1{F(y) ≤ R(s)} - H(R(s))`. When `R` is absolutely
continuous,

* `E_π U₁(t) U₁(t') = R(t) ∧ R(t') - R(t) R(t')`;
* if `H(R(s)) ≤ s` and `H(R(s')) ≤ s'` ("good" points), then `H(R(s)) = s`,
  `E_π U₂(s) U₂(s') = s ∧ s' - s s'` and `E_π U₁(t) U₂(s) = C(R(t), s) - R(t) s`.

These are the covariances of `B₁ ∘ R` and `B₂` for a limit pair with copula `C`.

`ppCurve_eq_of_bad`: if no point of an open interval `(a, b) ⊆ (0, 1)` is good, then
`R(a) = R(b)`. Indeed `H(R(s)) > s` forces `R` to be constant on `[s, H(R(s)))`, by the Galois
connection for the quantile function `R` of `H`. Hence `r 1_{cell} = 0` in `L¹` on a cell without
a good point (`wcellU_eq_zero_of_bad`), and the `B₂` terms need tags only at good points.
-/

namespace QuantileProcess.PPProcess

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
  QuantileProcess.QuantileL1
open scoped ENNReal

variable {μX μY : Measure ℝ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
  (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1)

/-! ### Good points -/

include hR in
theorem le_cdf_map_ppCurve {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    s ≤ cdf (μY.map (cdf μX)) (ppCurve μX μY s) := by
  have h := ((isCDF_cdf (μY.map (cdf μX))).quantile_le_iff hs (x := ppCurve μX μY s)).mp
  exact h (quantile_map_eq_ppCurve_of_ac hR hs).le

include hR in
theorem cdf_map_ppCurve_eq {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hg : cdf (μY.map (cdf μX)) (ppCurve μX μY s) ≤ s) :
    cdf (μY.map (cdf μX)) (ppCurve μX μY s) = s :=
  le_antisymm hg (le_cdf_map_ppCurve hR hs)

include hR in
/-- At a point `s` with `H(R(s)) > s`, `R` is constant on `[s, H(R(s)))`. -/
theorem ppCurve_eq_of_lt {s v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) (hsv : s ≤ v)
    (hvH : v < cdf (μY.map (cdf μX)) (ppCurve μX μY s)) :
    ppCurve μX μY v = ppCurve μX μY s := by
  refine le_antisymm ?_ (monotone_ppCurve μX μY hsv)
  rw [← quantile_map_eq_ppCurve_of_ac hR hv]
  exact ((isCDF_cdf (μY.map (cdf μX))).quantile_le_iff hv).mpr hvH.le

include hR in
/-- If no point of `(a, b) ⊆ (0, 1)` is good, then `R(a) = R(b)`. -/
theorem ppCurve_eq_of_bad {a b : ℝ} (hab : a < b) (hsub : Ioo a b ⊆ Ioo 0 1)
    (hbad : ∀ s ∈ Ioo a b, s < cdf (μY.map (cdf μX)) (ppCurve μX μY s)) :
    ppCurve μX μY a = ppCurve μX μY b := by
  set R := ppCurve μX μY
  have hRc := continuousOn_ppCurve_of_ac hR
  have ha0 : 0 ≤ a := by
    by_contra h
    have hm : min (a + (b - a) / 2) (0 : ℝ) ∈ Ioo a b := by
      constructor
      · rw [lt_min_iff]; constructor <;> linarith
      · exact (min_le_left _ _).trans_lt (by linarith)
    exact absurd (hsub hm).1 (not_lt.mpr (min_le_right _ _))
  have hb1 : b ≤ 1 := by
    by_contra h
    have hm : max (b - (b - a) / 2) (1 : ℝ) ∈ Ioo a b := by
      constructor
      · exact (by linarith : a < b - (b - a) / 2).trans_le (le_max_left _ _)
      · rw [max_lt_iff]; constructor <;> linarith
    exact absurd (hsub hm).2 (not_lt.mpr (le_max_right _ _))
  have hIcc : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha0 hb1
  -- `R` is constant on `(a, b)`
  have hconst : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x ≤ y → R y = R x := by
    intro x hx y hy hxy
    set S := {v | R v = R x}
    have hcl : IsClosed (S ∩ Icc x y) := by
      rw [inter_comm]
      exact (hRc.mono ((Icc_subset_Icc hx.1.le hy.2.le).trans hIcc)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_singleton
    refine IsClosed.Icc_subset_of_forall_exists_gt hcl rfl (fun z hz w hw => ?_) ⟨hxy, le_rfl⟩
    have hzI : z ∈ Ioo a b := ⟨hx.1.trans_le hz.2.1, hz.2.2.trans hy.2⟩
    have hzb := hbad z hzI
    set v := min w (min y ((z + cdf (μY.map (cdf μX)) (R z)) / 2))
    have hzv : z < v := lt_min hw (lt_min hz.2.2 (by linarith))
    have hvy : v ≤ y := (min_le_right _ _).trans (min_le_left _ _)
    have hvI : v ∈ Ioo (0 : ℝ) 1 := hsub ⟨hzI.1.trans hzv, hvy.trans_lt hy.2⟩
    have hvH : v < cdf (μY.map (cdf μX)) (R z) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
    refine ⟨v, ?_, hzv, min_le_left _ _⟩
    exact (ppCurve_eq_of_lt hR hvI hzv.le hvH).trans hz.1
  set m := (a + b) / 2
  have hm : m ∈ Ioo a b := ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
  have himg : R '' Ioo a b ⊆ {R m} := by
    rintro _ ⟨v, hv, rfl⟩
    rcases le_total v m with h | h
    · exact (hconst v hv m hm h).symm
    · exact hconst m hm v hv h
  have hend : ∀ e ∈ Icc a b, e ∈ closure (Ioo a b) → R e = R m := fun e he hcl =>
    (closure_minimal himg isClosed_singleton)
      (((hRc.mono hIcc).continuousWithinAt he).mono Ioo_subset_Icc_self |>.mem_closure_image hcl)
  rw [hend a ⟨le_rfl, hab.le⟩ (by rw [closure_Ioo hab.ne]; exact ⟨le_rfl, hab.le⟩),
    hend b ⟨hab.le, le_rfl⟩ (by rw [closure_Ioo hab.ne]; exact ⟨hab.le, le_rfl⟩)]

include hR in
/-- On a cell without a good point, `r 1_{cell} = 0` in `L¹(0, 1)`. -/
theorem wcellU_eq_zero_of_bad {k : ℕ} (hk : 0 < k) (j : Fin k)
    (hbad : ¬ ∃ s ∈ Ioo (((j : ℕ) : ℝ) / k) ((((j : ℕ) : ℝ) + 1) / k),
      cdf (μY.map (cdf μX)) (ppCurve μX μY s) ≤ s) :
    wcellU hR k j = 0 := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  push Not at hbad
  have heq := ppCurve_eq_of_bad hR (div_lt_div_of_pos_right (by linarith) hk')
    (Ioo_cell_subset hk j) hbad
  have hl := lintegral_cell_deriv hR hk j
  rw [heq, sub_self, ENNReal.ofReal_zero, lintegral_eq_zero_iff
    (measurable_deriv _).ennreal_ofReal] at hl
  have hz : (cell k ((j : ℕ) : ℤ)).indicator (deriv (ppCurve μX μY)) =ᵐ[unifP] 0 := by
    have h2 : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ cell k ((j : ℕ) : ℤ) →
        ENNReal.ofReal (deriv (ppCurve μX μY) u) = 0 :=
      (ae_restrict_iff' (measurableSet_cell _ _)).mp hl
    refine ae_restrict_of_ae (h2.mono fun u hu => ?_)
    by_cases hc : u ∈ cell k ((j : ℕ) : ℤ)
    · rw [indicator_of_mem hc, Pi.zero_apply]
      exact le_antisymm (ENNReal.ofReal_eq_zero.mp (hu hc)) (deriv_ppCurve_nonneg u)
    · rw [indicator_of_notMem hc, Pi.zero_apply]
  rw [wcellU, Lp.eq_zero_iff_ae_eq_zero]
  exact (MemLp.coeFn_toLp _).trans hz

/-! ### Centered indicators -/

theorem integral_centered_indicator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫ ω, (A.indicator 1 ω - P.real A) * (B.indicator 1 ω - P.real B) ∂P =
      P.real (A ∩ B) - P.real A * P.real B := by
  have iA : Integrable (A.indicator (1 : Ω → ℝ)) P := (integrable_const (1 : ℝ)).indicator hA
  have iB : Integrable (B.indicator (1 : Ω → ℝ)) P := (integrable_const (1 : ℝ)).indicator hB
  have e : (fun ω => (A.indicator (1 : Ω → ℝ) ω - P.real A) * (B.indicator 1 ω - P.real B)) =
      fun ω => ((A ∩ B).indicator (1 : Ω → ℝ) ω - P.real B * A.indicator 1 ω) -
        (P.real A * B.indicator 1 ω - P.real A * P.real B) := by
    funext ω
    rw [inter_indicator_one]
    simp only [Pi.mul_apply]
    ring
  have i0 : Integrable ((A ∩ B).indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator (hA.inter hB)
  have i1 : Integrable (fun ω => (A ∩ B).indicator (1 : Ω → ℝ) ω - P.real B * A.indicator 1 ω) P :=
    i0.sub (iA.const_mul _)
  have i2 : Integrable (fun ω => P.real A * B.indicator (1 : Ω → ℝ) ω - P.real A * P.real B) P :=
    (iB.const_mul _).sub (integrable_const _)
  have i3 : Integrable (fun ω => P.real B * A.indicator (1 : Ω → ℝ) ω) P := iA.const_mul _
  have i4 : Integrable (fun ω => P.real A * B.indicator (1 : Ω → ℝ) ω) P := iB.const_mul _
  rw [e, integral_sub i1 i2, integral_sub i0 i3, integral_sub i4 (integrable_const _),
    integral_const_mul, integral_const_mul,
    integral_indicator_one (hA.inter hB), integral_indicator_one hA, integral_indicator_one hB,
    integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

/-! ### Moments under a model law -/

section Model

variable (μX μY) in
/-- `U₁(t)(x, y) = 1{x ≤ Q(t)} - R(t)`. -/
noncomputable def modelU₁ (t : ℝ) (q : ℝ × ℝ) : ℝ :=
  {q : ℝ × ℝ | q.1 ≤ quantile μY t}.indicator 1 q - ppCurve μX μY t

variable (μX μY) in
/-- `U₂(s)(x, y) = 1{F(y) ≤ R(s)} - H(R(s))`. -/
noncomputable def modelU₂ (s : ℝ) (q : ℝ × ℝ) : ℝ :=
  {q : ℝ × ℝ | cdf μX q.2 ≤ ppCurve μX μY s}.indicator 1 q -
    cdf (μY.map (cdf μX)) (ppCurve μX μY s)

theorem modelU₁_eq (t : ℝ) (q : ℝ × ℝ) : modelU₁ μX μY t q =
    (if q.1 ≤ quantile μY t then 1 else 0) - ppCurve μX μY t := by
  simp [modelU₁, indicator]

theorem modelU₂_eq (s : ℝ) (q : ℝ × ℝ) : modelU₂ μX μY s q =
    (if cdf μX q.2 ≤ ppCurve μX μY s then 1 else 0) - cdf (μY.map (cdf μX)) (ppCurve μX μY s) := by
  simp [modelU₂, indicator]

theorem measurableSet_fst_le (c : ℝ) : MeasurableSet {q : ℝ × ℝ | q.1 ≤ c} :=
  measurableSet_le measurable_fst measurable_const

theorem measurableSet_cdf_snd_le (c : ℝ) : MeasurableSet {q : ℝ × ℝ | cdf μX q.2 ≤ c} :=
  measurableSet_le ((measurable_cdf_coe μX).comp measurable_snd) measurable_const

theorem measurable_modelU₁ (t : ℝ) : Measurable (modelU₁ μX μY t) :=
  (measurable_const.indicator (measurableSet_fst_le _)).sub measurable_const

theorem measurable_modelU₂ (s : ℝ) : Measurable (modelU₂ μX μY s) :=
  (measurable_const.indicator (measurableSet_cdf_snd_le _)).sub measurable_const

theorem abs_indicator_sub_le {α : Type*} (A : Set α) (x : α) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    |A.indicator (1 : α → ℝ) x - c| ≤ 1 := by
  rw [abs_le]
  by_cases h : x ∈ A
  · rw [indicator_of_mem h]; simp only [Pi.one_apply]; constructor <;> linarith [hc.1, hc.2]
  · rw [indicator_of_notMem h]; constructor <;> linarith [hc.1, hc.2]

theorem abs_modelU₁_le (t : ℝ) (q : ℝ × ℝ) : |modelU₁ μX μY t q| ≤ 1 :=
  abs_indicator_sub_le _ _ (ppCurve_mem_Icc μX μY t)

theorem abs_modelU₂_le (s : ℝ) (q : ℝ × ℝ) : |modelU₂ μX μY s q| ≤ 1 :=
  abs_indicator_sub_le _ _ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩

theorem memLp_modelU₁ (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π] (t : ℝ) :
    MemLp (modelU₁ μX μY t) 2 π :=
  MemLp.of_bound (measurable_modelU₁ t).aestronglyMeasurable 1
    (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact abs_modelU₁_le t q)

theorem memLp_modelU₂ (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π] (s : ℝ) :
    MemLp (modelU₂ μX μY s) 2 π :=
  MemLp.of_bound (measurable_modelU₂ s).aestronglyMeasurable 1
    (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact abs_modelU₂_le s q)

variable (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
  (hπX : π.map Prod.fst = μX) (hπY : π.map Prod.snd = μY)

include hπX in
theorem real_fst_le (c : ℝ) : π.real {q : ℝ × ℝ | q.1 ≤ c} = cdf μX c := by
  rw [cdf_eq_real, ← hπX, map_measureReal_apply measurable_fst measurableSet_Iic]
  rfl

include hπY in
theorem real_cdf_snd_le (c : ℝ) :
    π.real {q : ℝ × ℝ | cdf μX q.2 ≤ c} = cdf (μY.map (cdf μX)) c := by
  rw [cdf_eq_real, ← hπY, Measure.map_map (measurable_cdf_coe μX) measurable_snd,
    map_measureReal_apply ((measurable_cdf_coe μX).comp measurable_snd) measurableSet_Iic]
  rfl

include hπX in
theorem real_fst_le_quantile {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    π.real {q : ℝ × ℝ | q.1 ≤ quantile μY t} = ppCurve μX μY t := by
  rw [real_fst_le π hπX, ppCurve_of_mem μX μY ht]

include hπX in
theorem integral_modelU₁_mul {t t' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Ioo (0 : ℝ) 1) :
    ∫ q, modelU₁ μX μY t q * modelU₁ μX μY t' q ∂π =
      min (ppCurve μX μY t) (ppCurve μX μY t') - ppCurve μX μY t * ppCurve μX μY t' := by
  have e : ∀ τ ∈ Ioo (0 : ℝ) 1, modelU₁ μX μY τ =
      fun q => {q : ℝ × ℝ | q.1 ≤ quantile μY τ}.indicator 1 q -
        π.real {q : ℝ × ℝ | q.1 ≤ quantile μY τ} := fun τ hτ => by
    funext q; rw [modelU₁, real_fst_le_quantile π hπX hτ]
  rw [e t ht, e t' ht', integral_centered_indicator (measurableSet_fst_le _)
    (measurableSet_fst_le _), real_fst_le_quantile π hπX ht, real_fst_le_quantile π hπX ht']
  have hint : {q : ℝ × ℝ | q.1 ≤ quantile μY t} ∩ {q : ℝ × ℝ | q.1 ≤ quantile μY t'} =
      {q : ℝ × ℝ | q.1 ≤ min (quantile μY t) (quantile μY t')} := by
    ext q; simp [le_min_iff]
  rw [hint, real_fst_le π hπX, (cdf μX).mono.map_min, ← ppCurve_of_mem μX μY ht,
    ← ppCurve_of_mem μX μY ht']

include hR hπY in
theorem integral_modelU₂_mul {s s' : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hs' : s' ∈ Ioo (0 : ℝ) 1)
    (hg : cdf (μY.map (cdf μX)) (ppCurve μX μY s) ≤ s)
    (hg' : cdf (μY.map (cdf μX)) (ppCurve μX μY s') ≤ s') :
    ∫ q, modelU₂ μX μY s q * modelU₂ μX μY s' q ∂π = min s s' - s * s' := by
  have e : ∀ σ, modelU₂ μX μY σ =
      fun q => {q : ℝ × ℝ | cdf μX q.2 ≤ ppCurve μX μY σ}.indicator 1 q -
        π.real {q : ℝ × ℝ | cdf μX q.2 ≤ ppCurve μX μY σ} := fun σ => by
    funext q; rw [modelU₂, real_cdf_snd_le π hπY]
  rw [e s, e s', integral_centered_indicator (measurableSet_cdf_snd_le _)
    (measurableSet_cdf_snd_le _), real_cdf_snd_le π hπY, real_cdf_snd_le π hπY]
  have hint : {q : ℝ × ℝ | cdf μX q.2 ≤ ppCurve μX μY s} ∩
      {q : ℝ × ℝ | cdf μX q.2 ≤ ppCurve μX μY s'} =
      {q : ℝ × ℝ | cdf μX q.2 ≤ min (ppCurve μX μY s) (ppCurve μX μY s')} := by
    ext q; simp [le_min_iff]
  rw [hint, real_cdf_snd_le π hπY, (cdf _).mono.map_min, cdf_map_ppCurve_eq hR hs hg,
    cdf_map_ppCurve_eq hR hs' hg']

include hR hπX hπY in
/-- The cross moment: `E_π U₁(t) U₂(s) = C(R(t), s) - R(t) s` at a good point `s`. -/
theorem integral_modelU₁_mul_modelU₂ {C : ℝ → ℝ → ℝ}
    (hC : ∀ x y, π.real (Iic x ×ˢ Iic y) = C (cdf μX x) (cdf μY y))
    {t s : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hg : cdf (μY.map (cdf μX)) (ppCurve μX μY s) ≤ s) :
    ∫ q, modelU₁ μX μY t q * modelU₂ μX μY s q ∂π =
      C (ppCurve μX μY t) s - ppCurve μX μY t * s := by
  have hHs := cdf_map_ppCurve_eq hR hs hg
  rw [show modelU₁ μX μY t = fun q => {q : ℝ × ℝ | q.1 ≤ quantile μY t}.indicator 1 q -
      π.real {q : ℝ × ℝ | q.1 ≤ quantile μY t} from by
        funext q; rw [modelU₁, real_fst_le_quantile π hπX ht],
    show modelU₂ μX μY s = fun q => {q : ℝ × ℝ | cdf μX q.2 ≤ ppCurve μX μY s}.indicator 1 q -
      π.real {q : ℝ × ℝ | cdf μX q.2 ≤ ppCurve μX μY s} from by
        funext q; rw [modelU₂, real_cdf_snd_le π hπY],
    integral_centered_indicator (measurableSet_fst_le _) (measurableSet_cdf_snd_le _),
    real_fst_le_quantile π hπX ht, real_cdf_snd_le π hπY, hHs]
  -- `G(Q(s)) = s` and the events `{F(y) ≤ R(s)}` and `{y ≤ Q(s)}` agree `π`-a.s.
  set E1 := {q : ℝ × ℝ | q.2 ≤ quantile μY s}
  set E2 := {q : ℝ × ℝ | cdf μX q.2 ≤ ppCurve μX μY s}
  set A := {q : ℝ × ℝ | q.1 ≤ quantile μY t}
  have hE12 : E1 ⊆ E2 := fun q hq => by
    show cdf μX q.2 ≤ ppCurve μX μY s
    rw [ppCurve_of_mem μX μY hs]; exact (cdf μX).mono hq
  have hE1m : MeasurableSet E1 := measurableSet_le measurable_snd measurable_const
  have hE1 : π.real E1 = cdf μY (quantile μY s) := by
    rw [cdf_eq_real, show μY.real (Iic (quantile μY s)) =
      (π.map Prod.snd).real (Iic (quantile μY s)) by rw [hπY],
      map_measureReal_apply measurable_snd measurableSet_Iic]; rfl
  have hGQ : cdf μY (quantile μY s) = s := by
    refine le_antisymm ?_ ((isCDF_cdf μY).le_apply_quantile hs)
    rw [← hE1, ← hHs, ← real_cdf_snd_le π hπY]
    exact measureReal_mono hE12
  have hdiff : π (E2 \ E1) = 0 := by
    have h1 : π.real (E2 \ E1) = 0 := by
      rw [measureReal_sdiff hE12 hE1m, real_cdf_snd_le π hπY, hHs, hE1, hGQ, sub_self]
    rwa [measureReal_eq_zero_iff] at h1
  have hAE : π.real (A ∩ E2) = π.real (A ∩ E1) := by
    refine le_antisymm ?_ (measureReal_mono (inter_subset_inter_right _ hE12))
    have hsub : A ∩ E2 ⊆ (A ∩ E1) ∪ (E2 \ E1) := fun q hq => by
      by_cases h : q ∈ E1
      · exact Or.inl ⟨hq.1, h⟩
      · exact Or.inr ⟨hq.2, h⟩
    calc π.real (A ∩ E2) ≤ π.real ((A ∩ E1) ∪ (E2 \ E1)) := measureReal_mono hsub
      _ ≤ π.real (A ∩ E1) + π.real (E2 \ E1) := measureReal_union_le _ _
      _ = π.real (A ∩ E1) := by rw [measureReal_def π (E2 \ E1), hdiff, ENNReal.toReal_zero,
          add_zero]
  have hAE1 : A ∩ E1 = Iic (quantile μY t) ×ˢ Iic (quantile μY s) := by
    ext q; simp only [A, E1, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Iic]
  rw [hAE, hAE1, hC, ← ppCurve_of_mem μX μY ht, hGQ]

end Model

end QuantileProcess.PPProcess
