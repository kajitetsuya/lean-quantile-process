/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.TailsL1
import QuantileProcess.IntegratedQuantile.TailsDefs
import QuantileProcess.IntegratedQuantile.EmpiricalPrimitive

/-!
# `Γ` maps the empirical primitive of `K(X_i)` to the primitive of the linear part

For a probability law `μ` on `ℝ` with cdf `F`, quantile `Q`, `K = intSurvivalFn F` and
`κ = K ∘ Q` (`intSurvivalQuantile F`):

* `primL1 : L¹(0, 1) →L[ℝ] C([0, 1])`, `f ↦ (u ↦ ∫_0^u f)`, a contraction;
  `measurable_primL1_iqProcL1`: for a measurable sample the primitive of `W_n` is a Borel random
  element of `C([0, 1])`.
* `gammaFun_hC_intSurvivalFn_kernel`: the kernel identity, for real `x` and `u < 1`,
  `-(Γ h_·(K x))(u) + (Γ h_·(0))(u) = ∫_0^u (x ∧ Q(v) - 0 ∧ Q(v)) dv`.
  Both sides equal `∫_0^x (u - F(t))₊ dt` (oriented).
* `gammaFun_empPrim_eq_primL1_linL1`: for `u < 1` and all data `x`, `Γ` applied to the primitive
  of the empirical process of `z_i = K(x_i)` (centred at the law of `K` under `μ`) equals the
  primitive of the linear part `n^{-1/2} ∑_{i<n} ψ_{x_i}` of the exact decomposition. The
  identity is pathwise; only the centering constants involve `μ`, through Fubini's theorem.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

/-! ### The primitive operator `L¹(0, 1) → C([0, 1])` -/

section Prim

private theorem setIntegral_Ioo_eq_intervalIntegral_indicator (f : ℝ → ℝ) {u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) :
    ∫ v in Ioo 0 u, f v = ∫ v in (0 : ℝ)..u, (Ioo (0 : ℝ) 1).indicator f v := by
  rw [intervalIntegral.integral_of_le hu0, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun v hv =>
    (indicator_of_mem (show v ∈ Ioo (0 : ℝ) 1 from ⟨hv.1, hv.2.trans_le hu1⟩) f).symm

/-- For `f` integrable on `(0, 1)`, `u ↦ ∫_0^u f` is continuous on `[0, 1]`. -/
theorem continuous_setIntegral_Ioo_unitInterval {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 1)) :
    Continuous fun u : unitInterval => ∫ v in Ioo 0 (u : ℝ), f v := by
  have hg : Integrable ((Ioo (0 : ℝ) 1).indicator f) :=
    (integrable_indicator_iff measurableSet_Ioo).mpr hf
  refine ((hg.continuous_primitive 0).comp continuous_subtype_val).congr fun u => ?_
  exact (setIntegral_Ioo_eq_intervalIntegral_indicator f u.2.1 u.2.2).symm

/-- The primitive `f ↦ (u ↦ ∫_0^u f)`, as a linear map `L¹(0, 1) → C([0, 1])`. -/
noncomputable def primLin : Lp ℝ 1 unifP →ₗ[ℝ] C(unitInterval, ℝ) where
  toFun f := ⟨fun u => ∫ v in Ioo 0 (u : ℝ), f v,
    continuous_setIntegral_Ioo_unitInterval (L1.integrable_coeFn f)⟩
  map_add' f g := by
    ext u
    have hs : Ioo (0 : ℝ) u ⊆ Ioo 0 1 := Ioo_subset_Ioo_right u.2.2
    simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
    rw [← integral_add
      ((show IntegrableOn f (Ioo 0 1) volume from L1.integrable_coeFn f).mono_set hs)
      ((show IntegrableOn g (Ioo 0 1) volume from L1.integrable_coeFn g).mono_set hs)]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hs (Lp.coeFn_add f g))
  map_smul' c f := by
    ext u
    have hs : Ioo (0 : ℝ) u ⊆ Ioo 0 1 := Ioo_subset_Ioo_right u.2.2
    simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hs (Lp.coeFn_smul c f))

private theorem norm_primLin_apply_le (f : Lp ℝ 1 unifP) : ‖primLin f‖ ≤ ‖f‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun u => ?_
  have hs : Ioo (0 : ℝ) u ⊆ Ioo 0 1 := Ioo_subset_Ioo_right u.2.2
  rw [L1.norm_eq_integral_norm]
  calc ‖primLin f u‖ = ‖∫ v in Ioo 0 (u : ℝ), f v‖ := rfl
    _ ≤ ∫ v in Ioo 0 (u : ℝ), ‖f v‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ v in Ioo 0 1, ‖f v‖ :=
        setIntegral_mono_set (L1.integrable_coeFn f).norm (ae_of_all _ fun _ => norm_nonneg _)
          hs.eventuallyLE

/-- The primitive `f ↦ (u ↦ ∫_0^u f)`, a contraction `L¹(0, 1) →L[ℝ] C([0, 1])`. -/
noncomputable def primL1 : Lp ℝ 1 unifP →L[ℝ] C(unitInterval, ℝ) :=
  primLin.mkContinuous 1 fun f => by rw [one_mul]; exact norm_primLin_apply_le f

theorem primL1_apply (f : Lp ℝ 1 unifP) (u : unitInterval) :
    primL1 f u = ∫ v in Ioo 0 (u : ℝ), f v :=
  rfl

theorem norm_primL1_apply_le (f : Lp ℝ 1 unifP) : ‖primL1 f‖ ≤ ‖f‖ :=
  norm_primLin_apply_le f

theorem primL1_toLp {g : ℝ → ℝ} (hg : MemLp g 1 unifP) (u : unitInterval) :
    primL1 (hg.toLp g) u = ∫ v in Ioo 0 (u : ℝ), g v := by
  rw [primL1_apply]
  exact integral_congr_ae
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right u.2.2) hg.coeFn_toLp)

end Prim

section PrimProcess

variable {μ : Measure ℝ}

/-- Under (W), the primitive of `W_n` is `(primL1 W_n)(u) = ∫_0^u W_n`. -/
theorem primL1_iqProcL1_apply [IsProbabilityMeasure μ] (hW : CondW μ) (x : ℕ → ℝ) (n : ℕ)
    (u : unitInterval) :
    primL1 (iqProcL1 μ x n) u = ∫ v in Ioo 0 (u : ℝ), iqProc μ x n v := by
  rw [iqProcL1_eq (integrableOn_genLorenz_of_condW hW)]
  exact primL1_toLp _ u

/-- For a measurable sample, the primitive of `W_n` is a Borel random element of
`C([0, 1])`. -/
theorem measurable_primL1_iqProcL1 {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (μ : Measure ℝ) (hX : ∀ i, Measurable (X i)) (n : ℕ) :
    Measurable fun ω => primL1 (iqProcL1 μ (fun i => X i ω) n) :=
  primL1.continuous.measurable.comp (measurable_iqProcL1 μ hX n)

end PrimProcess

/-! ### Layer-cake identities -/

section Layer

variable {g : ℝ → ℝ}

private theorem integral_indicator_Iio_of_le (hg : ∀ a b, IntervalIntegrable g volume a b)
    (q : ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, (Iio q).indicator g t = ∫ t in (min a q)..(min b q), g t := by
  have hind : ∀ a b, IntervalIntegrable ((Iio q).indicator g) volume a b := fun a b =>
    ⟨(hg a b).1.indicator measurableSet_Iio, (hg a b).2.indicator measurableSet_Iio⟩
  rcases le_total q a with hqa | haq
  · rw [min_eq_right hqa, min_eq_right (hqa.trans hab), intervalIntegral.integral_same,
      intervalIntegral.integral_of_le hab]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht =>
      indicator_of_notMem (show t ∉ Iio q from fun h => (not_lt.mpr hqa) (ht.1.trans h)) g
  · rcases le_total q b with hqb | hbq
    · rw [min_eq_left haq, min_eq_right hqb,
        ← intervalIntegral.integral_add_adjacent_intervals (hind a q) (hind q b)]
      have h1 : ∫ t in a..q, (Iio q).indicator g t = ∫ t in a..q, g t := by
        rw [intervalIntegral.integral_of_le haq, intervalIntegral.integral_of_le haq,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo fun t ht =>
          indicator_of_mem (show t ∈ Iio q from ht.2) g
      have h2 : ∫ t in q..b, (Iio q).indicator g t = 0 := by
        rw [intervalIntegral.integral_of_le hqb]
        exact setIntegral_eq_zero_of_forall_eq_zero fun t ht =>
          indicator_of_notMem (show t ∉ Iio q from fun h => lt_asymm ht.1 h) g
      rw [h1, h2, add_zero]
    · rw [min_eq_left haq, min_eq_left hbq, intervalIntegral.integral_of_le hab,
        intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun t ht =>
        indicator_of_mem (show t ∈ Iio q from ht.2.trans_le hbq) g

/-- `∫_a^b g 1{t < q} dt = ∫_{a ∧ q}^{b ∧ q} g` (oriented). -/
theorem integral_indicator_Iio_eq (hg : ∀ a b, IntervalIntegrable g volume a b) (q a b : ℝ) :
    ∫ t in a..b, (Iio q).indicator g t = ∫ t in (min a q)..(min b q), g t := by
  rcases le_total a b with h | h
  · exact integral_indicator_Iio_of_le hg q h
  · rw [intervalIntegral.integral_symm, integral_indicator_Iio_of_le hg q h]
    exact (intervalIntegral.integral_symm _ _).symm

/-- With `G = ∫_0^· g`, `G(x ∧ q) - G(0 ∧ q) = ∫_0^x g 1{t < q} dt` (oriented). -/
theorem integral_min_sub_integral_min (hg : ∀ a b, IntervalIntegrable g volume a b)
    (x q : ℝ) :
    (∫ t in (0 : ℝ)..(min x q), g t) - ∫ t in (0 : ℝ)..(min 0 q), g t =
      ∫ t in (0 : ℝ)..x, (Iio q).indicator g t := by
  rw [integral_indicator_Iio_eq hg q 0 x,
    intervalIntegral.integral_interval_sub_left (hg _ _) (hg _ _)]

/-- `x ∧ q - 0 ∧ q = ∫_0^x 1{t < q} dt` (oriented). -/
theorem min_sub_min_zero_eq_integral (x q : ℝ) :
    min x q - min 0 q = ∫ t in (0 : ℝ)..x, (Iio q).indicator (fun _ => (1 : ℝ)) t := by
  rw [← integral_min_sub_integral_min (fun _ _ => intervalIntegrable_const) x q]
  simp

end Layer

/-! ### Real-variable facts -/

section Scalar

theorem abs_min_sub_min_zero_le_abs (z y : ℝ) : |min z y - min 0 y| ≤ |z| := by
  rw [abs_le]
  simp only [min_def]
  split_ifs <;> constructor <;> linarith [le_abs_self z, neg_abs_le z]

private theorem abs_min_sub_min_zero_le (x q : ℝ) :
    |min x q - min 0 q| ≤ max (-x) 0 + max q 0 := by
  rw [abs_le]
  simp only [min_def, max_def]
  split_ifs <;> constructor <;> linarith

/-- The weight `(1 - u) / (1 - w)²` of `Γ` is at most `1 / (1 - u)` on `w < u < 1`. -/
private theorem abs_gammaWeight_le {u w : ℝ} (hu : u < 1) (hw : w < u) :
    |(1 - u) / (1 - w) ^ 2| ≤ 1 / (1 - u) := by
  have h1 : 0 < 1 - u := by linarith
  have h3 : 0 < 1 - w := by linarith
  rw [abs_of_nonneg (div_nonneg h1.le (sq_nonneg _)), div_le_div_iff₀ (pow_pos h3 2) h1]
  nlinarith

private theorem measurable_gammaWeight (u : ℝ) :
    Measurable fun w : ℝ => (1 - u) / (1 - w) ^ 2 :=
  measurable_const.div ((measurable_const.sub measurable_id).pow_const 2)

/-- `∫_{(0,u)} c(w) 1{a < w} dw = ∫_{(a,u)} c` for `a ≥ 0`. -/
private theorem integral_Ioo_ite_lt {c : ℝ → ℝ} {a u : ℝ} (ha : 0 ≤ a) :
    ∫ w in Ioo 0 u, (if a < w then c w else 0) = ∫ w in Ioo a u, c w := by
  have h1 : (fun w => if a < w then c w else 0) = (Ioi a).indicator c := by
    funext w
    simp only [indicator_apply, mem_Ioi]
  have h2 : Ioo 0 u ∩ Ioi a = Ioo a u := by
    ext w
    simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
    constructor
    · rintro ⟨⟨-, h2⟩, h3⟩
      exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨ha.trans_lt h1, h2⟩, h1⟩
  rw [h1, setIntegral_indicator measurableSet_Ioi, h2]

/-- `(1 - a) ∫_{(0,u)} (1 - u) (1 - w)^{-2} 1{a < w} dw = (u - a)₊` for `0 ≤ a` and `u < 1`. -/
private theorem one_sub_mul_integral_gammaWeight {a u : ℝ} (ha0 : 0 ≤ a) (hu : u < 1) :
    (1 - a) * ∫ w in Ioo 0 u, (if a < w then (1 - u) / (1 - w) ^ 2 else 0) =
      max (u - a) 0 := by
  rw [integral_Ioo_ite_lt ha0]
  rcases le_or_gt u a with hua | hau
  · rw [Ioo_eq_empty (not_lt.mpr hua), Measure.restrict_empty, integral_zero_measure, mul_zero,
      max_eq_right (by linarith)]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hau.le,
      max_eq_left (by linarith)]
    have h1 : (1 - u) ≠ 0 := by linarith
    have ha1 : (1 - a) ≠ 0 := by linarith
    have hderiv : ∀ w ∈ uIcc a u,
        HasDerivAt (fun w => (1 - u) * (1 - w)⁻¹) ((1 - u) / (1 - w) ^ 2) w := by
      intro w hw
      rw [uIcc_of_le hau.le] at hw
      have hw1 : (1 - w) ≠ 0 := by linarith [hw.2]
      have h := (((hasDerivAt_id' w).const_sub 1).inv hw1).const_mul (1 - u)
      convert h using 1
      ring
    have hcont : ContinuousOn (fun w : ℝ => (1 - u) / (1 - w) ^ 2) (uIcc a u) := by
      refine continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2) ?_
      intro w hw
      rw [uIcc_of_le hau.le] at hw
      have : (1 - w) ≠ 0 := by linarith [hw.2]
      exact pow_ne_zero 2 this
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    field_simp
    ring

end Scalar

/-! ### Linearity of `Γ` and the kernel identity -/

section Kernel

variable {F : ℝ → ℝ}

private theorem monotone_intSurvivalFn_of_isCDF (hF : IsCDF F) : Monotone (intSurvivalFn F) := by
  intro a b hab
  have h := intervalIntegral.integral_nonneg (μ := volume) hab fun t _ => hF.fbar_nonneg t
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable_fbar 0 a)
    (hF.intervalIntegrable_fbar a b)
  simp only [intSurvivalFn]
  linarith

/-- For `u < 1`, `(Γf)(u) = -∫_0^u (1 - u)(1 - w)^{-2} f(k(w)) dw`. -/
theorem gammaFun_eq_neg_integral {k : ℝ → EReal} (f : C(EReal, ℝ)) {u : ℝ} (hu : u < 1) :
    gammaFun k f u = -∫ w in Ioo 0 u, (1 - u) / (1 - w) ^ 2 * f (k w) := by
  simp only [gammaFun, hu, ↓reduceIte]
  rw [← integral_const_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  ring

/-- For `u < 1`, the integrand of `Γf` is integrable on `(0, u)`. -/
theorem integrableOn_gammaWeight_mul (hF : IsCDF F) (f : C(EReal, ℝ)) {u : ℝ} (hu : u < 1) :
    IntegrableOn (fun w => (1 - u) / (1 - w) ^ 2 * f (intSurvivalQuantile F w)) (Ioo 0 u) := by
  have hQ : AEMeasurable (quantileFn F) (volume.restrict (Ioo 0 u)) :=
    hF.aemeasurable_quantileFn.mono_set (Ioo_subset_Ioo_right hu.le)
  have hfk : AEMeasurable (fun w => f (intSurvivalQuantile F w)) (volume.restrict (Ioo 0 u)) :=
    (f.continuous.comp (continuous_coe_real_ereal.comp
      (continuous_intSurvivalFn hF.mono))).measurable.comp_aemeasurable hQ
  have hm : AEStronglyMeasurable (fun w => (1 - u) / (1 - w) ^ 2 * f (intSurvivalQuantile F w))
      (volume.restrict (Ioo 0 u)) :=
    ((measurable_gammaWeight u).aemeasurable.mul hfk).aestronglyMeasurable
  refine Integrable.of_bound hm (1 / (1 - u) * ‖f‖) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
  have h1 : 0 < 1 - u := by linarith
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul (abs_gammaWeight_le hu hw.2) (f.norm_coe_le_norm _) (norm_nonneg _)
    (by positivity)

/-- `Γ(f + g) = Γf + Γg` for `κ = K ∘ Q`. -/
theorem gammaFun_intSurvivalQuantile_add (hF : IsCDF F) (u : ℝ) (f g : C(EReal, ℝ)) :
    gammaFun (intSurvivalQuantile F) (f + g) u =
      gammaFun (intSurvivalQuantile F) f u + gammaFun (intSurvivalQuantile F) g u := by
  by_cases hu : u < 1
  · rw [gammaFun_eq_neg_integral (f + g) hu, gammaFun_eq_neg_integral f hu,
      gammaFun_eq_neg_integral g hu, ← neg_add,
      ← integral_add (integrableOn_gammaWeight_mul hF f hu)
        (integrableOn_gammaWeight_mul hF g hu)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [ContinuousMap.add_apply]
    ring
  · simp only [gammaFun, hu, ↓reduceIte, ContinuousMap.add_apply]
    ring

/-- `Γ(c f) = c Γf` for `κ = K ∘ Q`. -/
theorem gammaFun_intSurvivalQuantile_smul (u : ℝ) (c : ℝ) (f : C(EReal, ℝ)) :
    gammaFun (intSurvivalQuantile F) (c • f) u = c • gammaFun (intSurvivalQuantile F) f u := by
  simp only [smul_eq_mul]
  by_cases hu : u < 1
  · rw [gammaFun_eq_neg_integral _ hu, gammaFun_eq_neg_integral _ hu, mul_neg,
      ← integral_const_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    ring
  · simp only [gammaFun, hu, ↓reduceIte, ContinuousMap.smul_apply, smul_eq_mul]
    ring

/-- `1{t < Q(w)} = 1{F(t) < w}` for `w ∈ (0, 1)`. -/
private theorem indicator_Iio_quantile_eq (hF : IsCDF F) {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1)
    (g : ℝ → ℝ) (t : ℝ) :
    (Iio (quantileFn F w)).indicator g t = if F t < w then g t else 0 := by
  have h : t < quantileFn F w ↔ F t < w := by
    rw [← not_le, ← not_le, hF.quantile_le_iff hw]
  simp only [indicator_apply, mem_Iio, h]

/-- `K(x) ∧ K(q) - 0 ∧ K(q) = ∫_0^x F̄(t) 1{t < q} dt` (oriented). -/
private theorem intSurvivalFn_min_sub_min_zero (hF : IsCDF F) (x q : ℝ) :
    min (intSurvivalFn F x) (intSurvivalFn F q) - min 0 (intSurvivalFn F q) =
      ∫ t in (0 : ℝ)..x, (Iio q).indicator (fun t => 1 - F t) t := by
  have hK0 : intSurvivalFn F 0 = 0 := intervalIntegral.integral_same
  have hmono := monotone_intSurvivalFn_of_isCDF hF
  have h1 : min (intSurvivalFn F x) (intSurvivalFn F q) = intSurvivalFn F (min x q) :=
    hmono.map_min.symm
  have h2 : min 0 (intSurvivalFn F q) = intSurvivalFn F (min 0 q) := by
    rw [hmono.map_min, hK0]
  rw [h1, h2]
  exact integral_min_sub_integral_min hF.intervalIntegrable_fbar x q

/-- Fubini for `(t, w) ↦ g(t) c(w) 1{F(t) < w}` on `[0, x] × (0, u)`. -/
private theorem intervalIntegral_swap_ite {g c : ℝ → ℝ} (hFm : Measurable F) (hg : Measurable g)
    (hc : Measurable c) {Cg Cc u : ℝ} (hgb : ∀ t, |g t| ≤ Cg)
    (hcb : ∀ w ∈ Ioo (0 : ℝ) u, |c w| ≤ Cc) (x : ℝ) :
    ∫ w in Ioo 0 u, c w * ∫ t in (0 : ℝ)..x, (if F t < w then g t else 0) =
      ∫ t in (0 : ℝ)..x, g t * ∫ w in Ioo 0 u, (if F t < w then c w else 0) := by
  have e1 : ∀ w, c w * ∫ t in (0 : ℝ)..x, (if F t < w then g t else 0) =
      ∫ t in (0 : ℝ)..x, (if F t < w then g t * c w else 0) := fun w => by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext t
    split_ifs <;> ring
  have e2 : ∀ t, g t * ∫ w in Ioo 0 u, (if F t < w then c w else 0) =
      ∫ w in Ioo 0 u, (if F t < w then g t * c w else 0) := fun t => by
    rw [← integral_const_mul]
    congr 1
    funext w
    split_ifs <;> ring
  simp_rw [e1, e2]
  have : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) x)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  refine (intervalIntegral_integral_swap ?_).symm
  refine Integrable.of_bound ?_ (Cg * Cc) ?_
  · exact (Measurable.ite (measurableSet_lt (hFm.comp measurable_fst) measurable_snd)
      ((hg.comp measurable_fst).mul (hc.comp measurable_snd)) measurable_const).aestronglyMeasurable
  · filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)]
      with p hp
    have hCg : 0 ≤ Cg := (abs_nonneg _).trans (hgb p.1)
    have hCc : 0 ≤ Cc := (abs_nonneg _).trans (hcb p.2 hp)
    show ‖(if F p.1 < p.2 then g p.1 * c p.2 else 0)‖ ≤ Cg * Cc
    split_ifs
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hgb _) (hcb _ hp) (abs_nonneg _) hCg
    · rw [norm_zero]
      exact mul_nonneg hCg hCc

/-- `∫_0^u (x ∧ Q(v) - 0 ∧ Q(v)) dv = ∫_0^x (u - F(t))₊ dt` for `u ≤ 1`. -/
theorem integral_min_quantile_eq (hF : IsCDF F) (x : ℝ) {u : ℝ} (hu : u ≤ 1) :
    ∫ v in Ioo 0 u, (min x (quantileFn F v) - min 0 (quantileFn F v)) =
      ∫ t in (0 : ℝ)..x, max (u - F t) 0 := by
  calc ∫ v in Ioo 0 u, (min x (quantileFn F v) - min 0 (quantileFn F v))
      = ∫ v in Ioo 0 u, (fun _ => (1 : ℝ)) v *
          ∫ t in (0 : ℝ)..x, (if F t < v then (fun _ => (1 : ℝ)) t else 0) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
        have hv1 : v ∈ Ioo (0 : ℝ) 1 := ⟨hv.1, hv.2.trans_le hu⟩
        try dsimp only
        rw [one_mul, min_sub_min_zero_eq_integral]
        exact intervalIntegral.integral_congr fun t _ => indicator_Iio_quantile_eq hF hv1 _ t
    _ = ∫ t in (0 : ℝ)..x, (fun _ => (1 : ℝ)) t *
          ∫ v in Ioo 0 u, (if F t < v then (fun _ => (1 : ℝ)) v else 0) :=
        intervalIntegral_swap_ite hF.mono.measurable measurable_const measurable_const
          (Cg := 1) (Cc := 1) (fun _ => by simp) (fun _ _ => by simp) x
    _ = ∫ t in (0 : ℝ)..x, max (u - F t) 0 := by
        refine intervalIntegral.integral_congr fun t _ => ?_
        try dsimp only
        rw [one_mul, integral_Ioo_ite_lt (hF.nonneg t), setIntegral_const, smul_eq_mul, mul_one,
          Real.volume_real_Ioo]

/-- `∫_0^u (1 - u)(1 - w)^{-2} (K(x) ∧ κ(w) - 0 ∧ κ(w)) dw = ∫_0^x (u - F(t))₊ dt` for
`u < 1`. -/
theorem integral_gammaWeight_min_intSurvivalFn_eq (hF : IsCDF F) (x : ℝ) {u : ℝ} (hu : u < 1) :
    ∫ w in Ioo 0 u, (1 - u) / (1 - w) ^ 2 *
        (min (intSurvivalFn F x) (intSurvivalFn F (quantileFn F w)) -
          min 0 (intSurvivalFn F (quantileFn F w))) =
      ∫ t in (0 : ℝ)..x, max (u - F t) 0 := by
  calc ∫ w in Ioo 0 u, (1 - u) / (1 - w) ^ 2 *
        (min (intSurvivalFn F x) (intSurvivalFn F (quantileFn F w)) -
          min 0 (intSurvivalFn F (quantileFn F w)))
      = ∫ w in Ioo 0 u, (1 - u) / (1 - w) ^ 2 *
          ∫ t in (0 : ℝ)..x, (if F t < w then 1 - F t else 0) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun w hw => ?_
        have hw1 : w ∈ Ioo (0 : ℝ) 1 := ⟨hw.1, hw.2.trans hu⟩
        rw [intSurvivalFn_min_sub_min_zero hF]
        congr 1
        exact intervalIntegral.integral_congr fun t _ => indicator_Iio_quantile_eq hF hw1 _ t
    _ = ∫ t in (0 : ℝ)..x, (1 - F t) *
          ∫ w in Ioo 0 u, (if F t < w then (1 - u) / (1 - w) ^ 2 else 0) :=
        intervalIntegral_swap_ite hF.mono.measurable hF.measurable_fbar (measurable_gammaWeight u)
          (Cg := 1) (Cc := 1 / (1 - u))
          (fun t => by rw [abs_of_nonneg (hF.fbar_nonneg t)]; exact hF.fbar_le_one t)
          (fun w hw => abs_gammaWeight_le hu hw.2) x
    _ = ∫ t in (0 : ℝ)..x, max (u - F t) 0 :=
        intervalIntegral.integral_congr fun t _ =>
          one_sub_mul_integral_gammaWeight (hF.nonneg t) hu

/-- `(Γ h_·(z))(u) - (Γ h_·(0))(u) = -∫_0^u (1 - u)(1 - w)^{-2} (z ∧ κ(w) - 0 ∧ κ(w)) dw` for
`u < 1`. -/
theorem gammaFun_hC_sub_hC_zero (hF : IsCDF F) (z : ℝ) {u : ℝ} (hu : u < 1) :
    gammaFun (intSurvivalQuantile F) (hC z) u - gammaFun (intSurvivalQuantile F) (hC 0) u =
      -∫ w in Ioo 0 u, (1 - u) / (1 - w) ^ 2 *
        (min z (intSurvivalFn F (quantileFn F w)) -
          min 0 (intSurvivalFn F (quantileFn F w))) := by
  rw [gammaFun_eq_neg_integral _ hu, gammaFun_eq_neg_integral _ hu,
    show ∀ a b : ℝ, -a - -b = -(a - b) from fun a b => by ring,
    ← integral_sub (integrableOn_gammaWeight_mul hF _ hu) (integrableOn_gammaWeight_mul hF _ hu)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [hC_apply, intSurvivalQuantile, hIdx_coe]
  ring

/-- **The kernel identity.** For real `x` and `u < 1`,
`-(Γ h_·(K x))(u) + (Γ h_·(0))(u) = ∫_0^u (x ∧ Q(v) - 0 ∧ Q(v)) dv`. Both sides equal
`∫_0^x (u - F(t))₊ dt`. -/
theorem gammaFun_hC_intSurvivalFn_kernel (hF : IsCDF F) (x : ℝ) {u : ℝ} (hu : u < 1) :
    -gammaFun (intSurvivalQuantile F) (hC (intSurvivalFn F x)) u +
        gammaFun (intSurvivalQuantile F) (hC 0) u =
      ∫ v in Ioo 0 u, (min x (quantileFn F v) - min 0 (quantileFn F v)) := by
  have h := gammaFun_hC_sub_hC_zero hF (intSurvivalFn F x) hu
  rw [integral_min_quantile_eq hF x hu.le, ← integral_gammaWeight_min_intSurvivalFn_eq hF x hu]
  linarith

end Kernel

/-! ### The centering constants -/

section Centering

/-- Fubini on `Ω × (0, u)` under a bound `‖D(ω, w)‖ ≤ a(ω)` with `a` integrable. -/
private theorem integral_swap_Ioo {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {D : Ω → ℝ → ℝ} {u : ℝ}
    (hD : AEStronglyMeasurable (Function.uncurry D) (P.prod (volume.restrict (Ioo 0 u))))
    {a : Ω → ℝ} (ha : Integrable a P) (hb : ∀ ω, ∀ w ∈ Ioo (0 : ℝ) u, ‖D ω w‖ ≤ a ω) :
    Integrable (fun w => ∫ ω, D ω w ∂P) (volume.restrict (Ioo 0 u)) ∧
      ∫ ω, (∫ w in Ioo 0 u, D ω w) ∂P = ∫ w in Ioo 0 u, ∫ ω, D ω w ∂P := by
  have hint : Integrable (Function.uncurry D) (P.prod (volume.restrict (Ioo 0 u))) := by
    refine (ha.comp_fst _).mono' hD ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)]
      with p hp
    exact hb p.1 p.2 hp
  exact ⟨hint.integral_prod_right, integral_integral_swap hint⟩

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Fubini for `(y, v) ↦ y ∧ Q(v) - 0 ∧ Q(v)` on `ℝ × (0, u)` under `μ ⊗ dv`, `u < 1`, when
`E[X₋] < ∞`. -/
theorem integral_min_quantile_swap (hneg : Integrable (fun y => max (-y) 0) μ) {u : ℝ}
    (hu : u < 1) :
    Integrable (fun v => ∫ y, (min y (quantileFn (cdf μ) v) -
        min 0 (quantileFn (cdf μ) v)) ∂μ) (volume.restrict (Ioo 0 u)) ∧
      ∫ y, (∫ v in Ioo 0 u, (min y (quantileFn (cdf μ) v) -
          min 0 (quantileFn (cdf μ) v))) ∂μ =
        ∫ v in Ioo 0 u, ∫ y, (min y (quantileFn (cdf μ) v) -
          min 0 (quantileFn (cdf μ) v)) ∂μ := by
  have hF := isCDF_cdf μ
  have hQ : AEMeasurable (quantileFn (cdf μ)) (volume.restrict (Ioo 0 u)) :=
    hF.aemeasurable_quantileFn.mono_set (Ioo_subset_Ioo_right hu.le)
  have hQ' : AEMeasurable (fun p : ℝ × ℝ => quantileFn (cdf μ) p.2)
      (μ.prod (volume.restrict (Ioo 0 u))) :=
    hQ.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  refine integral_swap_Ioo (((measurable_fst.aemeasurable.min hQ').sub
    (aemeasurable_const.min hQ')).aestronglyMeasurable)
    (hneg.add (integrable_const (max (quantileFn (cdf μ) u) 0))) fun y v hv => ?_
  have hv1 : v ∈ Ioo (0 : ℝ) 1 := ⟨hv.1, hv.2.trans hu⟩
  have hu1 : u ∈ Ioo (0 : ℝ) 1 := ⟨hv.1.trans hv.2, hu⟩
  have hq : quantileFn (cdf μ) v ≤ quantileFn (cdf μ) u :=
    hF.monotoneOn_quantile hv1 hu1 hv.2.le
  rw [Real.norm_eq_abs]
  exact (abs_min_sub_min_zero_le _ _).trans (add_le_add le_rfl (max_le_max hq le_rfl))

/-- The centering constant of `Γ`: for `u < 1`, with `ν = μ ∘ K⁻¹` the law of `K(X)`,
`(Γ E h_·(K(X)))(u) = (Γ h_·(0))(u) - ∫_0^u (∫ (y ∧ Q(v)) dμ(y) - 0 ∧ Q(v)) dv`. -/
theorem gammaFun_meanC_eq (hneg : Integrable (fun y => max (-y) 0) μ)
    (hK : Integrable (intSurvivalFn (cdf μ)) μ) {u : ℝ} (hu : u < 1) :
    gammaFun (intSurvivalQuantile (cdf μ)) (meanC (μ.map (intSurvivalFn (cdf μ)))) u =
      gammaFun (intSurvivalQuantile (cdf μ)) (hC 0) u -
        ∫ v in Ioo 0 u, ∫ y, (min y (quantileFn (cdf μ) v) -
          min 0 (quantileFn (cdf μ) v)) ∂μ := by
  have hF := isCDF_cdf μ
  set K : ℝ → ℝ := intSurvivalFn (cdf μ) with hKdef
  have hKm : Measurable K := (continuous_intSurvivalFn_cdf μ).measurable
  have hyint : ∀ z : ℝ, Integrable (fun y => min (K y) z) μ := fun z =>
    (hK.abs.add (integrable_const (max (-z) 0))).mono'
      (hKm.min measurable_const).aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs]
        exact abs_min_le_abs_add_neg _ _)
  -- the `w`-integrand of `Γ(meanC) - Γ(h_·(0))` is a `μ`-integral
  have e1 : gammaFun (intSurvivalQuantile (cdf μ)) (meanC (μ.map K)) u -
      gammaFun (intSurvivalQuantile (cdf μ)) (hC 0) u =
      -∫ w in Ioo 0 u, ∫ y, (1 - u) / (1 - w) ^ 2 *
        (min (K y) (K (quantileFn (cdf μ) w)) - min 0 (K (quantileFn (cdf μ) w))) ∂μ := by
    rw [gammaFun_eq_neg_integral _ hu, gammaFun_eq_neg_integral _ hu,
      show ∀ a b : ℝ, -a - -b = -(a - b) from fun a b => by ring,
      ← integral_sub (integrableOn_gammaWeight_mul hF _ hu) (integrableOn_gammaWeight_mul hF _ hu)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [meanC_map hK hKm, hC_apply, intSurvivalQuantile, hIdx_coe]
    rw [integral_const_mul, integral_sub (hyint _) (integrable_const _),
      integral_sub (hyint _) (integrable_const _), integral_const, integral_const]
    simp only [probReal_univ, one_smul]
    ring
  -- Fubini on `ℝ × (0, u)` for the `Γ` side
  have hQ : AEMeasurable (quantileFn (cdf μ)) (volume.restrict (Ioo 0 u)) :=
    hF.aemeasurable_quantileFn.mono_set (Ioo_subset_Ioo_right hu.le)
  have hKQ : AEMeasurable (fun p : ℝ × ℝ => K (quantileFn (cdf μ) p.2))
      (μ.prod (volume.restrict (Ioo 0 u))) :=
    (hKm.comp_aemeasurable hQ).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd
  have hD1 : AEStronglyMeasurable (Function.uncurry fun y w => (1 - u) / (1 - w) ^ 2 *
      (min (K y) (K (quantileFn (cdf μ) w)) - min 0 (K (quantileFn (cdf μ) w))))
      (μ.prod (volume.restrict (Ioo 0 u))) :=
    (((measurable_gammaWeight u).comp measurable_snd).aemeasurable.mul
      (((hKm.comp measurable_fst).aemeasurable.min hKQ).sub
        (aemeasurable_const.min hKQ))).aestronglyMeasurable
  have hb1 : ∀ y, ∀ w ∈ Ioo (0 : ℝ) u, ‖(1 - u) / (1 - w) ^ 2 *
      (min (K y) (K (quantileFn (cdf μ) w)) - min 0 (K (quantileFn (cdf μ) w)))‖ ≤
      1 / (1 - u) * |K y| := fun y w hw => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (abs_gammaWeight_le hu hw.2) (abs_min_sub_min_zero_le_abs _ _)
      (abs_nonneg _) ((abs_nonneg _).trans (abs_gammaWeight_le hu hw.2))
  have hswap1 := (integral_swap_Ioo hD1 (hK.abs.const_mul (1 / (1 - u))) hb1).2
  have hswap2 := (integral_min_quantile_swap hneg hu).2
  -- the pointwise kernel identity
  have hker : ∀ y, ∫ w in Ioo 0 u, (1 - u) / (1 - w) ^ 2 *
      (min (K y) (K (quantileFn (cdf μ) w)) - min 0 (K (quantileFn (cdf μ) w))) =
      ∫ v in Ioo 0 u, (min y (quantileFn (cdf μ) v) - min 0 (quantileFn (cdf μ) v)) :=
      fun y => by
    rw [integral_gammaWeight_min_intSurvivalFn_eq hF _ hu, integral_min_quantile_eq hF _ hu.le]
  simp_rw [hker] at hswap1
  linarith [e1, hswap1, hswap2]

/-- `∫_0^u ψ_x = ∫_0^u (x ∧ Q - 0 ∧ Q) - ∫_0^u (∫ (y ∧ Q) dμ(y) - 0 ∧ Q)` for `u < 1`. -/
theorem integral_psiL_eq (hneg : Integrable (fun y => max (-y) 0) μ) (x : ℝ) {u : ℝ}
    (hu : u < 1) :
    ∫ v in Ioo 0 u, psiL μ x v =
      (∫ v in Ioo 0 u, (min x (quantileFn (cdf μ) v) - min 0 (quantileFn (cdf μ) v))) -
        ∫ v in Ioo 0 u, ∫ y, (min y (quantileFn (cdf μ) v) -
          min 0 (quantileFn (cdf μ) v)) ∂μ := by
  have hF := isCDF_cdf μ
  have hQ : AEMeasurable (quantileFn (cdf μ)) (volume.restrict (Ioo 0 u)) :=
    hF.aemeasurable_quantileFn.mono_set (Ioo_subset_Ioo_right hu.le)
  have hI1 : IntegrableOn (fun v => min x (quantileFn (cdf μ) v) -
      min 0 (quantileFn (cdf μ) v)) (Ioo 0 u) := by
    have hm' : AEMeasurable (fun v => min x (quantileFn (cdf μ) v) -
        min 0 (quantileFn (cdf μ) v)) (volume.restrict (Ioo 0 u)) :=
      ((aemeasurable_const : AEMeasurable (fun _ : ℝ => x) _).min hQ).sub
        ((aemeasurable_const : AEMeasurable (fun _ : ℝ => (0 : ℝ)) _).min hQ)
    refine Integrable.of_bound hm'.aestronglyMeasurable
      (max (-x) 0 + max (quantileFn (cdf μ) u) 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have hv1 : v ∈ Ioo (0 : ℝ) 1 := ⟨hv.1, hv.2.trans hu⟩
    have hu1 : u ∈ Ioo (0 : ℝ) 1 := ⟨hv.1.trans hv.2, hu⟩
    have hq : quantileFn (cdf μ) v ≤ quantileFn (cdf μ) u :=
      hF.monotoneOn_quantile hv1 hu1 hv.2.le
    rw [Real.norm_eq_abs]
    exact (abs_min_sub_min_zero_le _ _).trans (add_le_add le_rfl (max_le_max hq le_rfl))
  rw [← integral_sub hI1 (integral_min_quantile_swap hneg hu).1]
  refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
  have hv1 : v ∈ Ioo (0 : ℝ) 1 := ⟨hv.1, hv.2.trans hu⟩
  rw [psiL_of_mem hv1, integral_sub (integral_min_eq hneg _).1 (integrable_const _),
    integral_const]
  simp only [probReal_univ, one_smul]
  ring

end Centering

/-! ### `Γ` of the empirical primitive of `K(x_i)` is the primitive of the linear part -/

section Main

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- **`Γ` maps the empirical primitive of `K(x_i)` to the primitive of the linear part.** Under
(W), for all data `x`, every `n` and `u ∈ [0, 1)`, with `z_i = K(x_i)` and `J𝔽_n` the primitive
of the empirical process of the `z_i` centred at the law `μ ∘ K⁻¹` of `K(X)`,
`(Γ J𝔽_n)(u) = ∫_0^u n^{-1/2} ∑_{i<n} ψ_{x_i}`. -/
theorem gammaFun_empPrim_eq_primL1_linL1 (hW : CondW μ) (x : ℕ → ℝ) (n : ℕ)
    (u : unitInterval) (hu : (u : ℝ) < 1) :
    gammaFun (intSurvivalQuantile (cdf μ))
        (empPrim (μ.map (intSurvivalFn (cdf μ))) (fun i => intSurvivalFn (cdf μ) (x i)) n) u =
      primL1 (linL1 μ x n) u := by
  have hF := isCDF_cdf μ
  have hK := integrable_intSurvivalFn hW
  set κ := intSurvivalQuantile (cdf μ) with hκ
  set L : C(EReal, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => gammaFun κ f u
      map_add' := gammaFun_intSurvivalQuantile_add hF u
      map_smul' := gammaFun_intSurvivalQuantile_smul u } with hLdef
  have hL : gammaFun κ
      (empPrim (μ.map (intSurvivalFn (cdf μ))) (fun i => intSurvivalFn (cdf μ) (x i)) n) u =
      -((√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n,
        (gammaFun κ (hC (intSurvivalFn (cdf μ) (x i))) u -
          gammaFun κ (meanC (μ.map (intSurvivalFn (cdf μ)))) u)) := by
    change L _ = _
    rw [empPrim, map_neg, map_smul, map_sum, smul_eq_mul]
    simp only [map_sub]
    rfl
  have hR : primL1 (linL1 μ x n) u =
      (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, ∫ v in Ioo 0 (u : ℝ), psiL μ (x i) v := by
    rw [linL1_eq hW, map_smul, map_sum, ContinuousMap.smul_apply, ContinuousMap.coe_sum,
      Finset.sum_apply, smul_eq_mul]
    simp only [primL1_toLp]
  have h1 : ∀ i, gammaFun κ (hC (intSurvivalFn (cdf μ) (x i))) u =
      gammaFun κ (hC 0) u -
        ∫ v in Ioo 0 (u : ℝ), (min (x i) (quantileFn (cdf μ) v) -
          min 0 (quantileFn (cdf μ) v)) := fun i => by
    have := gammaFun_hC_intSurvivalFn_kernel hF (x i) hu
    linarith
  have h2 := gammaFun_meanC_eq hW.1 hK hu
  have h3 : ∀ i, ∫ v in Ioo 0 (u : ℝ), psiL μ (x i) v = _ := fun i =>
    integral_psiL_eq hW.1 (x i) hu
  rw [hL, hR, h2]
  simp only [h1, h3]
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end Main

/-- `primL1` is `1`-Lipschitz. -/
theorem lipschitzWith_primL1 : LipschitzWith 1 primL1 :=
  LipschitzWith.of_dist_le_mul fun f g => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul]
    exact norm_primL1_apply_le _

end QuantileProcess.IntegratedQuantile
