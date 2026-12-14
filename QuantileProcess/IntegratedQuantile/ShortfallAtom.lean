/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.EfficiencyWIntegral

/-!
# Expected shortfall at an atom of the quantile

Fix `α ∈ (0, 1)`, let `P` put mass `α` at `0` and `1 - α` at `1` (`twoPoint α`), so `Q_P` jumps
at `α`; put `c = α(1 - α)` and `h = 1{x = 0} - α` (`atomScore α`), bounded with `Ph = 0` and
`Ph² = c`.
* (a) the integral-norm efficiency theorem (`efficiency_integral_reg`) applies: `GL_n` is
  efficient in `L¹(0, 1)` and in `A(0, 1)`.
* (b) `√n (GL_{P_{n,sh}}(α) - GL_P(α)) = (-sc)₊` for all large `n`, which is not linear in `s`, so
  `R ↦ GL_R(α)` is not differentiable along bounded tilts at `P`.
* (c) under `P_{n,sh}ⁿ`, `√n (GL_n(α) - GL_{P_{n,sh}}(α)) ⇝ (N - sc)₊ - (-sc)₊` with `N ~ N(0, c)`;
  the limit law depends on `s`, so `GL_n(α)` is not regular at `P`.

Part (c) uses the central limit theorem for the binomial proportion under `P_{n,sh}ⁿ`; it is
obtained here from Le Cam's third lemma (proved as `leCamThird`) and local asymptotic normality
(`lan_expansion`), in place of the Lindeberg–Feller theorem.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core QuantileProcess.External

/-- The law with mass `α` at `0` and `1 - α` at `1`. -/
noncomputable def twoPoint (α : ℝ) : Measure ℝ :=
  ENNReal.ofReal α • Measure.dirac 0 + ENNReal.ofReal (1 - α) • Measure.dirac 1

/-- The score `h = 1{x = 0} - α`. -/
noncomputable def atomScore (α : ℝ) (x : ℝ) : ℝ := (if x = 0 then 1 else 0) - α

/-! ### The two-point laws -/

theorem shortfallAtom_apply (p : ℝ) (S : Set ℝ) : twoPoint p S =
    ENNReal.ofReal p * S.indicator 1 0 + ENNReal.ofReal (1 - p) * S.indicator 1 1 := by
  simp [twoPoint, Measure.dirac_apply]

theorem shortfallAtom_real {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Set ℝ) :
    (twoPoint p).real S = p * S.indicator 1 0 + (1 - p) * S.indicator 1 1 := by
  rw [measureReal_def, shortfallAtom_apply]
  have hq : 0 ≤ 1 - p := by linarith
  by_cases h0 : (0 : ℝ) ∈ S <;> by_cases h1 : (1 : ℝ) ∈ S <;>
    simp [h0, h1, ENNReal.toReal_add, hp0, hq]

theorem shortfallAtom_real_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : (twoPoint p).real {0} = p := by
  rw [shortfallAtom_real hp0 hp1]
  simp

theorem shortfallAtom_isProb {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : IsProbabilityMeasure (twoPoint p) := by
  constructor
  rw [shortfallAtom_apply]
  simp only [mem_univ, indicator_of_mem, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add hp0 (by linarith)]
  simp

theorem shortfallAtom_integral {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : ℝ → ℝ) :
    ∫ x, f x ∂(twoPoint p) = p * f 0 + (1 - p) * f 1 := by
  have hi : ∀ a c : ℝ, Integrable f (ENNReal.ofReal c • Measure.dirac a) := fun a c =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [twoPoint, integral_add_measure (hi 0 p) (hi 1 (1 - p)), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal hp0,
    ENNReal.toReal_ofReal (by linarith), smul_eq_mul, smul_eq_mul]

theorem shortfallAtom_ae (p : ℝ) : ∀ᵐ x ∂(twoPoint p), x = 0 ∨ x = 1 := by
  rw [ae_iff, shortfallAtom_apply]
  simp

theorem shortfallAtom_ae_sample (p : ℝ) (n : ℕ) :
    ∀ᵐ x ∂(sampleLaw (twoPoint p) n), ∀ i, x i = 0 ∨ x i = 1 := by
  have : IsFiniteMeasure (twoPoint p) := ⟨by rw [shortfallAtom_apply]; simp⟩
  rw [ae_all_iff]
  intro i
  unfold sampleLaw
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => twoPoint p) (i := i)).eventually
    (shortfallAtom_ae p)

/-! ### Distribution functions and quantiles -/

/-- The distribution function of the law with mass `p` at `0` and `1 - p` at `1`. -/
noncomputable def shortfallAtom_G (p t : ℝ) : ℝ := if t < 0 then 0 else if t < 1 then p else 1

theorem shortfallAtom_cdf {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : cdf (twoPoint p) = shortfallAtom_G p := by
  funext t
  have := shortfallAtom_isProb hp0 hp1
  rw [cdf_eq_real, shortfallAtom_real hp0 hp1]
  unfold shortfallAtom_G
  split_ifs with h1 h2
  · simp [not_le.mpr h1, not_le.mpr (h1.trans one_pos)]
  · simp [not_lt.mp h1, not_le.mpr h2]
  · simp [not_lt.mp h2, (zero_le_one.trans (not_lt.mp h2))]

theorem shortfallAtom_quantile {p v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) :
    quantileFn (shortfallAtom_G p) v = if v ≤ p then 0 else 1 := by
  unfold quantileFn
  split_ifs with hvp
  · have e : {x | v ≤ shortfallAtom_G p x} = Ici 0 := by
      ext x
      simp only [mem_ofPred_eq, mem_Ici, shortfallAtom_G]
      split_ifs with h1 h2 <;> constructor <;> intro h <;> linarith
    rw [e, csInf_Ici]
  · have e : {x | v ≤ shortfallAtom_G p x} = Ici 1 := by
      ext x
      simp only [mem_ofPred_eq, mem_Ici, shortfallAtom_G]
      split_ifs with h1 h2 <;> constructor <;> intro h <;> linarith
    rw [e, csInf_Ici]

theorem shortfallAtom_intQuantileFn {p a : ℝ} (hp0 : 0 ≤ p) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    intQuantileFn (shortfallAtom_G p) a = max (a - p) 0 := by
  unfold intQuantileFn
  rw [intervalIntegral.integral_of_le ha0.le,
    setIntegral_congr_fun measurableSet_Ioc (g := (Ioi p).indicator 1) fun v hv => ?_]
  · rw [integral_indicator_one measurableSet_Ioi, measureReal_restrict_apply measurableSet_Ioi]
    have e : Ioi p ∩ Ioc 0 a = Ioc p a := by
      ext v
      simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
      constructor
      · rintro ⟨h1, -, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨h1, hp0.trans_lt h1, h3⟩
    rw [e, measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal']
  · rw [shortfallAtom_quantile hv.1 (hv.2.trans ha1)]
    by_cases h : v ≤ p
    · simp [h]
    · simp [not_le.mp h, h]

/-! ### The empirical distribution function of a `{0, 1}` sample -/

/-- The fraction of zeros in the sample. -/
noncomputable def shortfallAtom_frac (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, if x i = 0 then 1 else 0

theorem shortfallAtom_measurable_frac (n : ℕ) : Measurable (shortfallAtom_frac n) := by
  unfold shortfallAtom_frac
  exact measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    Measurable.ite ((measurableSet_singleton (0 : ℝ)).preimage (measurable_pi_apply i))
      measurable_const measurable_const)

theorem shortfallAtom_frac_range (n : ℕ) (x : Fin n → ℝ) :
    shortfallAtom_frac n x = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if finSeq x i = 0 then 1 else 0 := by
  rw [shortfallAtom_frac, ← Fin.sum_univ_eq_sum_range (fun i => if finSeq x i = 0 then (1 : ℝ) else 0) n]
  simp [finSeq]

theorem shortfallAtom_frac_mem {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) : 0 ≤ shortfallAtom_frac n x ∧ shortfallAtom_frac n x ≤ 1 := by
  have hs0 : 0 ≤ ∑ i, (if x i = 0 then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
  have hs1 : ∑ i, (if x i = 0 then (1 : ℝ) else 0) ≤ n := by
    calc _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num
      _ = n := by simp
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨mul_nonneg (inv_nonneg.mpr hn'.le) hs0, ?_⟩
  rw [shortfallAtom_frac, inv_mul_le_iff₀ hn']
  linarith

theorem shortfallAtom_empCdf {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : ∀ i, x i = 0 ∨ x i = 1) :
    empCdf (finSeq x) n = shortfallAtom_G (shortfallAtom_frac n x) := by
  have hm : ∀ i < n, finSeq x i = 0 ∨ finSeq x i = 1 := fun i hi => by
    simp only [finSeq, hi, ↓reduceDIte]
    exact hx _
  funext t
  unfold shortfallAtom_G
  split_ifs with h1 h2
  · exact empCdf_eq_zero_of_lt fun i hi => by
      rcases hm i hi with h | h <;> rw [h] <;> linarith
  · rw [shortfallAtom_frac_range, empCdf]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rcases hm i (Finset.mem_range.mp hi) with h | h <;> rw [h]
    · simp [not_lt.mp h1]
    · simp [not_le.mpr h2]
  · exact empCdf_eq_one_of_le hn fun i hi => by
      rcases hm i hi with h | h <;> rw [h] <;> linarith

/-! ### The score and the tilts -/

theorem shortfallAtom_measurable_atomScore {α : ℝ} : Measurable (atomScore α) :=
  (Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const).sub
    measurable_const

theorem shortfallAtom_atomScore_abs {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (x : ℝ) : |atomScore α x| ≤ 1 := by
  unfold atomScore
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem shortfallAtom_bddScore {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (s : ℝ) :
    BddScore (twoPoint α) (s • atomScore α) := by
  refine ⟨shortfallAtom_measurable_atomScore.const_smul s, ⟨|s|, fun x => ?_⟩, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg s) (shortfallAtom_atomScore_abs hα0 hα1 x)
  · rw [shortfallAtom_integral hα0 hα1]
    simp [atomScore]
    ring

theorem shortfallAtom_tilt {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (s t : ℝ) :
    tilt (twoPoint α) (s • atomScore α) t = twoPoint (α + t * s * (α * (1 - α))) := by
  unfold tilt twoPoint
  rw [withDensity_add_measure, withDensity_smul_measure, withDensity_smul_measure,
    dirac_withDensity, dirac_withDensity, smul_smul, smul_smul]
  simp only [Pi.smul_apply, atomScore, smul_eq_mul]
  simp only [↓reduceIte, one_ne_zero, zero_sub, mul_neg]
  have e1 : ENNReal.ofReal α * ENNReal.ofReal (1 + t * (s * (1 - α))) =
      ENNReal.ofReal (α + t * s * (α * (1 - α))) := by
    rw [← ENNReal.ofReal_mul hα0]
    congr 1
    ring
  have e2 : ENNReal.ofReal (1 - α) * ENNReal.ofReal (1 + -(t * (s * α))) =
      ENNReal.ofReal (1 - (α + t * s * (α * (1 - α)))) := by
    rw [← ENNReal.ofReal_mul (by linarith)]
    congr 1
    ring
  rw [e1, e2]

theorem shortfallAtom_pathLaw {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (s : ℝ) : ∀ᶠ n : ℕ in atTop,
    0 < n ∧ pathLaw (twoPoint α) (s • atomScore α) n =
      twoPoint (α + (√(n : ℝ))⁻¹ * s * (α * (1 - α))) ∧
    0 ≤ α + (√(n : ℝ))⁻¹ * s * (α * (1 - α)) ∧ α + (√(n : ℝ))⁻¹ * s * (α * (1 - α)) ≤ 1 := by
  have hα0 := hα.1.le
  have hα1 := hα.2.le
  have := shortfallAtom_isProb hα0 hα1
  have hh := shortfallAtom_bddScore hα0 hα1 s
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
      (supNorm (s • atomScore α) ^ 2)] with n hn0 hn
  have p0 := asympLin_one_add_pos hh hn 0
  have p1 := asympLin_one_add_pos hh hn 1
  simp only [Pi.smul_apply, atomScore, smul_eq_mul, ↓reduceIte, one_ne_zero, zero_sub,
    mul_neg] at p0 p1
  set t := (√(n : ℝ))⁻¹
  have e0 : α + t * s * (α * (1 - α)) = α * (1 + t * (s * (1 - α))) := by ring
  have e1 : 1 - (α + t * s * (α * (1 - α))) = (1 - α) * (1 + -(t * (s * α))) := by ring
  refine ⟨hn0, ?_, ?_, ?_⟩
  · rw [pathLaw_eq_tilt hh hn, shortfallAtom_tilt hα0 hα1]
  · rw [e0]
    exact mul_nonneg hα0 p0.le
  · have : 0 ≤ (1 - α) * (1 + -(t * (s * α))) := mul_nonneg (by linarith) p1.le
    linarith

theorem shortfallAtom_key {α s p π r : ℝ} (hr : 0 < r) (hπ : π = α + r⁻¹ * s * (α * (1 - α))) :
    r * (max (α - p) 0 - max (α - π) 0) =
      max (-(r * (p - π)) - s * (α * (1 - α))) 0 - max (-(s * (α * (1 - α)))) 0 := by
  have e1 : r * (α - p) = -(r * (p - π)) - s * (α * (1 - α)) := by
    subst hπ
    field_simp
    ring
  have e2 : r * (α - π) = -(s * (α * (1 - α))) := by
    subst hπ
    field_simp
    ring
  rw [mul_sub, mul_max_of_nonneg _ _ hr.le, mul_max_of_nonneg _ _ hr.le, mul_zero, e1, e2]

/-! ### (b) -/

theorem shortfallAtom_part_b {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (s : ℝ) : ∀ᶠ n : ℕ in atTop,
    √(n : ℝ) * (intQuantileFn (cdf (pathLaw (twoPoint α) (s • atomScore α) n)) α -
      intQuantileFn (cdf (twoPoint α)) α) = max (-(s * (α * (1 - α)))) 0 := by
  have hα0 := hα.1.le
  have hα1 := hα.2.le
  filter_upwards [shortfallAtom_pathLaw hα s] with n ⟨hn0, hP, hp0, hp1⟩
  have hr : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn0)
  rw [hP, shortfallAtom_cdf hp0 hp1, shortfallAtom_cdf hα0 hα1, shortfallAtom_intQuantileFn hp0 hα.1 hα1,
    shortfallAtom_intQuantileFn hα0 hα.1 hα1]
  rw [sub_self, max_self, sub_zero, mul_max_of_nonneg _ _ hr.le, mul_zero]
  congr 1
  field_simp
  ring

theorem shortfallAtom_not_diff {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) : ¬ ∃ θdot : (ℝ → ℝ) → ℝ,
    DiffAlongTilts (twoPoint α) (fun R => intQuantileFn (cdf R) α) θdot := by
  rintro ⟨θdot, hd⟩
  have hsmul := hd.2.1
  have hα0 := hα.1.le
  have hα1 := hα.2.le
  have hc : 0 < α * (1 - α) := mul_pos hα.1 (by linarith [hα.2])
  have := shortfallAtom_isProb hα0 hα1
  have key : ∀ s : ℝ, θdot (s • atomScore α) = max (-(s * (α * (1 - α)))) 0 := fun s => by
    have hseq := hd.tendsto_pathLaw (shortfallAtom_bddScore hα0 hα1 s)
    simp only [smul_eq_mul] at hseq
    exact tendsto_nhds_unique hseq (tendsto_const_nhds.congr'
      ((shortfallAtom_part_b hα s).mono fun n hn => hn.symm))
  have h3 := hsmul (-1) (1 • atomScore α) (shortfallAtom_bddScore hα0 hα1 1)
  rw [smul_smul, mul_one, key, key, smul_eq_mul] at h3
  have e1 : max (-(1 * (α * (1 - α)))) 0 = 0 := max_eq_right (by linarith)
  have e2 : max (-(-1 * (α * (1 - α)))) 0 = α * (1 - α) := by
    rw [max_eq_left] <;> linarith
  rw [e1, e2] at h3
  linarith


/-! ### (c) -/

theorem shortfallAtom_integral_atomScore {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∫ x, atomScore α x ∂(twoPoint α) = 0 := by
  rw [shortfallAtom_integral hα0 hα1]
  simp [atomScore]
  ring

theorem shortfallAtom_integral_atomScore_sq {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∫ x, atomScore α x ^ 2 ∂(twoPoint α) = α * (1 - α) := by
  rw [shortfallAtom_integral hα0 hα1]
  simp [atomScore]
  ring

theorem shortfallAtom_lin {α : ℝ} (n : ℕ) (x : Fin n → ℝ) :
    √(n : ℝ) • (shortfallAtom_frac n x - α) - (√(n : ℝ))⁻¹ • ∑ i, atomScore α (x i) = 0 := by
  simp only [smul_eq_mul, shortfallAtom_frac, atomScore, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hs : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hsq : (n : ℝ) = √(n : ℝ) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg n)).symm
    set r := √(n : ℝ)
    rw [hsq]
    field_simp
    ring

/-- `√n (p̂_n - P_{n,sh}{0}) ⇝ N(0, c)` under `P_{n,sh}ⁿ`. -/
theorem shortfallAtom_Z {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    [IsProbabilityMeasure (twoPoint α)] (s : ℝ) :
    TendstoInDistribution (fun (n : ℕ) (x : Fin n → ℝ) =>
      √(n : ℝ) • (shortfallAtom_frac n x - (pathLaw (twoPoint α) (s • atomScore α) n).real {0}))
      atTop id (fun n => sampleLaw (pathLaw (twoPoint α) (s • atomScore α) n) n)
      (gaussianReal 0 (α * (1 - α)).toNNReal) := by
  have hα0 := hα.1.le
  have hα1 := hα.2.le
  have hψm := shortfallAtom_measurable_atomScore (α := α)
  have hψ2 : MemLp (atomScore α) 2 (twoPoint α) :=
    MemLp.of_bound hψm.aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact shortfallAtom_atomScore_abs hα0 hα1 x)
  have hψ0 := shortfallAtom_integral_atomScore hα0 hα1
  have hψsq := shortfallAtom_integral_atomScore_sq hα0 hα1
  have hθP : (twoPoint α).real {0} = α := shortfallAtom_real_zero hα0 hα1
  refine asympLin_regular (B := ℝ) (fun R => R.real {0}) hψm hψ2 hψ0 shortfallAtom_frac shortfallAtom_measurable_frac
    ?_ _ ?_ ?_ (shortfallAtom_bddScore hα0 hα1 s) ?_
  · intro ε hε
    have he : ∀ n : ℕ, {x : Fin n → ℝ | ε ≤ ‖√(n : ℝ) • (shortfallAtom_frac n x - (twoPoint α).real {0}) -
        (√(n : ℝ))⁻¹ • ∑ i, atomScore α (x i)‖} = ∅ := by
      intro n
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      rw [hθP, shortfallAtom_lin n x, norm_zero]
      exact hε
    simp only [he, measure_empty]
    exact tendsto_const_nhds
  · have := asympLin_clt_sample (P := twoPoint α) (atomScore α) hψm hψ2 hψ0
    rw [hψsq] at this
    exact this
  · intro b
    have hb : ∀ y : ℝ, b y = b 1 * y := fun y => by
      calc b y = b (y • (1 : ℝ)) := by rw [smul_eq_mul, mul_one]
        _ = y • b 1 := map_smul b y 1
        _ = b 1 * y := by rw [smul_eq_mul, mul_comm]
    have hbf : (⇑b) = fun y => b 1 * y := funext hb
    have hint : ∫ x, b (atomScore α x) ^ 2 ∂(twoPoint α) = b 1 ^ 2 * (α * (1 - α)) := by
      have e : (fun x => b (atomScore α x) ^ 2) = fun x => b 1 ^ 2 * atomScore α x ^ 2 :=
        funext fun x => by rw [hb (atomScore α x), mul_pow]
      rw [e, integral_const_mul, hψsq]
    rw [hint, hbf, gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    have hc : 0 ≤ α * (1 - α) := mul_nonneg hα0 (by linarith)
    simp [Real.coe_toNNReal _ hc, Real.coe_toNNReal _ (mul_nonneg (sq_nonneg (b 1)) hc)]
  · have hlim : ∫ x, (s • atomScore α) x • atomScore α x ∂(twoPoint α) =
        s * (α * (1 - α)) := by
      rw [shortfallAtom_integral hα0 hα1]
      simp [atomScore]
      ring
    rw [hlim]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [shortfallAtom_pathLaw hα s] with n ⟨hn0, hP, hp0, hp1⟩
    have hr : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn0)
    show _ = √(n : ℝ) • ((pathLaw (twoPoint α) (s • atomScore α) n).real {0} -
      (twoPoint α).real {0})
    rw [hP, shortfallAtom_real_zero hp0 hp1, hθP, smul_eq_mul]
    field_simp
    ring

theorem shortfallAtom_identity {α s : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {n : ℕ} (hn0 : 0 < n) {π : ℝ}
    (hπ : π = α + (√(n : ℝ))⁻¹ * s * (α * (1 - α))) (hp0 : 0 ≤ π) (hp1 : π ≤ 1)
    {x : Fin n → ℝ} (hx : ∀ i, x i = 0 ∨ x i = 1) :
    √(n : ℝ) * (intQuantileFn (empCdf (finSeq x) n) α - intQuantileFn (cdf (twoPoint π)) α) =
      max (-(√(n : ℝ) • (shortfallAtom_frac n x - (twoPoint π).real {0})) - s * (α * (1 - α))) 0 -
        max (-(s * (α * (1 - α)))) 0 := by
  have hr : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn0)
  rw [shortfallAtom_empCdf hn0 hx, shortfallAtom_cdf hp0 hp1, shortfallAtom_intQuantileFn (shortfallAtom_frac_mem hn0 x).1 hα.1 hα.2.le,
    shortfallAtom_intQuantileFn hp0 hα.1 hα.2.le, shortfallAtom_real_zero hp0 hp1, smul_eq_mul]
  exact shortfallAtom_key hr hπ

theorem shortfallAtom_continuous_est {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    Continuous fun x : Fin n → ℝ => intQuantileFn (empCdf (finSeq x) n) α :=
  (continuous_eval_const (⟨α, hα.1.le, hα.2.le⟩ : unitInterval)).comp
    ((continuous_empIntQuantileC n).comp (Core.continuous_finSeq n))

/-- Part (c): the local limit. -/
theorem shortfallAtom_tendsto_c {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    [IsProbabilityMeasure (twoPoint α)] (s : ℝ) :
    TendstoInDistribution (fun (n : ℕ) (x : Fin n → ℝ) =>
          √(n : ℝ) * (intQuantileFn (empCdf (finSeq x) n) α -
            intQuantileFn (cdf (pathLaw (twoPoint α) (s • atomScore α) n)) α))
        atTop id (fun n => sampleLaw (pathLaw (twoPoint α) (s • atomScore α) n) n)
        ((gaussianReal 0 (α * (1 - α)).toNNReal).map
          fun z => max (z - s * (α * (1 - α))) 0 - max (-(s * (α * (1 - α)))) 0) := by
  have hgc : Continuous fun z : ℝ => max (z - s * (α * (1 - α))) 0 -
      max (-(s * (α * (1 - α)))) 0 := by fun_prop
  have hφc : Continuous fun z : ℝ => max (-z - s * (α * (1 - α))) 0 -
      max (-(s * (α * (1 - α)))) 0 := by fun_prop
  have h1 := (shortfallAtom_Z hα s).continuous_comp hφc
  have hYm : ∀ n, AEMeasurable (fun x : Fin n → ℝ => √(n : ℝ) *
      (intQuantileFn (empCdf (finSeq x) n) α -
        intQuantileFn (cdf (pathLaw (twoPoint α) (s • atomScore α) n)) α))
      (sampleLaw (pathLaw (twoPoint α) (s • atomScore α) n) n) := fun n =>
    (continuous_const.mul ((shortfallAtom_continuous_est hα n).sub continuous_const)).measurable.aemeasurable
  have h2 := asympLin_tendstoInDistribution_of_sub _ _ h1 ?_ hYm
  · have : IsProbabilityMeasure ((gaussianReal 0 (α * (1 - α)).toNNReal).map
        fun z => max (z - s * (α * (1 - α))) 0 - max (-(s * (α * (1 - α)))) 0) :=
      (Measure.isProbabilityMeasure_map_iff hgc.measurable.aemeasurable).mpr inferInstance
    refine asympLin_tendstoInDistribution_id ?_ h2
    have e : ((fun z : ℝ => max (-z - s * (α * (1 - α))) 0 - max (-(s * (α * (1 - α)))) 0) ∘
        id) = (fun z : ℝ => max (z - s * (α * (1 - α))) 0 - max (-(s * (α * (1 - α)))) 0) ∘
        fun z => -z := rfl
    rw [e, ← Measure.map_map hgc.measurable measurable_neg, gaussianReal_map_neg, neg_zero]
  · intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [shortfallAtom_pathLaw hα s] with n ⟨hn0, hP, hp0, hp1⟩
    symm
    rw [hP]
    refine measure_mono_null (fun x hx => ?_) (ae_iff.mp (shortfallAtom_ae_sample _ n))
    simp only [mem_ofPred_eq, Function.comp_apply] at hx ⊢
    intro hall
    rw [shortfallAtom_identity hα hn0 rfl hp0 hp1 hall, sub_self, norm_zero] at hx
    linarith

theorem shortfallAtom_not_regular {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    [IsProbabilityMeasure (twoPoint α)] (L : Measure ℝ) [IsProbabilityMeasure L] :
    ¬ IsRegular (twoPoint α) (fun R => intQuantileFn (cdf R) α)
      (fun n x => intQuantileFn (empCdf (finSeq x) n) α) L := by
  rintro ⟨-, hreg⟩
  have hα0 := hα.1.le
  have hα1 := hα.2.le
  have hc : 0 < α * (1 - α) := mul_pos hα.1 (by linarith [hα.2])
  have hlaw : ∀ s : ℝ, L = (gaussianReal 0 (α * (1 - α)).toNNReal).map
      (fun z => max (z - s * (α * (1 - α))) 0 - max (-(s * (α * (1 - α)))) 0) := fun s => by
    have := tendstoInDistribution_unique _ (hreg _ (shortfallAtom_bddScore hα0 hα1 s))
      (shortfallAtom_tendsto_c hα s)
    simpa using this
  have e := (hlaw 0).symm.trans (hlaw 1)
  have hm : ∀ s : ℝ, Measurable (fun z : ℝ => max (z - s * (α * (1 - α))) 0 -
      max (-(s * (α * (1 - α)))) 0) := fun s => by fun_prop
  have h0 := congrArg (fun μ : Measure ℝ => μ (Iic 0)) e
  rw [Measure.map_apply (hm 0) measurableSet_Iic, Measure.map_apply (hm 1) measurableSet_Iic]
    at h0
  have p0 : (fun z : ℝ => max (z - 0 * (α * (1 - α))) 0 - max (-(0 * (α * (1 - α)))) 0) ⁻¹'
      Iic 0 = Iic 0 := by
    ext z
    simp
  have p1 : (fun z : ℝ => max (z - 1 * (α * (1 - α))) 0 - max (-(1 * (α * (1 - α)))) 0) ⁻¹'
      Iic 0 = Iic (α * (1 - α)) := by
    ext z
    have : max (-(α * (1 - α))) 0 = 0 := max_eq_right (by linarith)
    simp only [mem_preimage, mem_Iic, one_mul, this, sub_zero, max_le_iff, le_refl, and_true,
      sub_nonpos]
  rw [p0, p1, ← Iic_union_Ioc_eq_Iic hc.le,
    measure_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc] at h0
  have hpos : gaussianReal 0 (α * (1 - α)).toNNReal (Ioc 0 (α * (1 - α))) ≠ 0 := by
    intro h
    have := gaussianReal_absolutelyContinuous' 0 (Real.toNNReal_pos.mpr hc).ne' h
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at this
    linarith
  exact hpos ((ENNReal.add_right_inj (measure_ne_top _ _)).mp (h0.symm.trans (add_zero _).symm))

/-- The two-point law has a finite mean (its support is `{0, 1}`). -/
theorem shortfallAtom_integrable {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : Integrable id (twoPoint α) :=
  have := shortfallAtom_isProb hα0 hα1
  Integrable.of_bound measurable_id.aestronglyMeasurable 1
    ((shortfallAtom_ae α).mono fun x hx => by rcases hx with h | h <;> simp [h])

/-- The two-point law has a finite left second moment `E[X₋²] < ∞` (its support is `{0, 1}`). -/
theorem shortfallAtom_leftSecondMoment {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    LeftSecondMoment (twoPoint α) :=
  have := shortfallAtom_isProb hα0 hα1
  MemLp.of_bound (by fun_prop : Measurable fun x : ℝ => max (-id x) 0).aestronglyMeasurable 1
    ((shortfallAtom_ae α).mono fun x hx => by rcases hx with h | h <;> simp [h])

/-- **Expected shortfall at an atom**: for the two-point law `twoPoint α`, which has
`E|X| < ∞` and `E[X₋²] < ∞`, (a) `GL_n` is efficient in `L¹(0, 1)` and in `A(0, 1)`, (b) `R ↦ GL_R(α)` is not differentiable along bounded
tilts, and (c) `GL_n(α)` is not regular. -/
theorem shortfall_atom {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    ∃ _ : IsProbabilityMeasure (twoPoint α),
      BddScore (twoPoint α) (atomScore α) ∧
      ∫ x, atomScore α x ^ 2 ∂(twoPoint α) = α * (1 - α) ∧
      -- the hypotheses of the integral-norm efficiency theorem
      Integrable id (twoPoint α) ∧ LeftSecondMoment (twoPoint α) ∧
      -- (a)
      IsEfficient (twoPoint α) (fun R => genLorenzL1 (cdf R))
        (fun n x => genLorenzL1 (empCdf (finSeq x) n)) ∧
      IsEfficient (twoPoint α) (fun R => primL1 (genLorenzL1 (cdf R)))
        (fun n x => primL1 (genLorenzL1 (empCdf (finSeq x) n))) ∧
      -- (b)
      (∀ s : ℝ, ∀ᶠ n : ℕ in atTop,
        √(n : ℝ) * (intQuantileFn (cdf (pathLaw (twoPoint α) (s • atomScore α) n)) α -
          intQuantileFn (cdf (twoPoint α)) α) = max (-(s * (α * (1 - α)))) 0) ∧
      (¬ ∃ θdot : (ℝ → ℝ) → ℝ,
        DiffAlongTilts (twoPoint α) (fun R => intQuantileFn (cdf R) α) θdot) ∧
      -- (c)
      (∀ s : ℝ, TendstoInDistribution (fun (n : ℕ) (x : Fin n → ℝ) =>
          √(n : ℝ) * (intQuantileFn (empCdf (finSeq x) n) α -
            intQuantileFn (cdf (pathLaw (twoPoint α) (s • atomScore α) n)) α))
        atTop id (fun n => sampleLaw (pathLaw (twoPoint α) (s • atomScore α) n) n)
        ((gaussianReal 0 (α * (1 - α)).toNNReal).map
          fun z => max (z - s * (α * (1 - α))) 0 - max (-(s * (α * (1 - α)))) 0)) ∧
      ∀ (L : Measure ℝ) [IsProbabilityMeasure L], ¬ IsRegular (twoPoint α)
        (fun R => intQuantileFn (cdf R) α)
        (fun n x => intQuantileFn (empCdf (finSeq x) n) α) L := by
  have hα0 := hα.1.le
  have hα1 := hα.2.le
  have hP : IsProbabilityMeasure (twoPoint α) := shortfallAtom_isProb hα0 hα1
  have hP1 : Integrable id (twoPoint α) := shortfallAtom_integrable hα0 hα1
  have h2 : LeftSecondMoment (twoPoint α) := shortfallAtom_leftSecondMoment hα0 hα1
  have hbd := shortfallAtom_bddScore hα0 hα1 1
  rw [one_smul] at hbd
  have heff := efficiency_integral_reg (twoPoint α) hP1 h2
  exact ⟨hP, hbd, shortfallAtom_integral_atomScore_sq hα0 hα1, hP1, h2, heff.1, heff.2.1, shortfallAtom_part_b hα,
    shortfallAtom_not_diff hα, shortfallAtom_tendsto_c hα, fun L _ => shortfallAtom_not_regular hα L⟩

end QuantileProcess.IntegratedQuantile
