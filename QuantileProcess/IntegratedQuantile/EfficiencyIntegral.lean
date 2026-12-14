/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.EfficiencyAL
import QuantileProcess.IntegratedQuantile.TailsFiniteMean

/-!
# Efficiency in the `L¹` and Alexiewicz norms

Assume `E|X₁| < ∞` and `E[X₋²] < ∞`; no continuity of `F` or `Q` is assumed, and `E[X₊²]` may
be infinite. Then `GL_n = J_u Q_n` is an efficient estimator of `GL_P` in `L¹(0, 1)` and in
`A(0, 1)`, with the influence function `ψ_x = psiL1 P x`,
`ψ_x(u) = x ∧ Q(u) - E[X₁ ∧ Q(u)]`, and `√n (GL_n - GL_P) = n^{-1/2} ∑_i ψ_{X_i} + o_P(1)` in
`L¹(0, 1)`. `A(0, 1)` is represented by primitives (`primL1`). The limits are the Gaussian
limits of the integrated quantile process under a finite mean (the limit `ν` of `primitive_l1`
is the limit of the linear part `n^{-1/2} ∑_i ψ_{X_i}`).

This file proves the inputs of the asymptotically linear criterion under a finite mean. The
theorem is `efficiency_integral_reg` (`EfficiencyWIntegral`, as a special case of the result
without a finite mean), and `efficiency_integral_W_conv_dirac` (`EfficiencyConvolutionDirac`)
adds the convolution representation. Le Cam's third lemma enters through its proof
`leCamThird`, and the central limit theorem in `L¹(0, 1)` through `primitive_l1`.

Proof, through the asymptotically linear criterion with `B = L¹(0, 1)`; for
`A(0, 1)` apply the continuous linear map `primL1` to each hypothesis. (i): the pathwise
decomposition and the linear part with the weights `1/n`, the remainder being negligible
(`tendstoInMeasure_iqProcL1_sub_linL1`), on the canonical i.i.d. sequence. (ii): `primitive_l1`
and Slutsky's lemma. (iii): the pathwise decomposition for `F_t = F + t H_h` gives
`GL_{P_{t,h}} - GL_P = t P[hψ] + ρ(·; F_t, F)` with `‖ρ‖_{L¹} = (t²/2) ∫ H_h² ≤ (t²/2) ‖h‖_∞² E|X₁|`.

Helper results:
* `effInt_genLorenzL1_of_memLp`, `effInt_smul_genLorenzL1_empCdf_sub`: `genLorenzL1` is the `toLp` of `J_u G⁻¹`
  when the latter is in `L¹(0, 1)`, and `√n (genLorenzL1 F_n - genLorenzL1 F)` is `iqProcL1`;
* `effInt_tiltH`, `effInt_cdf_tilt`: `F_t = F + t H_h`, `H_h(x) = P[h(X) 1{X ≤ x}]`;
* `wIntegral_neg_integral_tiltH_mul`: `-∫ H_h 1{F < u} = P[h ψ_X(u)]` (Fubini's theorem and `Ph = 0`);
* `effInt_integral_smul_psiL1_ae_eq`: the Bochner integral `P[hψ]` in `L¹(0, 1)` is
  `u ↦ P[h ψ_X(u)]` almost everywhere;
* `wIntegral_norm_genLorenzL1_tilt_sub`: `‖GL_{P_{t,h}} - GL_P - t P[hψ]‖_{L¹} = (t²/2) ∫ H_h²`;
* `wIntegral_tendsto_genLorenzL1_tilt`: (iii) in `L¹(0, 1)`. These hold under (W) alone.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core QuantileProcess.External
open scoped ENNReal

/-! ### `genLorenzL1` and the empirical process -/

section GenLorenz

theorem effInt_genLorenzL1_of_memLp {G : ℝ → ℝ} (hG : MemLp (intQuantileFn G) 1 unifP) :
    genLorenzL1 G = hG.toLp _ := by
  unfold genLorenzL1
  simp only [hG, ↓reduceDIte]

theorem effInt_coeFn_genLorenzL1 {G : ℝ → ℝ} (hG : MemLp (intQuantileFn G) 1 unifP) :
    (genLorenzL1 G : ℝ → ℝ) =ᵐ[unifP] intQuantileFn G := by
  rw [effInt_genLorenzL1_of_memLp hG]
  exact hG.coeFn_toLp

/-- `√n (genLorenzL1 F_n - genLorenzL1 F)` is the integrated quantile process `iqProcL1` (for
every `n`). -/
theorem effInt_smul_genLorenzL1_empCdf_sub {μ : Measure ℝ}
    (hF : IntegrableOn (intQuantileFn (cdf μ)) (Ioo 0 1)) (n : ℕ) (y : ℕ → ℝ) :
    √(n : ℝ) • (genLorenzL1 (empCdf y n) - genLorenzL1 (cdf μ)) = iqProcL1 μ y n := by
  have hiq : (iqProcL1 μ y n : ℝ → ℝ) =ᵐ[unifP] iqProc μ y n := by
    rw [iqProcL1_eq hF]
    exact (memLp_iqProc hF y n).coeFn_toLp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero, Real.sqrt_zero, zero_smul]
    refine (Lp.eq_zero_iff_ae_eq_zero.mpr ?_).symm
    filter_upwards [hiq] with u hu
    rw [hu, iqProc_zero]
  have hG : MemLp (intQuantileFn (empCdf y n)) 1 unifP :=
    memLp_one_iff_integrable.mpr (integrableOn_intQuantileFn_empCdf y hn)
  have hF' : MemLp (intQuantileFn (cdf μ)) 1 unifP := memLp_one_iff_integrable.mpr hF
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_smul (√(n : ℝ)) (genLorenzL1 (empCdf y n) - genLorenzL1 (cdf μ)),
    Lp.coeFn_sub (genLorenzL1 (empCdf y n)) (genLorenzL1 (cdf μ)), effInt_coeFn_genLorenzL1 hG,
    effInt_coeFn_genLorenzL1 hF', hiq] with u e1 e2 e3 e4 e5
  rw [e1, Pi.smul_apply, e2, Pi.sub_apply, e3, e4, e5, smul_eq_mul, iqProc, empIntQuantile,
    genLorenz]

/-- `iqProcL1` depends only on the first `n` coordinates. -/
theorem effInt_iqProcL1_congr_seq {μ : Measure ℝ}
    (hF : IntegrableOn (intQuantileFn (cdf μ)) (Ioo 0 1)) {n : ℕ}
    {x y : ℕ → ℝ} (h : ∀ i < n, x i = y i) : iqProcL1 μ x n = iqProcL1 μ y n := by
  have hb := norm_iqProcL1_sub_le hF (x := x) (y := y) le_rfl fun i hi => by
    rw [h i hi, sub_self, abs_zero]
  rw [mul_zero] at hb
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hb)

end GenLorenz

/-! ### Bounded tilts -/

section Tilt

variable {P : Measure ℝ} [IsProbabilityMeasure P] {h : ℝ → ℝ}

/-- `H_h(x) = P[h(X) 1{X ≤ x}]`. -/
noncomputable def effInt_tiltH (P : Measure ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in Iic x, h y ∂P

theorem effInt_integrable_of_abs_le (hhm : Measurable h) {S : ℝ} (hS : ∀ x, |h x| ≤ S) :
    Integrable h P :=
  Integrable.of_bound hhm.aestronglyMeasurable S
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hS x)

omit [IsProbabilityMeasure P] in
theorem effInt_tiltH_eq (x : ℝ) :
    effInt_tiltH P h x = ∫ y, h y * (if y ≤ x then 1 else 0) ∂P := by
  rw [effInt_tiltH, ← integral_indicator measurableSet_Iic]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases hy : y ≤ x
  · simp [hy]
  · simp [hy]

/-- `F_t = F + t H_h`. -/
theorem effInt_cdf_tilt (hhm : Measurable h) {S : ℝ} (hS : ∀ x, |h x| ≤ S) {t : ℝ}
    (hpos : ∀ x, 0 ≤ 1 + t * h x) [IsProbabilityMeasure (tilt P h t)] (x : ℝ) :
    cdf (tilt P h t) x = cdf P x + t * effInt_tiltH P h x := by
  have hhint := effInt_integrable_of_abs_le (P := P) hhm hS
  have hint : Integrable (fun y => 1 + t * h y) (P.restrict (Iic x)) :=
    ((integrable_const 1).add (hhint.const_mul t)).integrableOn
  rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def, tilt, withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y => hpos y),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun y _ => hpos y),
    integral_add (integrable_const 1).integrableOn (hhint.const_mul t).integrableOn,
    setIntegral_const, integral_const_mul, effInt_tiltH, smul_eq_mul, mul_one, measureReal_def]

/-- `f ↦ ∫_s f` as a continuous linear functional on `L¹(0, 1)`. -/
noncomputable def effInt_setIntL1 (s : Set ℝ) : Lp ℝ 1 unifP →L[ℝ] ℝ where
  toFun f := ∫ u in s, f u ∂unifP
  map_add' f g := by
    rw [← integral_add (L1.integrable_coeFn f).integrableOn (L1.integrable_coeFn g).integrableOn]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_add f g)] with u hu
    rw [hu, Pi.add_apply]
  map_smul' c f := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c f)] with u hu
    rw [hu, Pi.smul_apply, smul_eq_mul]
  cont := continuous_setIntegral s

theorem effInt_setIntL1_apply (s : Set ℝ) (f : Lp ℝ 1 unifP) :
    effInt_setIntL1 s f = ∫ u in s, f u ∂unifP :=
  rfl

/-- The Bochner integral `P[hψ]` in `L¹(0, 1)` is `u ↦ P[h ψ_X(u)]` almost everywhere. -/
theorem effInt_integral_smul_psiL1_ae_eq (hW : CondW P) (hhm : Measurable h) {S : ℝ}
    (hS : ∀ x, |h x| ≤ S) :
    Integrable (fun x => h x • psiL1 P x) P ∧
    (⇑(∫ x, h x • psiL1 P x ∂P) : ℝ → ℝ) =ᵐ[unifP]
      fun u => ∫ y, h y * psiL P y u ∂P := by
  obtain ⟨-, hψi, -, -⟩ := psiL1_props hW
  have hcoe : ∀ x, (psiL1 P x : ℝ → ℝ) =ᵐ[unifP] psiL P x := fun x => by
    rw [psiL1_eq hW]
    exact (memLp_psiL hW x).coeFn_toLp
  have hjm : Measurable (Function.uncurry fun y u => h y * psiL P y u) :=
    (hhm.comp measurable_fst).mul (measurable_uncurry_psiL P)
  have hprod : ∀ s : Set ℝ, Integrable (Function.uncurry fun y u => h y * psiL P y u)
      (P.prod (unifP.restrict s)) := by
    intro s
    refine (integrable_prod_iff hjm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun y => ?_, ?_⟩
    · exact ((memLp_one_iff_integrable.mp (memLp_psiL hW y)).integrableOn
        (s := s)).const_mul (h y)
    · refine (hψi.norm.const_mul S).mono'
        (hjm.norm.stronglyMeasurable.integral_prod_right'
          (ν := unifP.restrict s)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
      have hI : Integrable (fun u => ‖h y * psiL P y u‖) unifP :=
        ((memLp_one_iff_integrable.mp (memLp_psiL hW y)).const_mul (h y)).norm
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      calc ∫ u in s, ‖Function.uncurry (fun y u => h y * psiL P y u) (y, u)‖ ∂unifP
          ≤ ∫ u, ‖h y * psiL P y u‖ ∂unifP :=
            setIntegral_le_integral hI (ae_of_all _ fun _ => norm_nonneg _)
        _ = |h y| * ∫ u, ‖psiL1 P y u‖ ∂unifP := by
            rw [← integral_const_mul]
            refine integral_congr_ae ((hcoe y).mono fun u hu => ?_)
            simp only [hu, norm_mul, Real.norm_eq_abs]
        _ ≤ S * ‖psiL1 P (id y)‖ := by
            rw [← L1.norm_eq_integral_norm]
            exact mul_le_mul_of_nonneg_right (hS y) (norm_nonneg _)
  have hint : Integrable (fun x => h x • psiL1 P x) P :=
    hψi.bdd_smul S hhm.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hS x)
  have hk : Integrable (fun u => ∫ y, h y * psiL P y u ∂P) unifP := by
    simpa only [Measure.restrict_univ, Function.uncurry_apply_pair] using
      (hprod univ).integral_prod_right
  refine ⟨hint, ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s _ _ => (L1.integrable_coeFn _).integrableOn) (fun s _ _ => hk.integrableOn)
    fun s _ _ => ?_⟩
  have h1 := (effInt_setIntL1 s).integral_comp_comm hint
  simp only [effInt_setIntL1_apply] at h1
  rw [← h1]
  calc ∫ x, ∫ u in s, (h x • psiL1 P x) u ∂unifP ∂P
      = ∫ x, ∫ u in s, h x * psiL P x u ∂unifP ∂P :=
        integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_restrict_of_ae (by
          filter_upwards [Lp.coeFn_smul (h x) (psiL1 P x), hcoe x] with u e1 e2
          rw [e1, Pi.smul_apply, e2, smul_eq_mul])))
    _ = ∫ u in s, ∫ x, h x * psiL P x u ∂P ∂unifP := integral_integral_swap (hprod s)

theorem wIntegral_cdf_eq_real (x : ℝ) : cdf P x = P.real (Iic x) := cdf_eq_real P x

/-- `|H_h(x)| ≤ ‖h‖_∞ F(x)`. -/
theorem wIntegral_abs_tiltH_le_cdf {S : ℝ} (hS : ∀ x, |h x| ≤ S) (x : ℝ) :
    |effInt_tiltH P h x| ≤ S * cdf P x := by
  rw [effInt_tiltH, ← Real.norm_eq_abs, wIntegral_cdf_eq_real]
  exact norm_setIntegral_le_of_norm_le_const (measure_lt_top P _) fun y _ => by
    rw [Real.norm_eq_abs]; exact hS y

/-- `1 - F(x) = P(X > x)`. -/
theorem wIntegral_fbar_eq_real (x : ℝ) : 1 - cdf P x = P.real (Ioi x) := by
  rw [wIntegral_cdf_eq_real, ← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]

/-- `|H_h(x)| ≤ ‖h‖_∞ F̄(x)`, since `Ph = 0`. -/
theorem wIntegral_abs_tiltH_le_fbar (hh : BddScore P h) {S : ℝ} (hS : ∀ x, |h x| ≤ S) (x : ℝ) :
    |effInt_tiltH P h x| ≤ S * (1 - cdf P x) := by
  have hhint := effInt_integrable_of_abs_le (P := P) hh.1 hS
  have hsplit := integral_add_compl (μ := P) (measurableSet_Iic (a := x)) hhint
  rw [hh.2.2, compl_Iic] at hsplit
  have e : effInt_tiltH P h x = -∫ y in Ioi x, h y ∂P := by
    rw [effInt_tiltH]
    linarith
  rw [e, abs_neg, ← Real.norm_eq_abs, wIntegral_fbar_eq_real]
  exact norm_setIntegral_le_of_norm_le_const (measure_lt_top P _) fun y _ => by
    rw [Real.norm_eq_abs]; exact hS y

/-- Lintegral form of the bound `∫ H_h² ≤ ‖h‖_∞² (E X₋ + ∫_0^∞ F̄²)`. -/
theorem wIntegral_lintegral_tiltH_sq_le (hW : CondW P) (hh : BddScore P h) :
    ∫⁻ x, ENNReal.ofReal (effInt_tiltH P h x ^ 2) ≤
      ENNReal.ofReal (supNorm h ^ 2 *
        ((∫ x, max (-x) 0 ∂P) + ∫ x in Ioi 0, (1 - cdf P x) ^ 2)) := by
  obtain ⟨hhm, ⟨C, hC⟩, h0⟩ := hh
  have hbdd : BddAbove (range fun x => |h x|) := ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩
  have hS : ∀ x, |h x| ≤ supNorm h := fun x => le_ciSup hbdd x
  have hS0 : 0 ≤ supNorm h := (abs_nonneg (h 0)).trans (hS 0)
  set S := supNorm h
  have hF := isCDF_cdf (μ := P)
  have hFl : IntegrableOn (cdf P) (Iic 0) := integrableOn_cdf_Iic hW.1 0
  set g : ℝ → ℝ := fun x => S ^ 2 * ((Iic 0).indicator (cdf P) x +
    (Ioi 0).indicator (fun x => (1 - cdf P x) ^ 2) x) with hg
  have hgi : Integrable g :=
    ((hFl.integrable_indicator measurableSet_Iic).add
      (hW.2.integrable_indicator measurableSet_Ioi)).const_mul _
  have hg0 : ∀ x, 0 ≤ g x := fun x => by
    refine mul_nonneg (sq_nonneg _) (add_nonneg ?_ ?_)
    · exact Set.indicator_nonneg (fun y _ => (hF.nonneg y)) x
    · exact Set.indicator_nonneg (fun y _ => sq_nonneg _) x
  have hpt : ∀ x, effInt_tiltH P h x ^ 2 ≤ g x := by
    intro x
    have h1 := wIntegral_abs_tiltH_le_cdf (P := P) hS x
    have h2 := wIntegral_abs_tiltH_le_fbar (P := P) ⟨hhm, ⟨C, hC⟩, h0⟩ hS x
    have hF0 := hF.nonneg x
    have hF1 := hF.le_one x
    simp only [hg]
    by_cases hx : x ≤ 0
    · rw [Set.indicator_of_mem (show x ∈ Iic 0 from hx),
        Set.indicator_of_notMem (show x ∉ Ioi 0 from not_lt.mpr hx), add_zero]
      have : effInt_tiltH P h x ^ 2 ≤ (S * cdf P x) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      nlinarith [sq_nonneg S, mul_nonneg (sq_nonneg S) hF0]
    · rw [Set.indicator_of_notMem (show x ∉ Iic 0 from hx),
        Set.indicator_of_mem (show x ∈ Ioi 0 from lt_of_not_ge hx), zero_add]
      have : effInt_tiltH P h x ^ 2 ≤ (S * (1 - cdf P x)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      nlinarith
  calc ∫⁻ x, ENNReal.ofReal (effInt_tiltH P h x ^ 2)
      ≤ ∫⁻ x, ENNReal.ofReal (g x) := lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hpt x)
    _ = ENNReal.ofReal (∫ x, g x) :=
        (ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hg0)).symm
    _ = _ := by
        congr 1
        simp only [hg]
        rw [integral_const_mul, integral_add (hFl.integrable_indicator measurableSet_Iic)
          (hW.2.integrable_indicator measurableSet_Ioi), integral_indicator measurableSet_Iic,
          integral_indicator measurableSet_Ioi,
          integral_Iic_cdf_eq hW.1 0]
        simp only [zero_sub]

/-- `∫ H_h² < ∞` and `∫ H_h² ≤ ‖h‖_∞² (E X₋ + ∫_0^∞ F̄²)`. -/
theorem wIntegral_integral_tiltH_sq_le (hW : CondW P) (hh : BddScore P h) :
    ∫⁻ x, ENNReal.ofReal (effInt_tiltH P h x ^ 2) < ∞ ∧
    (∫⁻ x, ENNReal.ofReal (effInt_tiltH P h x ^ 2)).toReal ≤
      supNorm h ^ 2 * ((∫ x, max (-x) 0 ∂P) + ∫ x in Ioi 0, (1 - cdf P x) ^ 2) := by
  have h1 := wIntegral_lintegral_tiltH_sq_le hW hh
  have hlt := h1.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hlt, ?_⟩
  have hnn : 0 ≤ supNorm h ^ 2 * ((∫ x, max (-x) 0 ∂P) + ∫ x in Ioi 0, (1 - cdf P x) ^ 2) :=
    mul_nonneg (sq_nonneg _) (add_nonneg (integral_nonneg fun _ => le_max_right _ _)
      (setIntegral_nonneg measurableSet_Ioi fun _ _ => sq_nonneg _))
  rw [← ENNReal.toReal_ofReal hnn]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h1

/-- The bounded tilts preserve (W). -/
theorem wIntegral_condW_tilt (hW : CondW P) (hh : BddScore P h) {S : ℝ} (hS : ∀ x, |h x| ≤ S)
    {t : ℝ} (ht0 : 0 ≤ t) (htS : t * S ≤ 1) [IsProbabilityMeasure (tilt P h t)] :
    CondW (tilt P h t) := by
  have hhm := hh.1
  have hpos : ∀ x, 0 ≤ 1 + t * h x := fun x => by
    have h1 : -S ≤ h x := neg_le_of_abs_le (hS x)
    nlinarith [mul_le_mul_of_nonneg_left h1 ht0]
  have hle2 : ∀ x, 1 + t * h x ≤ 2 := fun x => by
    have h1 : h x ≤ S := le_of_abs_le (hS x)
    nlinarith [mul_le_mul_of_nonneg_left h1 ht0]
  have hGF := effInt_cdf_tilt (P := P) hhm hS hpos
  have hGc : IsCDF (cdf (tilt P h t)) := isCDF_cdf _
  refine ⟨?_, ?_⟩
  · have hdm : Measurable fun x => ENNReal.ofReal (1 + t * h x) :=
      ENNReal.measurable_ofReal.comp (measurable_const.add (measurable_const.mul hhm))
    rw [tilt, integrable_withDensity_iff_integrable_smul' hdm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine (hW.1.norm.const_mul 2).mono'
      (hdm.ennreal_toReal.smul (measurable_id.neg.max measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [ENNReal.toReal_ofReal (hpos x), norm_smul, Real.norm_eq_abs, abs_of_nonneg (hpos x)]
    exact mul_le_mul_of_nonneg_right (hle2 x) (norm_nonneg _)
  · refine (hW.2.const_mul 4).mono'
      ((measurable_const.sub hGc.mono.measurable).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    have hb := wIntegral_abs_tiltH_le_fbar (P := P) hh hS x
    have hF := isCDF_cdf (μ := P)
    have ha : 0 ≤ 1 - cdf P x := sub_nonneg.mpr (hF.le_one x)
    have hS0 : 0 ≤ S := (abs_nonneg (h 0)).trans (hS 0)
    have htH : |t * effInt_tiltH P h x| ≤ 1 - cdf P x := by
      rw [abs_mul, abs_of_nonneg ht0]
      calc t * |effInt_tiltH P h x| ≤ t * (S * (1 - cdf P x)) :=
            mul_le_mul_of_nonneg_left hb ht0
        _ = (t * S) * (1 - cdf P x) := by ring
        _ ≤ 1 * (1 - cdf P x) := mul_le_mul_of_nonneg_right htS ha
        _ = 1 - cdf P x := one_mul _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hGF x]
    have e : 1 - (cdf P x + t * effInt_tiltH P h x) =
        (1 - cdf P x) - t * effInt_tiltH P h x := by ring
    rw [e]
    have hl := neg_abs_le (t * effInt_tiltH P h x)
    have hr := le_abs_self (t * effInt_tiltH P h x)
    nlinarith

/-- `-∫ H_h 1{F < u} = P[h ψ_X(u)]` under `E X₋ < ∞` (Fubini's theorem and `Ph = 0`). -/
theorem wIntegral_neg_integral_tiltH_mul (hneg : Integrable (fun ω : ℝ => max (-id ω) 0) P)
    (hhm : Measurable h) {S : ℝ}
    (hS : ∀ x, |h x| ≤ S) (h0 : ∫ x, h x ∂P = 0) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    -(∫ x, effInt_tiltH P h x * (if cdf P x < u then 1 else 0)) =
      ∫ y, h y * psiL P y u ∂P := by
  have hm : Measurable (id : ℝ → ℝ) := measurable_id
  have hGC := qGalois_cdf P
  have hhint := effInt_integrable_of_abs_le (P := P) hhm hS
  set q := quantileFn (cdf P) u with hq
  have hx : ∀ x, cdf P x < u ↔ x < q := fun x => by rw [← not_le, ← not_le, hGC u hu x]
  have hfun : (fun x => effInt_tiltH P h x * (if cdf P x < u then (1 : ℝ) else 0)) =
      (Iio q).indicator (effInt_tiltH P h) := by
    funext x
    by_cases hxq : x < q
    · rw [Set.indicator_of_mem (show x ∈ Iio q from hxq)]
      simp only [(hx x).mpr hxq, ↓reduceIte, mul_one]
    · rw [Set.indicator_of_notMem (show x ∉ Iio q from hxq)]
      simp only [mt (hx x).mp hxq, ↓reduceIte, mul_zero]
  -- Fubini
  have hjm : Measurable (Function.uncurry fun (x y : ℝ) => h y * (if y ≤ x then (1 : ℝ) else 0)) :=
    (hhm.comp measurable_snd).mul (Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      measurable_const measurable_const)
  have hind : ∀ x, (fun y : ℝ => if y ≤ x then (1 : ℝ) else 0) = (Iic x).indicator 1 := by
    intro x
    funext y
    by_cases hy : y ≤ x
    · simp [hy]
    · simp [hy]
  have hindint : ∀ x, Integrable (fun y : ℝ => if y ≤ x then (1 : ℝ) else 0) P := fun x => by
    rw [hind x]
    exact (integrable_const 1).indicator measurableSet_Iic
  have hbd : ∀ x y, ‖h y * (if y ≤ x then (1 : ℝ) else 0)‖ ≤ S * (if y ≤ x then 1 else 0) := by
    intro x y
    rw [norm_mul, Real.norm_eq_abs]
    by_cases hy : y ≤ x
    · simp only [hy, ↓reduceIte, norm_one, mul_one]
      exact hS y
    · simp [hy]
  have hprod : Integrable (Function.uncurry fun (x y : ℝ) => h y * (if y ≤ x then (1 : ℝ) else 0))
      ((volume.restrict (Iic q)).prod P) := by
    refine (integrable_prod_iff hjm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun x => ?_, ?_⟩
    · exact (hindint x).bdd_mul hhm.aestronglyMeasurable
        (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hS y)
    · refine ((integrableOn_cdf_Iic hneg q).const_mul S).mono'
        (hjm.norm.stronglyMeasurable.integral_prod_right' (ν := P)).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      calc ∫ y, ‖Function.uncurry (fun (x y : ℝ) => h y * (if y ≤ x then (1 : ℝ) else 0)) (x, y)‖ ∂P
          ≤ ∫ y, S * (if y ≤ x then (1 : ℝ) else 0) ∂P :=
            integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
              ((hindint x).const_mul S) (ae_of_all _ fun y => hbd x y)
        _ = S * cdf P x := by
            rw [integral_const_mul, hind x, integral_indicator_one measurableSet_Iic]
            rw [cdf_eq_real]
  have hmaxint : Integrable (fun y : ℝ => max (q - y) 0) P := by
    refine ((integrable_const |q|).add hneg).mono'
      ((measurable_const.sub measurable_id).max measurable_const).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    simp only [Pi.add_apply, id]
    exact max_le (by linarith [le_abs_self q, le_max_left (-y) 0])
      (add_nonneg (abs_nonneg q) (le_max_right _ _))
  have hhmax : Integrable (fun y => h y * max (q - y) 0) P :=
    hmaxint.bdd_mul hhm.aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; exact hS y)
  have hlhs : -(∫ x, effInt_tiltH P h x * (if cdf P x < u then 1 else 0)) =
      -(∫ y, h y * max (q - y) 0 ∂P) := by
    rw [hfun, integral_indicator measurableSet_Iio, ← integral_Iic_eq_integral_Iio]
    simp_rw [effInt_tiltH_eq]
    rw [integral_integral_swap hprod]
    simp_rw [integral_const_mul, integral_Iic_indicator]
  rw [hlhs]
  have hrhs : ∀ y, h y * psiL P y u =
      (q - ∫ ω, min ω q ∂P) * h y - h y * max (q - y) 0 := by
    intro y
    rw [psiL_of_mem hu, ← hq]
    have hmin : min y q = q - max (q - y) 0 := by
      rcases le_total y q with hyq | hyq
      · rw [min_eq_left hyq, max_eq_left (sub_nonneg.mpr hyq)]
        ring
      · rw [min_eq_right hyq, max_eq_right (sub_nonpos.mpr hyq)]
        ring
    rw [hmin]
    ring
  simp_rw [hrhs]
  rw [integral_sub (hhint.const_mul _) hhmax, integral_const_mul, h0, mul_zero, zero_sub]

/-- The exact remainder under (W): `‖GL_{P_{t,h}} - GL_P - t P[hψ]‖_{L¹} = (t²/2) ∫ H_h²`
(the pathwise decomposition), for `0 ≤ t` and `t ‖h‖_∞ ≤ 1`. -/
theorem wIntegral_norm_genLorenzL1_tilt_sub (hW : CondW P) (hh : BddScore P h)
    {S : ℝ} (hS : ∀ x, |h x| ≤ S) {t : ℝ} (ht0 : 0 ≤ t) (htS : t * S ≤ 1)
    [IsProbabilityMeasure (tilt P h t)] :
    ‖genLorenzL1 (cdf (tilt P h t)) - genLorenzL1 (cdf P) -
        t • ∫ x, h x • psiL1 P x ∂P‖ =
      t ^ 2 / 2 * (∫⁻ x, ENNReal.ofReal (effInt_tiltH P h x ^ 2)).toReal := by
  have hWR : CondW (tilt P h t) := wIntegral_condW_tilt hW hh hS ht0 htS
  obtain ⟨hhm, -, h0⟩ := hh
  have hpos : ∀ x, 0 ≤ 1 + t * h x := fun x => by
    have h1 : -S ≤ h x := neg_le_of_abs_le (hS x)
    nlinarith [mul_le_mul_of_nonneg_left h1 ht0]
  have hGF := effInt_cdf_tilt (P := P) hhm hS hpos
  have hFc : IsCDF (cdf P) := isCDF_cdf _
  have hGc : IsCDF (cdf (tilt P h t)) := isCDF_cdf _
  have hFl := integrableOn_cdf_Iic hW.1 0
  have hGl := integrableOn_cdf_Iic hWR.1 0
  have hFm : MemLp (intQuantileFn (cdf P)) 1 unifP := memLp_one_iff_integrable.mpr
    ((integrableOn_intQuantileFn_cdf_iff hW.1).mpr hW.2)
  have hGm : MemLp (intQuantileFn (cdf (tilt P h t))) 1 unifP := memLp_one_iff_integrable.mpr
    ((integrableOn_intQuantileFn_cdf_iff hWR.1).mpr hWR.2)
  have hdec : ∀ u ∈ Ioo (0 : ℝ) 1,
      Integrable (fun x => remainderKernel u (cdf (tilt P h t) x) (cdf P x)) ∧
      intQuantileFn (cdf (tilt P h t)) u - intQuantileFn (cdf P) u =
        t * (∫ y, h y * psiL P y u ∂P) +
          ∫ x, remainderKernel u (cdf (tilt P h t) x) (cdf P x) := by
    intro u hu
    obtain ⟨-, -, -, hr, heq⟩ := pathwise_decomposition hFc hGc hFl hGl hu
    refine ⟨hr, ?_⟩
    rw [heq, ← wIntegral_neg_integral_tiltH_mul hW.1 hhm hS h0 hu]
    have hfun : (fun x => (cdf (tilt P h t) x - cdf P x) *
        (if cdf P x < u then (1 : ℝ) else 0)) =
        fun x => t * (effInt_tiltH P h x * (if cdf P x < u then 1 else 0)) := by
      funext x
      rw [hGF x]
      ring
    rw [hfun, integral_const_mul]
    ring
  have hae := (effInt_integral_smul_psiL1_ae_eq hW hhm hS).2
  have hD : (⇑(genLorenzL1 (cdf (tilt P h t)) - genLorenzL1 (cdf P) -
      t • ∫ x, h x • psiL1 P x ∂P)) =ᵐ[unifP]
      fun u => ∫ x, remainderKernel u (cdf (tilt P h t) x) (cdf P x) := by
    filter_upwards [Lp.coeFn_sub (genLorenzL1 (cdf (tilt P h t)) - genLorenzL1 (cdf P))
        (t • ∫ x, h x • psiL1 P x ∂P),
      Lp.coeFn_sub (genLorenzL1 (cdf (tilt P h t))) (genLorenzL1 (cdf P)),
      Lp.coeFn_smul t (∫ x, h x • psiL1 P x ∂P), effInt_coeFn_genLorenzL1 hGm,
      effInt_coeFn_genLorenzL1 hFm, hae, ae_restrict_mem measurableSet_Ioo] with u e1 e2 e3 e4 e5 e6 hu
    rw [e1, Pi.sub_apply, e2, Pi.sub_apply, e3, Pi.smul_apply, e4, e5, e6, smul_eq_mul,
      (hdec u hu).2]
    ring
  have hall : ∀ u ∈ Ioo (0 : ℝ) 1,
      Integrable fun x => remainderKernel u (cdf (tilt P h t) x) (cdf P x) :=
    fun u hu => (hdec u hu).1
  rw [L1.norm_def, lintegral_congr_ae (hD.mono fun u hu => by
    rw [hu, Real.enorm_of_nonneg (integral_nonneg fun _ => remainderKernel_nonneg _ _ _)])]
  rw [lintegral_pathwise_remainder hFc hGc hall]
  have hsq : ∀ x, ENNReal.ofReal ((cdf (tilt P h t) x - cdf P x) ^ 2) =
      ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (effInt_tiltH P h x ^ 2) := fun x => by
    rw [hGF x, ← ENNReal.ofReal_mul (sq_nonneg t)]
    congr 1
    ring
  simp_rw [hsq]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (sq_nonneg t)]
  ring

/-- (iii) in `L¹(0, 1)`: `(GL_{P_{t,h}} - GL_P)/t → P[hψ]` as `t → 0`, from the exact remainder
`(t²/2) ∫ H_h²`. -/
theorem wIntegral_tendsto_genLorenzL1_tilt (hW : CondW P) (hh : BddScore P h) :
    Tendsto (fun t : ℝ => t⁻¹ • (genLorenzL1 (cdf (tilt P h t)) - genLorenzL1 (cdf P)))
      (𝓝[≠] 0) (𝓝 (∫ x, h x • psiL1 P x ∂P)) :=
  tendsto_tilt_of_pos (θ := fun R => genLorenzL1 (cdf R)) (ψ := psiL1 P) (fun g hg =>
    tendsto_tilt_of_sq_bound (θ := fun R => genLorenzL1 (cdf R)) hg
      (C := (∫⁻ x, ENNReal.ofReal (effInt_tiltH P g x ^ 2)).toReal / 2) fun t ht0 htS => by
    have := isProbabilityMeasure_tilt hg (t := t) (by rwa [abs_of_pos ht0])
    rw [wIntegral_norm_genLorenzL1_tilt_sub hW hg (abs_le_supNorm hg) ht0.le htS.le]
    exact le_of_eq (by ring)) hh

end Tilt

/-! ### The linearization and the central limit theorem, through the canonical sequence -/

section Linear

variable {P : Measure ℝ} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem effInt_measurable_genLorenzL1_empCdf (hFint : IntegrableOn (intQuantileFn (cdf P)) (Ioo 0 1))
    (n : ℕ) : Measurable fun x : Fin n → ℝ => genLorenzL1 (empCdf (finSeq x) n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hT0 : (fun x : Fin 0 → ℝ => genLorenzL1 (empCdf (finSeq x) 0)) =
        fun _ => genLorenzL1 fun _ => 0 := by
      funext x
      congr 1
      funext t
      exact empCdf_zero _ t
    rw [hT0]
    exact measurable_const
  · have hsq : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
    have hT : (fun x : Fin n → ℝ => genLorenzL1 (empCdf (finSeq x) n)) =
        fun x => (√(n : ℝ))⁻¹ • iqProcL1 P (finSeq x) n + genLorenzL1 (cdf P) := by
      funext x
      rw [← effInt_smul_genLorenzL1_empCdf_sub hFint n (finSeq x), smul_smul, inv_mul_cancel₀ hsq,
        one_smul, sub_add_cancel]
    rw [hT]
    refine Continuous.measurable ?_
    exact (((continuous_iqProcL1 P n).comp (Core.continuous_finSeq n)).const_smul
      ((√(n : ℝ))⁻¹)).add continuous_const

theorem effInt_continuous_sum_psiL1 (hW : CondW P) (n : ℕ) :
    Continuous fun x : Fin n → ℝ => (√(n : ℝ))⁻¹ • ∑ i, psiL1 P (x i) :=
  (continuous_finsetSum _ fun i _ => (psiL1_props hW).1.comp
    (continuous_apply i)).const_smul ((√(n : ℝ))⁻¹)

end Linear

end QuantileProcess.IntegratedQuantile
