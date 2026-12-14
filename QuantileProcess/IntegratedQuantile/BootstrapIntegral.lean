/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.BootstrapPathwise
import QuantileProcess.IntegratedQuantile.BootstrapRemainder
import QuantileProcess.IntegratedQuantile.BootstrapUniform
import QuantileProcess.Core.Bootstrap.L1
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import QuantileProcess.External.Discharge.BanachBootstrap

/-!
# The bootstrap in the `L¹` and Alexiewicz norms

`contToL1` embeds `C([0, 1])` into `L¹(0, 1)`; `J_u𝓠_n^*` is `contToL1 (bootIqProcC x n I)` in
`L¹(0, 1)` and its primitive in `A(0, 1)`.

The bootstrap of the integrated quantile process, (i) in `L¹(0, 1)` under `E[X₋²] < ∞` and (R2)
(`bootstrap_integral_l1`, through the `L¹` case `banachBootstrap_l1` of `BanachBootstrap`), and
(ii) in `A(0, 1)` under `E[K(X₁)²] < ∞` (`bootstrap_integral_alexiewicz`, through
`DonskerVCContinuous` and `BanachBootstrap`, proved as `External.donskerVCContinuous` and
`External.banachBootstrap`). No continuity of `F` or `Q` is assumed. With `V_B` the limit of
`J_u𝓠_n`:
* (a) `J_u𝓠_n = n^{-1/2} ∑ ψ_{X_i} + ρ_n^{F_n}` with `‖ρ_n^{F_n}‖_{L¹} → 0` in probability, and
  `n^{-1/2} ∑ ψ_{X_i} ⇝ V_B`;
* (b) `J_u𝓠_n^*` is a Borel random element of `B` for each resample, and
  `d_BL(𝓛*(J_u𝓠_n^*), 𝓛(V_B)) → 0` in probability.

Proof. By the pathwise decomposition and the linear part (c), with the weights `1/n` on the
resample, `J_u𝓠_n^* = S_n^* + ρ_n^{F_n^*} - ρ_n^{F_n}`, `S_n^* = n^{-1/2} ∑_j (ψ_{X_{I_j}} - ψ_{X_j})`.
`BanachBootstrap` gives `d_BL(𝓛*(S_n^*), 𝓛(V_B)) → 0` almost surely (`ψ` continuous into
`L¹(0, 1)`, centered, with `E‖ψ_{X₁}‖² < ∞`; in `L¹(0, 1)` through its proved `L¹` case
`banachBootstrap_l1`, whose pregaussian condition follows from (R2)); the coupling bound
`d_BL(𝓛*(J_u𝓠_n^*), 𝓛*(S_n^*)) ≤ E*[2 ∧ Δ_n]`, `Δ_n ≤ ‖ρ_n^{F_n^*}‖_{L¹} + ‖ρ_n^{F_n}‖_{L¹}`, and
the bootstrap remainder (`tendsto_bootMean_remainder`) give the remainder; the triangle
inequality for `d_BL` concludes.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal

/-! ### The embedding `C([0, 1]) → L¹(0, 1)` -/

/-- `u ↦ f(π u)`, with `π` the projection of `ℝ` onto `[0, 1]`, is in `L¹(0, 1)`. -/
theorem memLp_comp_projIcc (f : C(unitInterval, ℝ)) :
    MemLp (fun u => f (projIcc 0 1 zero_le_one u)) 1 unifP :=
  MemLp.of_bound (f.continuous.comp continuous_projIcc).aestronglyMeasurable ‖f‖
    (ae_of_all _ fun _ => f.norm_coe_le_norm _)

/-- The embedding `C([0, 1]) → L¹(0, 1)` as a linear map. -/
noncomputable def contToL1Lin : C(unitInterval, ℝ) →ₗ[ℝ] Lp ℝ 1 unifP where
  toFun f := (memLp_comp_projIcc f).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    rfl
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    rfl

theorem norm_contToL1Lin_le (f : C(unitInterval, ℝ)) : ‖contToL1Lin f‖ ≤ ‖f‖ := by
  have hb := Lp.norm_le_of_ae_bound (μ := unifP) (p := 1) (f := contToL1Lin f) (C := ‖f‖)
    (norm_nonneg _) ?_
  · have hU : measureUnivNNReal unifP = 1 := by simp [measureUnivNNReal]
    simpa [hU] using hb
  filter_upwards [(memLp_comp_projIcc f).coeFn_toLp] with u hu
  show ‖((memLp_comp_projIcc f).toLp _ : ℝ → ℝ) u‖ ≤ ‖f‖
  rw [hu]
  exact f.norm_coe_le_norm _

/-- Continuous functions on `[0, 1]` as elements of `L¹(0, 1)`. -/
noncomputable def contToL1 : C(unitInterval, ℝ) →L[ℝ] Lp ℝ 1 unifP :=
  contToL1Lin.mkContinuous 1 fun f => by rw [one_mul]; exact norm_contToL1Lin_le f

theorem contToL1_ae_eq (f : C(unitInterval, ℝ)) :
    contToL1 f =ᵐ[unifP] fun u => f (projIcc 0 1 zero_le_one u) :=
  (memLp_comp_projIcc f).coeFn_toLp

/-! ### Expectations over the resample -/

theorem bootMean_le_bootMean_of_le {n : ℕ} {f g : (Fin n → Fin n) → ℝ} (h : ∀ I, f I ≤ g I) :
    bootMean n f ≤ bootMean n g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun I _ => h I)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- `bootMean` of a constant, for every `n` (the index set is never empty). -/
theorem bootMean_const_of_any (n : ℕ) (c : ℝ) : bootMean n (fun _ => c) = c := by
  have : Nonempty (Fin n → Fin n) := ⟨id⟩
  have h : (Fintype.card (Fin n → Fin n) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [bootMean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem bootMean_nonneg_of_forall_nonneg {n : ℕ} {f : (Fin n → Fin n) → ℝ} (h : ∀ I, 0 ≤ f I) :
    0 ≤ bootMean n f :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun I _ => h I)

theorem bootMean_two_mul_add_const (n : ℕ) (f : (Fin n → Fin n) → ℝ) (c : ℝ) :
    bootMean n (fun I => 2 * f I + c) = 2 * bootMean n f + c := by
  have h := bootMean_const_of_any n c
  simp only [bootMean, Finset.sum_add_distrib, ← Finset.mul_sum] at h ⊢
  rw [mul_add, h]
  ring

/-- The coupling bound in terms of `bootMean`. -/
theorem dBL_bootLaw_le {B : Type*} [PseudoMetricSpace B] [MeasurableSpace B]
    [OpensMeasurableSpace B] {n : ℕ} (f g : (Fin n → Fin n) → B) :
    dBL (bootLaw n f) (bootLaw n g) ≤ bootMean n fun I => min 2 (dist (f I) (g I)) := by
  have : Nonempty (Fin n → Fin n) := ⟨id⟩
  exact dBL_unifLaw_le f g

/-! ### The pathwise decomposition for an empirical cdf -/

section Deterministic

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- The pathwise decomposition with `G = F_n` the empirical cdf of `y_0, …, y_{n-1}`, combined
with the linear part (c) with weights `1/n`: for `u ∈ (0, 1)`,
`(J_u G⁻¹)(u) - (J_u F⁻¹)(u) = n⁻¹ ∑_j ψ_{y_j}(u) + ρ(u; G, F)`. -/
theorem intQuantileFn_empCdf_sub_eq (hneg : Integrable (fun y => max (-y) 0) μ) (y : ℕ → ℝ)
    {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    Integrable (fun t => remainderKernel u (empCdf y n t) (cdf μ t)) ∧
      intQuantileFn (empCdf y n) u - intQuantileFn (cdf μ) u =
        (n : ℝ)⁻¹ * ∑ j : Fin n, psiL μ (y j) u +
          ∫ t, remainderKernel u (empCdf y n t) (cdf μ t) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hG : ∀ t, ∑ j : Fin n, (n : ℝ)⁻¹ * (if y j ≤ t then (1 : ℝ) else 0) =
      empCdf y n t := by
    intro t
    rw [empCdf, Finset.sum_range, Finset.mul_sum]
  have hw1 : ∑ _j : Fin n, (n : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hnR]
  obtain ⟨-, hlin⟩ := neg_integral_finiteCdf_sub hneg (fun _ : Fin n => (n : ℝ)⁻¹)
    (fun j => y j) hw1 hu
  simp only [hG] at hlin
  obtain ⟨-, -, -, hr, heq⟩ := pathwise_decomposition (isCDF_cdf μ) (isCDF_empCdf y hn)
    (integrableOn_cdf_Iic hneg 0) (integrableOn_empCdf_Iic y n 0) hu
  refine ⟨hr, ?_⟩
  rw [heq, hlin, Finset.mul_sum]

end Deterministic

/-! ### The bootstrap decomposition in `L¹(0, 1)` -/

section Decomposition

variable {μ : Measure ℝ}

/-- The linear part `S_n^* = n^{-1/2} ∑_j (ψ_{x_{I_j}} - ψ_{x_j})` of the bootstrap process, in
`L¹(0, 1)`. -/
noncomputable def bootLinL1 (μ : Measure ℝ) (x : ℕ → ℝ) (n : ℕ) (I : Fin n → Fin n) :
    Lp ℝ 1 unifP :=
  (√(n : ℝ))⁻¹ • ∑ j : Fin n, (psiL1 μ (x (I j)) - psiL1 μ (x j))

variable [IsProbabilityMeasure μ]

theorem coeFn_psiL1 (hW : CondW μ) (y : ℝ) : (psiL1 μ y : ℝ → ℝ) =ᵐ[unifP] psiL μ y := by
  rw [psiL1_eq hW]
  exact (memLp_psiL hW y).coeFn_toLp

theorem coeFn_bootLinL1 (hW : CondW μ) (x : ℕ → ℝ) (n : ℕ) (I : Fin n → Fin n) :
    ∀ᵐ u ∂unifP, (bootLinL1 μ x n I : ℝ → ℝ) u =
      (√(n : ℝ))⁻¹ * ∑ j : Fin n, (psiL μ (x (I j)) u - psiL μ (x j) u) := by
  have h1 : (bootLinL1 μ x n I : ℝ → ℝ) =ᵐ[unifP] (√(n : ℝ))⁻¹ •
      ⇑(∑ j : Fin n, (psiL1 μ (x (I j)) - psiL1 μ (x j))) :=
    Lp.coeFn_smul _ _
  have h2 := Lp.coeFn_finsetSum (Finset.univ : Finset (Fin n))
    (fun j => psiL1 μ (x (I j)) - psiL1 μ (x j))
  have h3 : ∀ᵐ u ∂unifP, ∀ j ∈ (Finset.univ : Finset (Fin n)),
      ((psiL1 μ (x (I j)) - psiL1 μ (x j) : Lp ℝ 1 unifP) : ℝ → ℝ) u =
        psiL μ (x (I j)) u - psiL μ (x j) u := by
    refine (eventually_all_finset _).mpr fun j _ => ?_
    filter_upwards [Lp.coeFn_sub (psiL1 μ (x (I j))) (psiL1 μ (x j)),
      coeFn_psiL1 hW (x (I j)), coeFn_psiL1 hW (x j)] with u e1 e2 e3
    rw [e1, Pi.sub_apply, e2, e3]
  filter_upwards [h1, h2, h3] with u e1 e2 e3
  rw [e1, Pi.smul_apply, e2, Finset.sum_apply, Finset.sum_congr rfl e3, smul_eq_mul]

theorem coeFn_linL1 (hW : CondW μ) (x : ℕ → ℝ) (n : ℕ) :
    ∀ᵐ u ∂unifP, (linL1 μ x n : ℝ → ℝ) u =
      (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, psiL μ (x i) u := by
  have h3 : (linL1 μ x n : ℝ → ℝ) =ᵐ[unifP] (√(n : ℝ))⁻¹ •
      ⇑(∑ i ∈ Finset.range n, psiL1 μ (x i)) :=
    Lp.coeFn_smul _ _
  have h4 := Lp.coeFn_finsetSum (Finset.range n) (fun i => psiL1 μ (x i))
  have h5 : ∀ᵐ u ∂unifP, ∀ i ∈ Finset.range n,
      (psiL1 μ (x i) : ℝ → ℝ) u = psiL μ (x i) u :=
    (eventually_all_finset _).mpr fun i _ => coeFn_psiL1 hW (x i)
  filter_upwards [h3, h4, h5] with u e3 e4 e5
  rw [e3, Pi.smul_apply, e4, Finset.sum_apply, Finset.sum_congr rfl e5, smul_eq_mul]

/-- `√n · n⁻¹ = n^{-1/2}`. -/
theorem sqrt_mul_inv_natCast (n : ℕ) : √(n : ℝ) * (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  calc √(n : ℝ) * (n : ℝ)⁻¹ = √(n : ℝ) * (√(n : ℝ) * √(n : ℝ))⁻¹ := by
        rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
    _ = (√(n : ℝ))⁻¹ := by rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]

/-- The bootstrap decomposition `J_u𝓠_n^* = S_n^* + ρ_n^{F_n^*} - ρ_n^{F_n}`, in the form
`J_u𝓠_n^* - S_n^* + (J_u𝓠_n - n^{-1/2} ∑_i ψ_{x_i}) = ρ_n^{F_n^*}` (`J_u𝓠_n` minus its linear
part is `ρ_n^{F_n}`), almost everywhere on `(0, 1)`. -/
theorem bootRem_ae_eq (hW : CondW μ) (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (I : Fin n → Fin n) :
    (⇑(contToL1 (bootIqProcC x n I) - bootLinL1 μ x n I + (iqProcL1 μ x n - linL1 μ x n)))
      =ᵐ[unifP] fun u => √(n : ℝ) * ∫ t, remainderKernel u
        (empCdf (resample x n I) n t) (cdf μ t) := by
  have hiq : (iqProcL1 μ x n : ℝ → ℝ) =ᵐ[unifP] iqProc μ x n :=
    coeFn_iqProcL1 (integrableOn_genLorenz_of_condW hW) x n
  filter_upwards [Lp.coeFn_add (contToL1 (bootIqProcC x n I) - bootLinL1 μ x n I)
      (iqProcL1 μ x n - linL1 μ x n),
    Lp.coeFn_sub (contToL1 (bootIqProcC x n I)) (bootLinL1 μ x n I),
    Lp.coeFn_sub (iqProcL1 μ x n) (linL1 μ x n), contToL1_ae_eq (bootIqProcC x n I),
    coeFn_bootLinL1 hW x n I, hiq, coeFn_linL1 hW x n, ae_restrict_mem measurableSet_Ioo]
    with u e1 e2 e3 e4 e5 e6 e7 hu
  rw [e1, Pi.add_apply, e2, Pi.sub_apply, e3, Pi.sub_apply, e4, e5, e6, e7,
    projIcc_of_mem _ ⟨hu.1.le, hu.2.le⟩]
  obtain ⟨-, h⟩ := intQuantileFn_empCdf_sub_eq hW.1 (resample x n I) hn hu
  simp only [resample_coe] at h
  simp only [bootIqProcC, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
    empIntQuantileC_apply, smul_eq_mul, iqProc, empIntQuantile, genLorenz]
  rw [Finset.sum_range (fun i => psiL μ (x i) u), Finset.sum_sub_distrib]
  linear_combination √(n : ℝ) * h +
    (∑ j : Fin n, psiL μ (x (I j)) u) * sqrt_mul_inv_natCast n

/-- `‖ρ_n^{F_n^*}‖_{L¹} = (√n/2) ∫ (F_n^* - F)²` (the pathwise decomposition). -/
theorem norm_bootRem (hW : CondW μ) (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (I : Fin n → Fin n) :
    ‖contToL1 (bootIqProcC x n I) - bootLinL1 μ x n I + (iqProcL1 μ x n - linL1 μ x n)‖ =
      √(n : ℝ) / 2 * ∫ t, (empCdf (resample x n I) n t - cdf μ t) ^ 2 := by
  have hF := isCDF_cdf μ
  have hG := isCDF_empCdf (resample x n I) hn
  have hall : ∀ u ∈ Ioo (0 : ℝ) 1, Integrable fun t => remainderKernel u
      (empCdf (resample x n I) n t) (cdf μ t) := fun u hu =>
    (intQuantileFn_empCdf_sub_eq hW.1 _ hn hu).1
  rw [L1.norm_def, lintegral_congr_ae ((bootRem_ae_eq hW x hn I).mono fun u hu => by
    rw [hu, Real.enorm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (integral_nonneg fun _ => remainderKernel_nonneg _ _ _))])]
  simp_rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  have hmeas : AEStronglyMeasurable (fun t => (empCdf (resample x n I) n t -
      cdf μ t) ^ 2) volume :=
    ((hG.mono.measurable.sub hF.mono.measurable).pow_const 2).aestronglyMeasurable
  have hI := integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun t => sq_nonneg _) hmeas
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_pathwise_remainder hF hG hall,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    ENNReal.toReal_ofReal (by norm_num), ← hI]
  ring

/-- The coupling distance: `‖J_u𝓠_n^* - S_n^*‖_{L¹} ≤ ‖ρ_n^{F_n^*}‖_{L¹} + ‖ρ_n^{F_n}‖_{L¹}`. -/
theorem norm_contToL1_sub_bootLinL1_le (hW : CondW μ) (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n)
    (I : Fin n → Fin n) :
    ‖contToL1 (bootIqProcC x n I) - bootLinL1 μ x n I‖ ≤
      (√(n : ℝ) / 2 * ∫ t, (empCdf (resample x n I) n t - cdf μ t) ^ 2) +
        ‖iqProcL1 μ x n - linL1 μ x n‖ := by
  have h : contToL1 (bootIqProcC x n I) - bootLinL1 μ x n I =
      (contToL1 (bootIqProcC x n I) - bootLinL1 μ x n I + (iqProcL1 μ x n - linL1 μ x n)) -
        (iqProcL1 μ x n - linL1 μ x n) := by
    abel
  rw [h]
  refine (norm_sub_le _ _).trans_eq ?_
  rw [norm_bootRem hW x hn I]

/-! ### Measurability -/

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}

theorem measurable_linL1 (hX : ∀ i, Measurable (X i)) (hW : CondW μ) (n : ℕ) :
    Measurable fun ω => linL1 μ (fun i => X i ω) n := by
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  have hc := (psiL1_props hW).1
  exact (Finset.measurable_sum _ fun i _ => hc.measurable.comp (hX i)).const_smul
    ((√(n : ℝ))⁻¹)

theorem measurable_bootLinL1 (hX : ∀ i, Measurable (X i)) (hW : CondW μ) (n : ℕ)
    (I : Fin n → Fin n) : Measurable fun ω => bootLinL1 μ (fun i => X i ω) n I := by
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  have hc := (psiL1_props hW).1
  exact (Finset.measurable_sum _ fun j _ => (hc.measurable.comp (hX _)).sub
    (hc.measurable.comp (hX _))).const_smul ((√(n : ℝ))⁻¹)

omit [IsProbabilityMeasure μ] in
theorem measurable_contToL1_bootIqProcC (hX : ∀ i, Measurable (X i)) (n : ℕ)
    (I : Fin n → Fin n) : Measurable fun ω => contToL1 (bootIqProcC (fun i => X i ω) n I) :=
  contToL1.continuous.measurable.comp
    ((measurable_bootIqProcC n I).comp (measurable_pi_iff.mpr hX))

end Decomposition

/-! ### Probabilistic lemmas -/

section Probability

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Slutsky's lemma in the form used here: if `U_n ⇝ ν` and `U_n - V_n → 0` in probability,
then `V_n ⇝ ν`. -/
theorem tendstoInDistribution_of_sub_tendstoInMeasure {E : Type} [NormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {U V : ℕ → Ω → E}
    {ν : Measure E} [IsProbabilityMeasure ν]
    (hU : TendstoInDistribution U atTop id (fun _ => P) ν)
    (hUV : TendstoInMeasure P (fun n ω => U n ω - V n ω) atTop (fun _ => 0))
    (hV : ∀ n, AEMeasurable (V n) P) : TendstoInDistribution V atTop id (fun _ => P) ν := by
  refine tendstoInDistribution_of_tendstoInMeasure_sub V id hU ?_ hV
  rw [tendstoInMeasure_iff_norm] at hUV ⊢
  intro δ hδ
  refine (hUV δ hδ).congr fun n => ?_
  congr 1
  ext ω
  simp only [mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply, sub_zero, norm_sub_rev]

/-- A random element dominated in norm by `|g| + c` with `g ∈ L²` is in `L²`. -/
theorem memLp_two_of_norm_le {E : Type} [NormedAddCommGroup E] {f : Ω → E}
    (hf : AEStronglyMeasurable f P) {g : Ω → ℝ} (hg : MemLp g 2 P) (c : ℝ)
    (h : ∀ ω, ‖f ω‖ ≤ |g ω| + c) : MemLp f 2 P :=
  (hg.norm.add (memLp_const c)).mono' hf (ae_of_all _ fun ω => by
    simp only [Pi.add_apply, Real.norm_eq_abs]
    exact h ω)

/-- The conclusion of the bootstrap theorem from its ingredients: if the conditional laws of
`S_n^*` converge to `ν` almost surely, and `d(Y_n^*, S_n^*) ≤ T_n^* + R_n` where
`E[P*(T_n^* > η)] → 0` for every `η > 0` and `R_n → 0` in probability, then
`d_BL(𝓛*(Y_n^*), ν) → 0` in probability. The coupling bound gives
`d_BL(𝓛*(Y_n^*), 𝓛*(S_n^*)) ≤ E*[2 ∧ (T_n^* + R_n)] ≤ 2 P*(T_n^* > η) + η + R_n`, and Markov's
inequality bounds the first term. -/
theorem tendsto_measure_dBL_of_coupling {B : Type} [NormedAddCommGroup B]
    [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B] (ν : Measure B)
    [IsProbabilityMeasure ν] (Y S : ∀ n : ℕ, Ω → (Fin n → Fin n) → B)
    (T : ∀ n : ℕ, Ω → (Fin n → Fin n) → ℝ) (R : ℕ → Ω → ℝ)
    (hSm : ∀ n I, Measurable fun ω => S n ω I)
    (hS : ∀ᵐ ω ∂P, Tendsto (fun n => dBL (bootLaw n fun I => S n ω I) ν) atTop (𝓝 0))
    (hR0 : ∀ n ω, 0 ≤ R n ω)
    (hdist : ∀ n, 0 < n → ∀ ω I, dist (Y n ω I) (S n ω I) ≤ T n ω I + R n ω)
    (hTm : ∀ η > 0, ∀ n, Measurable fun ω => bootMean n fun I =>
      if η < T n ω I then 1 else 0)
    (hT : ∀ η > 0, Tendsto (fun n => ∫ ω, bootMean n (fun I =>
      if η < T n ω I then 1 else 0) ∂P) atTop (𝓝 0))
    (hR : ∀ δ > 0, Tendsto (fun n => P {ω | δ ≤ R n ω}) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => P {ω | ε < dBL (bootLaw n fun I => Y n ω I) ν}) atTop (𝓝 0) := by
  set η := ε / 6 with hη
  have hη0 : 0 < η := by positivity
  -- the linear part
  have h1 : Tendsto (fun n => P {ω | ε / 2 ≤ dBL (bootLaw n fun I => S n ω I) ν}) atTop
      (𝓝 0) := by
    have hm : ∀ n, AEStronglyMeasurable (fun ω => dBL (bootLaw n fun I => S n ω I) ν) P :=
      fun n => by
        have : Nonempty (Fin n → Fin n) := ⟨id⟩
        exact (measurable_dBL_unifLaw (T := fun I ω => S n ω I) (hSm n) ν).aestronglyMeasurable
    have h := tendstoInMeasure_iff_norm.mp (tendstoInMeasure_of_tendsto_ae hm hS) (ε / 2)
      (by positivity)
    refine h.congr fun n => ?_
    congr 1
    ext ω
    simp only [mem_ofPred_eq, sub_zero, Real.norm_eq_abs, abs_of_nonneg (dBL_nonneg _ _)]
  -- Markov's inequality for `P*(T_n^* > η)`
  have h2 : Tendsto (fun n => P {ω | η / 2 ≤ bootMean n fun I =>
      if η < T n ω I then 1 else 0}) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => ENNReal.ofReal ((∫ ω, bootMean n (fun I =>
        if η < T n ω I then 1 else 0) ∂P) / (η / 2))) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal ((hT η hη0).div_const (η / 2))
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => bot_le) fun n => ?_
    have hM0 : ∀ ω, 0 ≤ bootMean n fun I => if η < T n ω I then (1 : ℝ) else 0 := fun ω =>
      bootMean_nonneg_of_forall_nonneg fun I => by split_ifs <;> norm_num
    have hM1 : ∀ ω, (bootMean n fun I => if η < T n ω I then (1 : ℝ) else 0) ≤ 1 := fun ω =>
      (bootMean_le_bootMean_of_le fun I => by split_ifs <;> norm_num).trans_eq
        (bootMean_const_of_any n 1)
    have hint : Integrable (fun ω => bootMean n fun I => if η < T n ω I then (1 : ℝ) else 0) P :=
      Integrable.of_bound (hTm η hη0 n).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hM0 ω)]
        exact hM1 ω)
    have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hM0) hint (η / 2)
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact hmk
  -- the remainder
  have h3 := hR η hη0
  have hsum := (h1.add h2).add h3
  rw [add_zero, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
    (add_le_add_left (measure_union_le _ _) _))
  have : Nonempty (Fin n → Fin n) := ⟨id⟩
  simp only [mem_ofPred_eq] at hω
  by_contra hc
  simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hc
  obtain ⟨⟨c1, c2⟩, c3⟩ := hc
  have hdBL := dBL_triangle (bootLaw n fun I => Y n ω I) (bootLaw n fun I => S n ω I) ν
  have hcpl := dBL_bootLaw_le (fun I => Y n ω I) (fun I => S n ω I)
  have hb : (bootMean n fun I => min 2 (dist (Y n ω I) (S n ω I))) ≤
      bootMean n fun I => 2 * (if η < T n ω I then 1 else 0) + (η + R n ω) := by
    refine bootMean_le_bootMean_of_le fun I => ?_
    have hd := hdist n hn ω I
    split_ifs with h
    · linarith [min_le_left 2 (dist (Y n ω I) (S n ω I)), hR0 n ω]
    · linarith [min_le_right 2 (dist (Y n ω I) (S n ω I)), not_lt.mp h]
  rw [bootMean_two_mul_add_const] at hb
  linarith

end Probability

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} {X : ℕ → Ω → ℝ}

/-- `E[K(X₁)²] < ∞` under `E[X₋²] < ∞` and (R2). -/
theorem memLp_intSurvivalFn_of_condC2 (hX : IIDSample μ P X) (h2 : LeftSecondMoment μ)
    (hC2 : CondC2 μ) : MemLp (fun ω => intSurvivalFn (cdf μ) (X 0 ω)) 2 P := by
  have := hX.isProbabilityMeasure
  have hmap := hX.map_eq
  subst hmap
  exact (memLp_intSurvivalFn_iff (hX.measurable 0)).mpr ⟨h2, condC2_imp_condC3 hC2⟩

/-- **The bootstrap in `L¹(0, 1)`**, under `E[X₋²] < ∞` and (R2). -/
theorem bootstrap_integral_l1 (hX : IIDSample μ P X) (h2 : LeftSecondMoment μ)
    (hC2 : CondC2 μ) :
    CondW μ ∧ ∃ ν : Measure (Lp ℝ 1 unifP), ∃ _ : IsGaussian ν,
      (∀ L : StrongDual ℝ (Lp ℝ 1 unifP), ∫ f, L f ∂ν = 0) ∧
      TendstoInDistribution (fun n ω => iqProcL1 μ (fun i => X i ω) n) atTop id
        (fun _ => P) ν ∧
      TendstoInMeasure P (fun n ω => iqProcL1 μ (fun i => X i ω) n -
        linL1 μ (fun i => X i ω) n) atTop (fun _ => 0) ∧
      TendstoInDistribution (fun n ω => linL1 μ (fun i => X i ω) n) atTop id
        (fun _ => P) ν ∧
      (∀ n I, Measurable fun ω => contToL1 (bootIqProcC (fun i => X i ω) n I)) ∧
      ∀ ε > 0, Tendsto (fun n => P {ω | ε < dBL (bootLaw n fun I =>
        contToL1 (bootIqProcC (fun i => X i ω) n I)) ν}) atTop (𝓝 0) := by
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  have := hX.isProbabilityMeasure
  have hXm := hX.measurable
  -- (a): the limit, the remainder, and Slutsky's lemma
  obtain ⟨hW, ν, hG, hc, hconv⟩ := primitive_l1 hX h2 hC2
  have hK := memLp_intSurvivalFn_of_condC2 hX h2 hC2
  have hD := tendstoInMeasure_iqProcL1_sub_linL1 hX hW hC2
  have hlin : TendstoInDistribution (fun n ω => linL1 μ (fun i => X i ω) n) atTop id
      (fun _ => P) ν :=
    tendstoInDistribution_of_sub_tendstoInMeasure hconv hD fun n =>
      (measurable_linL1 hXm hW n).aemeasurable
  refine ⟨hW, ν, hG, hc, hconv, hD, hlin, measurable_contToL1_bootIqProcC hXm, ?_⟩
  -- (b): the `L¹` bootstrap `banachBootstrap_l1` for the linear part, with `ψ = psiL1`
  intro ε hε
  have hpg : ∫⁻ s, (∫⁻ ω, ENNReal.ofReal (psiL μ (X 0 ω) s ^ 2) ∂P) ^ ((1 : ℝ) / 2) ∂unifP
      < ∞ := by
    have e : ∀ s, ∫⁻ ω, ENNReal.ofReal (psiL μ (X 0 ω) s ^ 2) ∂P =
        ∫⁻ y, ENNReal.ofReal (psiL μ y s ^ 2) ∂μ := fun s => by
      have h := lintegral_map (μ := P) (f := fun y => ENNReal.ofReal (psiL μ y s ^ 2))
        (ENNReal.measurable_ofReal.comp (((measurable_uncurry_psiL μ).comp
          (measurable_id.prodMk measurable_const)).pow_const 2)) (hXm 0)
      rw [hX.map_eq] at h
      exact h.symm
    simp_rw [e]
    exact lintegral_sqrt_psiL_lt_top h2 hC2
  have hlin' : TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ •
      ∑ i ∈ Finset.range n, (memLp_psiL hW (X i ω)).toLp (psiL μ (X i ω))) atTop id
      (fun _ => P) ν := by
    refine hlin.congr (fun n => ae_of_all _ fun ω => ?_) EventuallyEq.rfl
    exact linL1_eq hW _ n
  have hS0 := banachBootstrap_l1 P unifP X hX (psiL μ) (measurable_uncurry_psiL μ)
    (memLp_psiL hW) (ae_integrable_psiL_and_integral_eq_zero hX hW.1) hpg ν hlin'
  have hS : ∀ᵐ ω ∂P, Tendsto (fun n => dBL (bootLaw n fun I =>
      bootLinL1 μ (fun i => X i ω) n I) ν) atTop (𝓝 0) := by
    filter_upwards [hS0] with ω h
    refine h.congr fun n => ?_
    simp only [bootLinL1, psiL1_eq hW]
  -- the remainder and the coupling
  have hR : ∀ δ > 0, Tendsto (fun n => P {ω | δ ≤ ‖iqProcL1 μ (fun i => X i ω) n -
      linL1 μ (fun i => X i ω) n‖}) atTop (𝓝 0) := fun δ hδ => by
    simpa only [sub_zero] using tendstoInMeasure_iff_norm.mp hD δ hδ
  exact tendsto_measure_dBL_of_coupling ν
    (fun n ω I => contToL1 (bootIqProcC (fun i => X i ω) n I))
    (fun n ω I => bootLinL1 μ (fun i => X i ω) n I)
    (fun n ω I => √(n : ℝ) / 2 * ∫ t, (empCdf (resample (fun i => X i ω) n I) n t -
      cdf μ t) ^ 2)
    (fun n ω => ‖iqProcL1 μ (fun i => X i ω) n - linL1 μ (fun i => X i ω) n‖)
    (fun n I => measurable_bootLinL1 hXm hW n I) hS (fun _ _ => norm_nonneg _)
    (fun n hn ω I => by
      rw [dist_eq_norm]
      exact norm_contToL1_sub_bootLinL1_le hW _ hn I)
    (fun η hη => (tendsto_bootMean_remainder hX hK hη).1)
    (fun η hη => (tendsto_bootMean_remainder hX hK hη).2) hR hε

/-- **The bootstrap in `A(0, 1)`**, under `E[K(X₁)²] < ∞`. -/
theorem bootstrap_integral_alexiewicz
 (hX : IIDSample μ P X)
    (hK : MemLp (fun ω => intSurvivalFn (cdf μ) (X 0 ω)) 2 P) :
    CondW μ ∧ ∃ ν : Measure C(unitInterval, ℝ), ∃ _ : IsGaussian ν,
      (∀ L : StrongDual ℝ C(unitInterval, ℝ), ∫ g, L g ∂ν = 0) ∧
      TendstoInDistribution (fun n ω => primL1 (iqProcL1 μ (fun i => X i ω) n)) atTop id
        (fun _ => P) ν ∧
      TendstoInMeasure P (fun n ω => primL1 (iqProcL1 μ (fun i => X i ω) n) -
        primL1 (linL1 μ (fun i => X i ω) n)) atTop (fun _ => 0) ∧
      TendstoInDistribution (fun n ω => primL1 (linL1 μ (fun i => X i ω) n)) atTop id
        (fun _ => P) ν ∧
      (∀ n I, Measurable fun ω => primL1 (contToL1 (bootIqProcC (fun i => X i ω) n I))) ∧
      ∀ ε > 0, Tendsto (fun n => P {ω | ε < dBL (bootLaw n fun I =>
        primL1 (contToL1 (bootIqProcC (fun i => X i ω) n I))) ν}) atTop (𝓝 0) := by
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  have := hX.isProbabilityMeasure
  have hXm := hX.measurable
  -- (a): the limit, the remainder (`‖primL1 g‖ ≤ ‖g‖`), and Slutsky's lemma
  obtain ⟨hiff, hW, ν, hG, hc, -, hconv, -, -⟩ := primitive_alexiewicz hX hK
  have hD := tendstoInMeasure_iqProcL1_sub_linL1_of_C3 hX hW (hiff.mp hK).2
  have hDp : TendstoInMeasure P (fun n ω => primL1 (iqProcL1 μ (fun i => X i ω) n) -
      primL1 (linL1 μ (fun i => X i ω) n)) atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm] at hD ⊢
    intro δ hδ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hD δ hδ)
      (fun _ => bot_le) fun n => measure_mono fun ω hω => ?_
    simp only [mem_ofPred_eq, sub_zero] at hω ⊢
    rw [← map_sub] at hω
    exact hω.trans (norm_primL1_apply_le _)
  have hlin : TendstoInDistribution (fun n ω => primL1 (linL1 μ (fun i => X i ω) n)) atTop id
      (fun _ => P) ν :=
    tendstoInDistribution_of_sub_tendstoInMeasure hconv hDp fun n =>
      (primL1.continuous.measurable.comp (measurable_linL1 hXm hW n)).aemeasurable
  refine ⟨hW, ν, hG, hc, hconv, hDp, hlin, fun n I =>
    primL1.continuous.measurable.comp (measurable_contToL1_bootIqProcC hXm n I), ?_⟩
  -- (b): `BanachBootstrap` for the linear part, with `ψ = primL1 ∘ psiL1`
  intro ε hε
  obtain ⟨hψc, hψi, hψ0, hψb⟩ := psiL1_props hW
  have hψi' : Integrable (fun ω => psiL1 μ (X 0 ω)) P := by
    have h := integrable_map_measure (μ := P) (g := psiL1 μ)
      hψc.measurable.aestronglyMeasurable (hXm 0).aemeasurable
    rw [hX.map_eq] at h
    exact h.mp hψi
  have hψ0' : ∫ ω, psiL1 μ (X 0 ω) ∂P = 0 := by
    have h := integral_map (μ := P) (f := psiL1 μ) (hXm 0).aemeasurable
      hψc.measurable.aestronglyMeasurable
    rw [hX.map_eq] at h
    rw [← h, hψ0]
  have hKi : ∫ y, |intSurvivalFn (cdf μ) y| ∂μ = ∫ ω, |intSurvivalFn (cdf μ) (X 0 ω)| ∂P := by
    have h := integral_map (μ := P) (f := fun y => |intSurvivalFn (cdf μ) y|) (hXm 0).aemeasurable
      (isCDF_cdf μ).continuous_intSurvivalFn.abs.aestronglyMeasurable
    rw [hX.map_eq] at h
    exact h
  have hψc' : Continuous fun x => primL1 (psiL1 μ x) := primL1.continuous.comp hψc
  have hψ2 : MemLp (fun ω => primL1 (psiL1 μ (X 0 ω))) 2 P :=
    memLp_two_of_norm_le (hψc'.comp_aestronglyMeasurable (hXm 0).aestronglyMeasurable) hK _
      fun ω => (norm_primL1_apply_le _).trans ((hψb (X 0 ω)).trans_eq (by rw [hKi]))
  have hψ0'' : ∫ ω, primL1 (psiL1 μ (X 0 ω)) ∂P = 0 := by
    rw [primL1.integral_comp_comm hψi', hψ0', map_zero]
  have hlin' : TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ •
      ∑ i ∈ Finset.range n, primL1 (psiL1 μ (X i ω))) atTop id (fun _ => P) ν := by
    have heq : (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ •
        ∑ i ∈ Finset.range n, primL1 (psiL1 μ (X i ω))) =
        fun n ω => primL1 (linL1 μ (fun i => X i ω) n) := by
      funext n ω
      rw [linL1, map_smul, map_sum]
    rw [heq]
    exact hlin
  have hS := External.banachBootstrap P μ X hX (fun x => primL1 (psiL1 μ x)) hψc'.measurable hψ2
    hψ0'' ν hlin'
  have hSeq : ∀ (n : ℕ) ω (I : Fin n → Fin n), (√(n : ℝ))⁻¹ • ∑ j : Fin n,
      (primL1 (psiL1 μ (X (I j) ω)) - primL1 (psiL1 μ (X j ω))) =
      primL1 (bootLinL1 μ (fun i => X i ω) n I) := by
    intro n ω I
    rw [bootLinL1, map_smul, map_sum]
    simp only [map_sub]
  simp only [hSeq] at hS
  -- the remainder and the coupling
  have hR : ∀ δ > 0, Tendsto (fun n => P {ω | δ ≤ ‖iqProcL1 μ (fun i => X i ω) n -
      linL1 μ (fun i => X i ω) n‖}) atTop (𝓝 0) := fun δ hδ => by
    simpa only [sub_zero] using tendstoInMeasure_iff_norm.mp hD δ hδ
  exact tendsto_measure_dBL_of_coupling ν
    (fun n ω I => primL1 (contToL1 (bootIqProcC (fun i => X i ω) n I)))
    (fun n ω I => primL1 (bootLinL1 μ (fun i => X i ω) n I))
    (fun n ω I => √(n : ℝ) / 2 * ∫ t, (empCdf (resample (fun i => X i ω) n I) n t -
      cdf μ t) ^ 2)
    (fun n ω => ‖iqProcL1 μ (fun i => X i ω) n - linL1 μ (fun i => X i ω) n‖)
    (fun n I => primL1.continuous.measurable.comp (measurable_bootLinL1 hXm hW n I)) hS
    (fun _ _ => norm_nonneg _)
    (fun n hn ω I => by
      rw [dist_eq_norm, ← map_sub]
      exact (norm_primL1_apply_le _).trans (norm_contToL1_sub_bootLinL1_le hW _ hn I))
    (fun η hη => (tendsto_bootMean_remainder hX hK hη).1)
    (fun η hη => (tendsto_bootMean_remainder hX hK hη).2) hR hε

end QuantileProcess.IntegratedQuantile
