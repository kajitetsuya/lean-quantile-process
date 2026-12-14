/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.Core.Empirical.Modulus

/-!
# Chaining for the resampled uniform vector (bootstrap)

The chaining bound `DKS.bad_le` uses only one property of the law of the sample: the fourth
moment of every increment of the uniform empirical process is at most
`κ ((b - a)/n + 3 (b - a)²)`. `DKS.bad_le_of` is that bound for an arbitrary probability law `ρ`
on `ℝⁿ`, with constant `22 κ / c⁴`.

For Efron's bootstrap, let `U = (U_1, …, U_n)` be i.i.d. uniform and `I : Fin n → Fin n` an
independent uniform index map. The resampled vector `U ∘ I` has law `ρBoot n`. Given `U`, the
bootstrap increment is a sum of i.i.d. bounded variables with mean `P_n(a, b] - (b - a)`.
Splitting off this mean and integrating over `U` gives the fourth-moment bound with `κ = 64`
(`integral_incr_pow_four_le_boot`). Hence `ρBoot n (¬ Good) ≤ 1408 / c⁴` (`DKS.bootBad_le`).
-/

namespace QuantileProcess.Core

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### The chaining bound for an arbitrary law -/

section General

variable {n : ℕ} (ρ : Measure (Fin n → ℝ)) [IsProbabilityMeasure ρ] {κ : ℝ}

theorem DKS.markov_of (_hκ : 0 ≤ κ) {a b : ℝ} (hab : a ≤ b) (hb : b - a ≤ 1)
    (hmom : ∫ u, DKS.incr n a b u ^ 4 ∂ρ ≤ κ * ((b - a) / n + 3 * (b - a) ^ 2))
    {l : ℝ} (hl : 0 < l) :
    ρ {u | l < |DKS.incr n a b u|} ≤
      ENNReal.ofReal (κ * ((b - a) / n + 3 * (b - a) ^ 2) / l ^ 4) := by
  have hint : Integrable (fun u => DKS.incr n a b u ^ 4) ρ :=
    DKS.integrable_of_bdd ((DKS.measurable_incr n a b).pow_const 4) (√(n : ℝ) ^ 4) fun u => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (DKS.abs_incr_le_sqrt hab hb u) 4
  have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun u => by positivity) hint (l ^ 4)
  have hsub : {u | l < |DKS.incr n a b u|} ⊆ {u | l ^ 4 ≤ DKS.incr n a b u ^ 4} := fun u hu => by
    have := pow_le_pow_left₀ hl.le (le_of_lt hu) 4
    simpa [Even.pow_abs (by decide : Even 4)] using this
  have hl4 : 0 < l ^ 4 := by positivity
  have hreal : ρ.real {u | l < |DKS.incr n a b u|} ≤
      κ * ((b - a) / n + 3 * (b - a) ^ 2) / l ^ 4 := by
    rw [le_div_iff₀ hl4]
    calc ρ.real {u | l < |DKS.incr n a b u|} * l ^ 4
        ≤ l ^ 4 * ρ.real {u | l ^ 4 ≤ DKS.incr n a b u ^ 4} := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (measureReal_mono hsub) hl4.le
      _ ≤ _ := hmk.trans hmom
  rw [← ENNReal.ofReal_toReal (measure_ne_top ρ _)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- **The chaining bound for an arbitrary law** with fourth-moment constant `κ`. -/
theorem DKS.bad_le_of (hn : 0 < n) (hκ : 0 ≤ κ)
    (hmom : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      ∫ u, DKS.incr n a b u ^ 4 ∂ρ ≤ κ * ((b - a) / n + 3 * (b - a) ^ 2))
    {c : ℝ} (hc : 0 < c) :
    ρ {u | ¬ DKS.Good n c (DKS.level n) u} ≤ ENNReal.ofReal (22 * κ / c ^ 4) := by
  set K := DKS.level n
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set y : ℕ → ℝ := fun j => κ * (5 * ((2 : ℝ) ^ j)⁻¹ ^ 2 / (c * (9 / 10) ^ j) ^ 4) with hy
  have hsub : {u | ¬ DKS.Good n c K u} ⊆ ⋃ j ∈ Finset.range (K + 1), ⋃ m ∈ Finset.range (2 ^ j),
      {u | c * (9 / 10) ^ j < |DKS.incr n ((m : ℝ) / 2 ^ j) (((m : ℝ) + 1) / 2 ^ j) u|} := by
    intro u hu
    simp only [DKS.Good, not_forall, not_le, mem_ofPred_eq] at hu
    obtain ⟨j, hj, m, hm, h⟩ := hu
    simp only [mem_iUnion, Finset.mem_range, mem_ofPred_eq]
    exact ⟨j, by omega, m, hm, h⟩
  have hterm : ∀ j ∈ Finset.range (K + 1), ∀ m ∈ Finset.range (2 ^ j),
      ρ {u | c * (9 / 10) ^ j < |DKS.incr n ((m : ℝ) / 2 ^ j) (((m : ℝ) + 1) / 2 ^ j) u|} ≤
        ENNReal.ofReal (y j) := by
    intro j hj m hm
    rw [Finset.mem_range] at hj hm
    have h2 : (0 : ℝ) < 2 ^ j := by positivity
    have hmR : (m : ℝ) + 1 ≤ 2 ^ j := by exact_mod_cast hm
    have hlen : ((m : ℝ) + 1) / 2 ^ j - (m : ℝ) / 2 ^ j = ((2 : ℝ) ^ j)⁻¹ := by
      field_simp; ring
    have hab : (m : ℝ) / 2 ^ j ≤ ((m : ℝ) + 1) / 2 ^ j := by gcongr; linarith
    have hb1 : ((m : ℝ) + 1) / 2 ^ j ≤ 1 := (div_le_one h2).mpr hmR
    refine (DKS.markov_of ρ hκ hab (by rw [hlen]; exact inv_le_one_of_one_le₀ (one_le_pow₀
      (by norm_num))) (hmom _ _ (by positivity) hab hb1) (by positivity)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [hlen, hy, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity)) hκ
    have hjK : (2 : ℝ) ^ j ≤ 2 * n := by
      have : 2 ^ j ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this.trans (DKS.two_pow_level_le hn)
    have : ((2 : ℝ) ^ j)⁻¹ / n ≤ 2 * ((2 : ℝ) ^ j)⁻¹ ^ 2 := by
      rw [div_le_iff₀ hnR]
      have hi : 0 < ((2 : ℝ) ^ j)⁻¹ := by positivity
      have : ((2 : ℝ) ^ j)⁻¹ * 2 ^ j = 1 := inv_mul_cancel₀ h2.ne'
      nlinarith
    linarith
  have hyj : ∀ j, (2 : ℝ) ^ j * y j = κ * (5 / c ^ 4 * (5000 / 6561) ^ j) := fun j => by
    have e1 : (c * (9 / 10 : ℝ) ^ j) ^ 4 = c ^ 4 * (6561 / 10000 : ℝ) ^ j := by
      rw [mul_pow, ← pow_mul, mul_comm j 4, pow_mul]; norm_num
    have e2 : (5000 / 6561 : ℝ) ^ j = 1 / 2 ^ j / (6561 / 10000 : ℝ) ^ j := by
      rw [← one_div_pow, ← div_pow]; norm_num
    simp only [hy]
    rw [e1, e2]
    field_simp
  calc ρ {u | ¬ DKS.Good n c K u}
      ≤ ∑ j ∈ Finset.range (K + 1), ∑ m ∈ Finset.range (2 ^ j),
          ρ {u | c * (9 / 10) ^ j < |DKS.incr n ((m : ℝ) / 2 ^ j) (((m : ℝ) + 1) / 2 ^ j) u|} :=
        (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun j _ => measure_biUnion_finset_le _ _))
    _ ≤ ∑ j ∈ Finset.range (K + 1), ∑ _m ∈ Finset.range (2 ^ j), ENNReal.ofReal (y j) :=
        Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun m hm => hterm j hj m hm
    _ = ENNReal.ofReal (∑ j ∈ Finset.range (K + 1), κ * (5 / c ^ 4 * (5000 / 6561) ^ j)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hyj, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 ^ j by positivity)]
        norm_cast
    _ ≤ ENNReal.ofReal (22 * κ / c ^ 4) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.range_eq_Ico]
        have hg := geom_sum_Ico_le_of_lt_one (m := 0) (n := K + 1)
          (by norm_num : (0 : ℝ) ≤ 5000 / 6561) (by norm_num)
        have hc4 : 0 < 5 / c ^ 4 := by positivity
        have h1 : 5 / c ^ 4 * ∑ i ∈ Finset.Ico 0 (K + 1), (5000 / 6561 : ℝ) ^ i ≤ 22 / c ^ 4 :=
          calc 5 / c ^ 4 * ∑ i ∈ Finset.Ico 0 (K + 1), (5000 / 6561 : ℝ) ^ i
              ≤ 5 / c ^ 4 * ((5000 / 6561) ^ 0 / (1 - 5000 / 6561)) :=
                mul_le_mul_of_nonneg_left hg hc4.le
            _ ≤ 22 / c ^ 4 := by
                rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
                norm_num
        calc κ * (5 / c ^ 4 * ∑ i ∈ Finset.Ico 0 (K + 1), (5000 / 6561 : ℝ) ^ i)
            ≤ κ * (22 / c ^ 4) := mul_le_mul_of_nonneg_left h1 hκ
          _ = 22 * κ / c ^ 4 := by ring

end General

/-! ### The uniform index map -/

/-- The uniform law on `Fin n`. -/
noncomputable def unifFin (n : ℕ) : Measure (Fin n) := (n : ℝ≥0∞)⁻¹ • Measure.count

theorem isProbabilityMeasure_unifFin {n : ℕ} (hn : 0 < n) : IsProbabilityMeasure (unifFin n) :=
  ⟨by
    rw [unifFin, Measure.smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin, smul_eq_mul]
    simp only [ENat.toENNReal_coe]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n)⟩

theorem integral_unifFin {n : ℕ} (f : Fin n → ℝ) :
    ∫ k, f k ∂unifFin n = (n : ℝ)⁻¹ * ∑ k, f k := by
  rw [unifFin, integral_smul_measure, integral_count, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul]

/-- The law of the uniform index map `I : Fin n → Fin n`. -/
noncomputable def bootPi (n : ℕ) : Measure (Fin n → Fin n) := Measure.pi fun _ => unifFin n

/-! ### The fourth moment of the resampled increment -/

theorem pow_four_add_le (x y : ℝ) : (x + y) ^ 4 ≤ 8 * x ^ 4 + 8 * y ^ 4 := by
  have h1 : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x - y)]
  have h2 : (x ^ 2 + y ^ 2) ^ 2 ≤ 2 * (x ^ 4 + y ^ 4) := by nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]
  calc (x + y) ^ 4 = ((x + y) ^ 2) ^ 2 := by ring
    _ ≤ (2 * (x ^ 2 + y ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = 4 * (x ^ 2 + y ^ 2) ^ 2 := by ring
    _ ≤ 8 * x ^ 4 + 8 * y ^ 4 := by linarith

/-- The empirical mass `P_n(a, b]` of a sample. -/
noncomputable def DKS.mass (n : ℕ) (a b : ℝ) (u : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, DKS.ind a b (u i)

theorem DKS.mass_mem_Icc (n : ℕ) (a b : ℝ) (u : Fin n → ℝ) : DKS.mass n a b u ∈ Icc (0 : ℝ) 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [DKS.mass]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : 0 ≤ ∑ i, DKS.ind a b (u i) := Finset.sum_nonneg fun i _ => DKS.ind_nonneg _ _ _
  have h1 : ∑ i, DKS.ind a b (u i) ≤ n := by
    calc ∑ i, DKS.ind a b (u i) ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => DKS.ind_le_one _ _ _
      _ = n := by simp
  refine ⟨by unfold DKS.mass; positivity, ?_⟩
  unfold DKS.mass
  rw [inv_mul_le_iff₀ hnR]; linarith

theorem DKS.incr_comp_eq {n : ℕ} (hn : 0 < n) (a b : ℝ) (u : Fin n → ℝ) (I : Fin n → Fin n) :
    DKS.incr n a b (u ∘ I) = (√(n : ℝ))⁻¹ * ∑ j, (DKS.ind a b (u (I j)) - DKS.mass n a b u) +
      DKS.incr n a b u := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum : ∑ i, DKS.ind a b (u i) = n * DKS.mass n a b u := by
    unfold DKS.mass; field_simp
  unfold DKS.incr
  simp only [Function.comp_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hsum]
  ring

/-- Given the sample `u`, `E_I (𝔾_n(u ∘ I)(a, b])⁴ ≤ 8 (p/n + 3p²) + 8 𝔾_n(u)(a, b]⁴` with
`p = P_n(a, b]`. -/
theorem DKS.integral_incr_comp_pow_four_le {n : ℕ} (hn : 0 < n) {a b : ℝ} (hab : a ≤ b)
    (hb1 : b - a ≤ 1) (u : Fin n → ℝ) :
    ∫ I, DKS.incr n a b (u ∘ I) ^ 4 ∂bootPi n ≤
      8 * (DKS.mass n a b u / n + 3 * DKS.mass n a b u ^ 2) + 8 * DKS.incr n a b u ^ 4 := by
  have := isProbabilityMeasure_unifFin hn
  have hbp : IsProbabilityMeasure (bootPi n) := by unfold bootPi; infer_instance
  set p := DKS.mass n a b u with hp
  have hpI := DKS.mass_mem_Icc n a b u
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set Z : Fin n → (Fin n → Fin n) → ℝ := fun j I => DKS.ind a b (u (I j)) - p with hZ
  have hind : iIndepFun Z (bootPi n) :=
    iIndepFun_pi (X := fun _ k => DKS.ind a b (u k) - p) fun _ =>
      (measurable_of_countable _).aemeasurable
  have hm : ∀ j, Measurable (Z j) := fun j => measurable_of_countable _
  have hbd : ∀ j I, |Z j I| ≤ 1 := fun j I => by
    have h1 := DKS.ind_nonneg a b (u (I j)); have h2 := DKS.ind_le_one a b (u (I j))
    rw [abs_le]; constructor <;> simp only [hZ] <;> linarith [hpI.1, hpI.2]
  have hsum : ∑ k, DKS.ind a b (u k) = n * p := by
    simp only [hp, DKS.mass]; field_simp
  have h0 : ∀ j, ∫ I, Z j I ∂bootPi n = 0 := fun j => by
    simp only [hZ, bootPi]
    rw [integral_comp_eval (μ := fun _ => unifFin n) (i := j)
      (f := fun k => DKS.ind a b (u k) - p) (measurable_of_countable _).aestronglyMeasurable,
      integral_unifFin, Finset.sum_sub_distrib, hsum]
    simp
  have hind2 : ∀ k, DKS.ind a b (u k) ^ 2 = DKS.ind a b (u k) := fun k => by
    unfold DKS.ind; by_cases h : u k ∈ Ioc a b <;> simp [h]
  have h2 : ∀ j, ∫ I, Z j I ^ 2 ∂bootPi n ≤ p := fun j => by
    simp only [hZ, bootPi]
    rw [integral_comp_eval (μ := fun _ => unifFin n) (i := j)
      (f := fun k => (DKS.ind a b (u k) - p) ^ 2) (measurable_of_countable _).aestronglyMeasurable,
      integral_unifFin]
    have e : ∑ k, (DKS.ind a b (u k) - p) ^ 2 = n * p - n * p ^ 2 := by
      have : ∀ k, (DKS.ind a b (u k) - p) ^ 2 = DKS.ind a b (u k) - 2 * p * DKS.ind a b (u k) +
          p ^ 2 := fun k => by rw [sub_sq, hind2]; ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [e]
    have : (n : ℝ)⁻¹ * (n * p - n * p ^ 2) = p - p ^ 2 := by field_simp
    rw [this]; nlinarith [hpI.1]
  have key := (DKS.fourth_moment_le hind hm hbd h0 h2 Finset.univ).2
  simp only [Finset.card_univ, Fintype.card_fin] at key
  have hint : Integrable (fun I => ((√(n : ℝ))⁻¹ * ∑ j, Z j I) ^ 4) (bootPi n) :=
    DKS.integrable_of_bdd (measurable_of_countable _) (((√(n : ℝ))⁻¹ * n) ^ 4) fun I => by
      rw [abs_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 4
      rw [abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
      calc ∑ j, |Z j I| ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ => hbd j I
        _ = n := by simp
  calc ∫ I, DKS.incr n a b (u ∘ I) ^ 4 ∂bootPi n
      ≤ ∫ I, (8 * ((√(n : ℝ))⁻¹ * ∑ j, Z j I) ^ 4 + 8 * DKS.incr n a b u ^ 4) ∂bootPi n := by
        refine integral_mono (DKS.integrable_of_bdd (measurable_of_countable _) (√(n : ℝ) ^ 4)
          fun I => by
            rw [abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (DKS.abs_incr_le_sqrt hab hb1 _) 4)
          ((hint.const_mul 8).add (integrable_const _)) fun I => ?_
        rw [DKS.incr_comp_eq hn a b u I]
        exact pow_four_add_le _ _
    _ = 8 * ((n : ℝ) ^ 2)⁻¹ * ∫ I, (∑ j, Z j I) ^ 4 ∂bootPi n + 8 * DKS.incr n a b u ^ 4 := by
        rw [integral_add (hint.const_mul 8) (integrable_const _), integral_const, integral_const_mul,
          probReal_univ, one_smul]
        congr 1
        rw [← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun I => ?_)
        simp only
        rw [mul_pow, inv_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hnR.le]
        ring
    _ ≤ 8 * ((n : ℝ) ^ 2)⁻¹ * (n * p + 3 * (n : ℝ) ^ 2 * p ^ 2) + 8 * DKS.incr n a b u ^ 4 := by
        gcongr
    _ = 8 * (p / n + 3 * p ^ 2) + 8 * DKS.incr n a b u ^ 4 := by
        field_simp

/-! ### Integrating over the sample -/

theorem DKS.integral_incr_sq_le {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) :
    ∫ u, DKS.incr n a b u ^ 2 ∂(Measure.pi fun _ : Fin n => unifP) ≤ b - a := by
  set μ := Measure.pi fun _ : Fin n => unifP
  have hind : iIndepFun (fun (i : Fin n) (u : Fin n → ℝ) => DKS.xi a b (u i)) μ :=
    iIndepFun_pi (X := fun _ => DKS.xi a b) fun _ => (DKS.measurable_xi a b).aemeasurable
  have hm : ∀ i : Fin n, Measurable fun u : Fin n → ℝ => DKS.xi a b (u i) :=
    fun i => (DKS.measurable_xi a b).comp (measurable_pi_apply i)
  have h0 : ∀ i : Fin n, ∫ u, DKS.xi a b (u i) ∂μ = 0 := fun i => by
    rw [integral_comp_eval (DKS.measurable_xi a b).aestronglyMeasurable]
    exact DKS.integral_xi ha hab hb
  have h2 : ∀ i : Fin n, ∫ u, DKS.xi a b (u i) ^ 2 ∂μ ≤ b - a := fun i => by
    have := integral_comp_eval (μ := fun _ : Fin n => unifP) (i := i)
      ((DKS.measurable_xi a b).pow_const 2).aestronglyMeasurable
    calc _ = ∫ v, DKS.xi a b v ^ 2 ∂unifP := this
      _ ≤ b - a := DKS.integral_xi_sq ha hab hb
  have hbd : ∀ (i : Fin n) (u : Fin n → ℝ), |DKS.xi a b (u i)| ≤ 1 :=
    fun i u => DKS.abs_xi_le hab (by linarith) _
  have key := (DKS.fourth_moment_le hind hm hbd h0 h2 Finset.univ).1
  simp only [Finset.card_univ, Fintype.card_fin] at key
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have e : ∀ u, DKS.incr n a b u ^ 2 = (n : ℝ)⁻¹ * (∑ i, DKS.xi a b (u i)) ^ 2 := fun u => by
    unfold DKS.incr DKS.xi
    rw [mul_pow, inv_pow, Real.sq_sqrt hnR.le]
  simp_rw [e]
  rw [integral_const_mul]
  calc (n : ℝ)⁻¹ * ∫ u, (∑ i, DKS.xi a b (u i)) ^ 2 ∂μ ≤ (n : ℝ)⁻¹ * (n * (b - a)) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = b - a := by field_simp

theorem DKS.integral_mass {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) :
    ∫ u, DKS.mass n a b u ∂(Measure.pi fun _ : Fin n => unifP) = b - a := by
  have hi : ∀ i : Fin n, ∫ u, DKS.ind a b (u i) ∂(Measure.pi fun _ : Fin n => unifP) = b - a :=
    fun i => by
      rw [integral_comp_eval (DKS.measurable_ind a b).aestronglyMeasurable]
      have := DKS.integral_xi ha hab hb
      unfold DKS.xi at this
      have hI : Integrable (DKS.ind a b) unifP := DKS.integrable_of_bdd (DKS.measurable_ind a b) 1
        fun v => by rw [abs_of_nonneg (DKS.ind_nonneg _ _ _)]; exact DKS.ind_le_one _ _ _
      rw [integral_sub hI (integrable_const _), integral_const, probReal_univ, one_smul] at this
      linarith
  unfold DKS.mass
  rw [integral_const_mul, integral_finsetSum _ fun i _ =>
    (DKS.integrable_of_bdd ((DKS.measurable_ind a b).comp (measurable_pi_apply i)) 1
      fun u => by rw [abs_of_nonneg (DKS.ind_nonneg _ _ _)]; exact DKS.ind_le_one _ _ _ :
      Integrable (fun u : Fin n → ℝ => DKS.ind a b (u i)) (Measure.pi fun _ : Fin n => unifP))]
  simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

/-- The law of the resampled uniform vector `U ∘ I`. -/
noncomputable def ρBoot (n : ℕ) : Measure (Fin n → ℝ) :=
  ((Measure.pi fun _ : Fin n => unifP).prod (bootPi n)).map fun p => p.1 ∘ p.2

theorem measurable_comp_resample (n : ℕ) :
    Measurable fun p : (Fin n → ℝ) × (Fin n → Fin n) => p.1 ∘ p.2 :=
  measurable_pi_iff.mpr fun j =>
    measurable_from_prod_countable_left fun I => measurable_pi_apply (I j)

theorem isProbabilityMeasure_ρBoot {n : ℕ} (hn : 0 < n) : IsProbabilityMeasure (ρBoot n) := by
  have := isProbabilityMeasure_unifFin hn
  have : IsProbabilityMeasure (bootPi n) := by unfold bootPi; infer_instance
  unfold ρBoot; infer_instance

/-- **Fourth moments under the bootstrap law**:
`E (𝔾_n(U ∘ I)(a, b])⁴ ≤ 64 ((b - a)/n + 3 (b - a)²)`. -/
theorem DKS.integral_incr_pow_four_le_boot {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ v, DKS.incr n a b v ^ 4 ∂ρBoot n ≤ 64 * ((b - a) / n + 3 * (b - a) ^ 2) := by
  have := isProbabilityMeasure_unifFin hn
  have : IsProbabilityMeasure (bootPi n) := by unfold bootPi; infer_instance
  set μ := Measure.pi fun _ : Fin n => unifP
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hb1 : b - a ≤ 1 := by linarith
  have hf : Measurable fun v : Fin n → ℝ => DKS.incr n a b v ^ 4 :=
    (DKS.measurable_incr n a b).pow_const 4
  have hbd4 : ∀ v, |DKS.incr n a b v ^ 4| ≤ √(n : ℝ) ^ 4 := fun v => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (DKS.abs_incr_le_sqrt hab hb1 v) 4
  have hprod : Integrable (fun p : (Fin n → ℝ) × (Fin n → Fin n) =>
      DKS.incr n a b (p.1 ∘ p.2) ^ 4) (μ.prod (bootPi n)) :=
    DKS.integrable_of_bdd (hf.comp (measurable_comp_resample n)) _ fun p => hbd4 _
  have hmass : Measurable (DKS.mass n a b) :=
    (Finset.measurable_sum _ fun i _ => (DKS.measurable_ind a b).comp
      (measurable_pi_apply i)).const_mul _
  have hM : Integrable (DKS.mass n a b) μ :=
    DKS.integrable_of_bdd hmass 1 fun u => by
      rw [abs_of_nonneg (DKS.mass_mem_Icc n a b u).1]; exact (DKS.mass_mem_Icc n a b u).2
  have hM2 : Integrable (fun u => DKS.mass n a b u ^ 2) μ :=
    DKS.integrable_of_bdd (hmass.pow_const 2) 1 fun u => by
      have hp := DKS.mass_mem_Icc n a b u
      rw [abs_of_nonneg (by positivity)]; nlinarith [hp.1, hp.2]
  have hI4 : Integrable (fun u => DKS.incr n a b u ^ 4) μ :=
    DKS.integrable_of_bdd hf _ hbd4
  have hI2 : Integrable (fun u => DKS.incr n a b u ^ 2) μ :=
    DKS.integrable_of_bdd ((DKS.measurable_incr n a b).pow_const 2) (√(n : ℝ) ^ 2) fun v => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (DKS.abs_incr_le_sqrt hab hb1 v) 2
  have hR : Integrable (fun u => 8 * (DKS.mass n a b u / n + 3 * DKS.mass n a b u ^ 2) +
      8 * DKS.incr n a b u ^ 4) μ :=
    (((hM.div_const _).add (hM2.const_mul 3)).const_mul 8).add (hI4.const_mul 8)
  have hsq := DKS.integral_incr_sq_le hn ha hab hb
  have hm := DKS.integral_mass hn ha hab hb
  -- `mass = (b - a) + incr / √n`, so `mass² ≤ 2 (b - a)² + 2 incr² / n`
  have hmass2 : ∀ u, DKS.mass n a b u ^ 2 ≤ 2 * (b - a) ^ 2 + 2 * DKS.incr n a b u ^ 2 / n := by
    intro u
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnR
    have e : DKS.mass n a b u = (b - a) + (√(n : ℝ))⁻¹ * DKS.incr n a b u := by
      have hsum : ∑ i, DKS.ind a b (u i) = n * DKS.mass n a b u := by
        unfold DKS.mass; field_simp
      have hincr : DKS.incr n a b u = (√(n : ℝ))⁻¹ * (n * DKS.mass n a b u - n * (b - a)) := by
        unfold DKS.incr
        rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      rw [hincr, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hnR.le]
      field_simp
      ring
    rw [e]
    have hx : ((√(n : ℝ))⁻¹ * DKS.incr n a b u) ^ 2 = DKS.incr n a b u ^ 2 / n := by
      rw [mul_pow, inv_pow, Real.sq_sqrt hnR.le]; ring
    calc ((b - a) + (√(n : ℝ))⁻¹ * DKS.incr n a b u) ^ 2
        ≤ 2 * (b - a) ^ 2 + 2 * ((√(n : ℝ))⁻¹ * DKS.incr n a b u) ^ 2 := by
          nlinarith [sq_nonneg ((b - a) - (√(n : ℝ))⁻¹ * DKS.incr n a b u)]
      _ = 2 * (b - a) ^ 2 + 2 * DKS.incr n a b u ^ 2 / n := by rw [hx]; ring
  have h4 := DKS.integral_incr_pow_four_le hn ha hab hb
  have hM2le : ∫ u, DKS.mass n a b u ^ 2 ∂μ ≤ 2 * (b - a) ^ 2 + 2 * (b - a) / n := by
    calc ∫ u, DKS.mass n a b u ^ 2 ∂μ
        ≤ ∫ u, (2 * (b - a) ^ 2 + 2 * DKS.incr n a b u ^ 2 / n) ∂μ :=
          integral_mono hM2 ((integrable_const _).add ((hI2.const_mul 2).div_const _)) hmass2
      _ = 2 * (b - a) ^ 2 + 2 * (∫ u, DKS.incr n a b u ^ 2 ∂μ) / n := by
          rw [integral_add (integrable_const _) ((hI2.const_mul 2).div_const _),
            integral_const, probReal_univ, one_smul, integral_div, integral_const_mul]
      _ ≤ 2 * (b - a) ^ 2 + 2 * (b - a) / n := by
          gcongr
  calc ∫ v, DKS.incr n a b v ^ 4 ∂ρBoot n
      = ∫ u, ∫ I, DKS.incr n a b (u ∘ I) ^ 4 ∂bootPi n ∂μ := by
        rw [ρBoot, integral_map (measurable_comp_resample n).aemeasurable hf.aestronglyMeasurable,
          integral_prod _ hprod]
    _ ≤ ∫ u, (8 * (DKS.mass n a b u / n + 3 * DKS.mass n a b u ^ 2) +
          8 * DKS.incr n a b u ^ 4) ∂μ :=
        integral_mono hprod.integral_prod_left hR fun u =>
          DKS.integral_incr_comp_pow_four_le hn hab hb1 u
    _ = 8 * ((∫ u, DKS.mass n a b u ∂μ) / n + 3 * ∫ u, DKS.mass n a b u ^ 2 ∂μ) +
          8 * ∫ u, DKS.incr n a b u ^ 4 ∂μ := by
        have hA : Integrable (fun u => 8 * (DKS.mass n a b u / n + 3 * DKS.mass n a b u ^ 2)) μ :=
          ((hM.div_const _).add (hM2.const_mul 3)).const_mul 8
        have hB : Integrable (fun u => 8 * DKS.incr n a b u ^ 4) μ := hI4.const_mul 8
        have hA' : Integrable (fun u => DKS.mass n a b u / n) μ := hM.div_const _
        have hB' : Integrable (fun u => 3 * DKS.mass n a b u ^ 2) μ := hM2.const_mul 3
        rw [integral_add hA hB, integral_const_mul, integral_const_mul, integral_add hA' hB',
          integral_div, integral_const_mul]
    _ ≤ 8 * ((b - a) / n + 3 * (2 * (b - a) ^ 2 + 2 * (b - a) / n)) +
          8 * ((b - a) / n + 3 * (b - a) ^ 2) := by
        rw [hm]
        gcongr
    _ ≤ 64 * ((b - a) / n + 3 * (b - a) ^ 2) := by
        have : 0 ≤ (b - a) / n := div_nonneg (by linarith) hnR.le
        have e : 2 * (b - a) / n = 2 * ((b - a) / n) := by ring
        rw [e]
        nlinarith [sq_nonneg (b - a)]

/-- **The chaining event fails rarely under the bootstrap law**: `ρBoot n (¬ Good) ≤ 1408/c⁴`. -/
theorem DKS.bootBad_le {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) :
    ρBoot n {u | ¬ DKS.Good n c (DKS.level n) u} ≤ ENNReal.ofReal (1408 / c ^ 4) := by
  have := isProbabilityMeasure_ρBoot hn
  have h := DKS.bad_le_of (ρBoot n) hn (κ := 64) (by norm_num)
    (fun a b ha hab hb => DKS.integral_incr_pow_four_le_boot hn ha hab hb) hc
  rwa [show (22 : ℝ) * 64 = 1408 by norm_num] at h

/-! ### Transfer to i.i.d. samples from an arbitrary law -/

section Transfer

variable (R : Measure ℝ) [IsProbabilityMeasure R] {n : ℕ}

/-- Points where the quantile transform `quantileMk` agrees with the quantile function. -/
def DKS.gdSet (F : ℝ → ℝ) : Set ℝ := {v | v ∈ Ioo 0 1 ∧ quantileMk F v = quantileFn F v}

theorem DKS.measurableSet_gdSet {F : ℝ → ℝ} (hF : IsCDF F) : MeasurableSet (DKS.gdSet F) :=
  measurableSet_Ioo.inter (measurableSet_eq_fun (measurable_quantileMk F) hF.measurable_quantileFn)

theorem DKS.ae_gdSet {F : ℝ → ℝ} (hF : IsCDF F) : ∀ᵐ v ∂unifP, v ∈ DKS.gdSet F :=
  (ae_restrict_mem measurableSet_Ioo).and (hF.quantileFn_ae_eq_quantileMk.mono fun _v hv => hv.symm)

theorem DKS.sqrt_n_le_inv {n : ℕ} (hn : 0 < n) : √(n : ℝ) / 2 ^ DKS.level n ≤ 1 / √(n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnR
  have h1 : (n : ℝ) < 2 ^ DKS.level n := by exact_mod_cast DKS.lt_two_pow_level n
  rw [div_le_div_iff₀ (by positivity) hs]
  nlinarith [Real.mul_self_sqrt hnR.le]

/-- On the chaining event, the transformed sample is not in the modulus bad set. -/
theorem DKS.notMem_modBad_of_good (hn : 0 < n) {c : ℝ} (hc : 0 ≤ c) {m : ℕ}
    (hm : m ≤ DKS.level n) {u : Fin n → ℝ} (hGu : ∀ i, u i ∈ DKS.gdSet (cdf R))
    (hg : DKS.Good n c (DKS.level n) u) :
    (fun i => quantileMk (cdf R) (u i)) ∉
      DKS.modBad (cdf R) n (1 / 2 ^ m) (25 * c * (9 / 10) ^ m + 2 / √(n : ℝ)) := by
  intro hmem
  have hF : IsCDF (cdf R) := isCDF_cdf R
  obtain ⟨q, hmem⟩ := mem_iUnion.mp hmem
  obtain ⟨r, hqr, hlt⟩ := mem_iUnion.mp hmem
  have hq := DKS.sqrt_mul_empCdf_sub hF hn hGu q
  have hr := DKS.sqrt_mul_empCdf_sub hF hn hGu r
  have hdiff : √(n : ℝ) * |(empCdf (finSeq fun i => quantileMk (cdf R) (u i)) n r - cdf R r) -
      (empCdf (finSeq fun i => quantileMk (cdf R) (u i)) n q - cdf R q)| =
      |DKS.incr n 0 (cdf R r) u - DKS.incr n 0 (cdf R q) u| := by
    rw [← hq, ← hr, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [hdiff] at hlt
  have hFq := DKS.cdf_mem R q
  have hFr := DKS.cdf_mem R r
  have hK : 2 * (√(n : ℝ) / 2 ^ DKS.level n) ≤ 2 / √(n : ℝ) := by
    have := DKS.sqrt_n_le_inv hn
    rw [show 2 / √(n : ℝ) = 2 * (1 / √(n : ℝ)) by ring]; linarith
  rcases le_total (cdf R q) (cdf R r) with hle | hle
  · rw [DKS.incr_add hFq.1 hle u, add_sub_cancel_left] at hlt
    have hd : cdf R r - cdf R q ≤ 1 / 2 ^ m := by
      have := abs_sub_comm (cdf R q) (cdf R r) ▸ hqr; rw [abs_lt] at this; linarith
    have hb := DKS.abs_incr_le_modulus hc hm hg hFq.1 hle hFr.2 hd
    linarith
  · rw [DKS.incr_add hFr.1 hle u, sub_add_cancel_left, abs_neg] at hlt
    have hd : cdf R q - cdf R r ≤ 1 / 2 ^ m := by rw [abs_lt] at hqr; linarith
    have hb := DKS.abs_incr_le_modulus hc hm hg hFr.1 hle hFq.2 hd
    linarith

/-- The Kolmogorov–Smirnov bad set over rational arguments. -/
def DKS.ksBad (F : ℝ → ℝ) (n : ℕ) (M : ℝ) : Set (Fin n → ℝ) :=
  ⋃ q : ℚ, {x | M < √(n : ℝ) * |empCdf (finSeq x) n q - F q|}

theorem DKS.measurableSet_ksBad (F : ℝ → ℝ) (n : ℕ) (M : ℝ) : MeasurableSet (DKS.ksBad F n M) :=
  MeasurableSet.iUnion fun q => measurableSet_lt measurable_const
    ((continuous_abs.measurable.comp ((DKS.measurable_empCdf n q).sub_const _)).const_mul _)

theorem DKS.notMem_ksBad_of_good (hn : 0 < n) {c : ℝ} (hc : 0 ≤ c) {u : Fin n → ℝ}
    (hGu : ∀ i, u i ∈ DKS.gdSet (cdf R)) (hg : DKS.Good n c (DKS.level n) u) :
    (fun i => quantileMk (cdf R) (u i)) ∉ DKS.ksBad (cdf R) n (10 * c + 1) := by
  intro hmem
  obtain ⟨q, hq0⟩ := mem_iUnion.mp hmem
  have hq : 10 * c + 1 < √(n : ℝ) *
      |empCdf (finSeq fun i => quantileMk (cdf R) (u i)) n q - cdf R q| := hq0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnR
  rw [← abs_of_pos hs, ← abs_mul, DKS.sqrt_mul_empCdf_sub (isCDF_cdf R) hn hGu] at hq
  have hb := DKS.abs_incr_le hc hg (DKS.cdf_mem R q).1 (DKS.cdf_mem R q).2
  have hK : √(n : ℝ) / 2 ^ DKS.level n ≤ 1 := (DKS.sqrt_n_le_inv hn).trans (by
    rw [div_le_one hs]; exact Real.one_le_sqrt.mpr (by exact_mod_cast hn))
  linarith

theorem DKS.ρBoot_not_gd (hn : 0 < n) {S : Set ℝ} (hS : MeasurableSet S)
    (h : ∀ᵐ v ∂unifP, v ∈ S) : ρBoot n {v | ¬ ∀ i, v i ∈ S} = 0 := by
  have := isProbabilityMeasure_unifFin hn
  have : IsProbabilityMeasure (bootPi n) := by unfold bootPi; infer_instance
  have hmS : MeasurableSet {v : Fin n → ℝ | ¬ ∀ i, v i ∈ S} := by
    have e : {v : Fin n → ℝ | ¬ ∀ i, v i ∈ S} = (⋂ i, (fun v : Fin n → ℝ => v i) ⁻¹' S)ᶜ := by
      ext v; simp
    rw [e]
    exact (MeasurableSet.iInter fun i => measurable_pi_apply i hS).compl
  have hnull : (Measure.pi fun _ : Fin n => unifP) {u | ¬ ∀ i, u i ∈ S} = 0 := by
    rw [← ae_iff]
    exact ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval _ i).ae h
  rw [ρBoot, Measure.map_apply (measurable_comp_resample n) hmS]
  refine measure_mono_null (t := {u : Fin n → ℝ | ¬ ∀ i, u i ∈ S} ×ˢ univ) ?_ ?_
  · rintro ⟨u, I⟩ hp
    simp only [mem_preimage, mem_ofPred_eq, Function.comp_apply, not_forall] at hp
    obtain ⟨j, hj⟩ := hp
    exact ⟨fun h' => hj (h' (I j)), mem_univ _⟩
  · rw [Measure.prod_prod, hnull, zero_mul]

/-- The joint law of the data and the resample index, pulled back to uniforms. -/
theorem DKS.iid_resample_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : IIDSample R P X) (hn : 0 < n)
    {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) :
    (P.prod (bootPi n)) {p | (fun j => X (p.2 j) p.1) ∈ S} =
      ρBoot n ((fun u i => quantileMk (cdf R) (u i)) ⁻¹' S) := by
  have := isProbabilityMeasure_unifFin hn
  have : IsProbabilityMeasure (bootPi n) := by unfold bootPi; infer_instance
  set F : ℝ → ℝ := ⇑(cdf R)
  set Φ : Ω → Fin n → ℝ := fun ω i => X i ω
  have hΦ : Measurable Φ := measurable_pi_iff.mpr fun i => hX.measurable i
  set g : (Fin n → ℝ) → (Fin n → ℝ) := fun u i => quantileMk F (u i)
  have hg : Measurable g := measurable_pi_iff.mpr fun i => (measurable_quantileMk F).comp
    (measurable_pi_apply i)
  have hmap : unifP.map (quantileMk F) = R := map_quantileMk_cdf R
  have : SigmaFinite (unifP.map (quantileMk F)) := by rw [hmap]; infer_instance
  have hlaw : P.map Φ = (Measure.pi fun _ : Fin n => unifP).map g := by
    rw [hX.map_fin n]
    unfold sampleLaw
    rw [Measure.pi_map_pi (fun _ => (measurable_quantileMk F).aemeasurable), hmap]
  set T : Set ((Fin n → ℝ) × (Fin n → Fin n)) := {q | q.1 ∘ q.2 ∈ S}
  have hT : MeasurableSet T := measurable_comp_resample n hS
  have hgT : MeasurableSet (Prod.map g id ⁻¹' T) := (hg.prodMap measurable_id) hT
  calc (P.prod (bootPi n)) {p | (fun j => X (p.2 j) p.1) ∈ S}
      = (P.prod (bootPi n)) (Prod.map Φ id ⁻¹' T) := rfl
    _ = ((P.map Φ).prod ((bootPi n).map id)) T := by
        rw [Measure.map_prod_map _ _ hΦ measurable_id, Measure.map_apply (hΦ.prodMap measurable_id) hT]
    _ = (((Measure.pi fun _ : Fin n => unifP).map g).prod ((bootPi n).map id)) T := by rw [hlaw]
    _ = ((Measure.pi fun _ : Fin n => unifP).prod (bootPi n)) (Prod.map g id ⁻¹' T) := by
        rw [Measure.map_prod_map _ _ hg measurable_id, Measure.map_apply (hg.prodMap measurable_id) hT]
    _ = ρBoot n (g ⁻¹' S) := by
        rw [ρBoot, Measure.map_apply (measurable_comp_resample n) (hg hS)]
        rfl

/-- **Bootstrap modulus in the `F` scale**: under the joint law of an i.i.d. sample from `R` and
an independent uniform index map `I`, the resampled data are in the modulus bad set with
probability at most `1408/c⁴`. -/
theorem DKS.iid_boot_modBad_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : IIDSample R P X) (hn : 0 < n) {c : ℝ}
    (hc : 0 < c) {m : ℕ} (hm : m ≤ DKS.level n) :
    (P.prod (bootPi n)) {p | (fun j => X (p.2 j) p.1) ∈
      DKS.modBad (cdf R) n (1 / 2 ^ m) (25 * c * (9 / 10) ^ m + 2 / √(n : ℝ))} ≤
      ENNReal.ofReal (1408 / c ^ 4) := by
  rw [DKS.iid_resample_eq R hX hn (DKS.measurableSet_modBad _ _ _ _)]
  have hF := isCDF_cdf R
  refine (measure_mono (t := {v | ¬ ∀ i, v i ∈ DKS.gdSet (cdf R)} ∪
    {v | ¬ DKS.Good n c (DKS.level n) v}) ?_).trans ((measure_union_le _ _).trans ?_)
  · intro v hv
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hcon
    exact DKS.notMem_modBad_of_good R hn hc.le hm hcon.1 hcon.2 hv
  · rw [DKS.ρBoot_not_gd hn (DKS.measurableSet_gdSet hF) (DKS.ae_gdSet hF), zero_add]
    exact DKS.bootBad_le hn hc

/-- **Bootstrap Kolmogorov–Smirnov bound**: under the joint law of the data and `I`,
`√n ‖F_n^* - F‖_∞ > 10 c + 1` (over rationals) with probability at most `1408/c⁴`. -/
theorem DKS.iid_boot_ksBad_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : IIDSample R P X) (hn : 0 < n) {c : ℝ}
    (hc : 0 < c) :
    (P.prod (bootPi n)) {p | (fun j => X (p.2 j) p.1) ∈ DKS.ksBad (cdf R) n (10 * c + 1)} ≤
      ENNReal.ofReal (1408 / c ^ 4) := by
  rw [DKS.iid_resample_eq R hX hn (DKS.measurableSet_ksBad _ _ _)]
  have hF := isCDF_cdf R
  refine (measure_mono (t := {v | ¬ ∀ i, v i ∈ DKS.gdSet (cdf R)} ∪
    {v | ¬ DKS.Good n c (DKS.level n) v}) ?_).trans ((measure_union_le _ _).trans ?_)
  · intro v hv
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hcon
    exact DKS.notMem_ksBad_of_good R hn hc.le hcon.1 hcon.2 hv
  · rw [DKS.ρBoot_not_gd hn (DKS.measurableSet_gdSet hF) (DKS.ae_gdSet hF), zero_add]
    exact DKS.bootBad_le hn hc

end Transfer

end QuantileProcess.Core
