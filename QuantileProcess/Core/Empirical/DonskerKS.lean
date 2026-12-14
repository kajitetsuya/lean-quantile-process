/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.Core.Cdf.Law
import QuantileProcess.Core.Empirical.Cdf
import QuantileProcess.Core.Empirical.Sample
import Mathlib.Probability.Independence.Integration
import Mathlib.Algebra.Order.Field.GeomSum


/-!
# `√n ‖F_n - F‖_∞` is bounded in probability

A proof of `DonskerKS`.

* `DKS.fourth_moment_le`: for independent `X_i` with `|X_i| ≤ 1`, `E X_i = 0` and
  `E X_i² ≤ h`, `E (∑_{i ∈ s} X_i)⁴ ≤ |s| h + 3 |s|² h²`.
* `DKS.incr n a b u = n^{-1/2} ∑_i (1{a < u_i ≤ b} - (b - a))`, the increment of the uniform
  empirical process over `(a, b]`; under Lebesgue measure on `(0, 1)`,
  `E (DKS.incr n a b)⁴ ≤ (b - a) / n + 3 (b - a)²` (`DKS.integral_incr_pow_four_le`).
* Dyadic chaining (`DKS.chain`, `DKS.abs_incr_le`): if every dyadic increment of level `j ≤ K`
  is at most `c (9/10)^j`, then `sup_{s ∈ [0,1]} |DKS.incr n 0 s| ≤ 10 c + √n 2^{-K}`.
* The quantile transform: `Rⁿ` is the image of `unifPⁿ` under `u ↦ Q ∘ u`, and on `(0, 1)`,
  `Q(u) ≤ t ↔ u ≤ F(t)`, so `√n (F_n(t) - F(t)) = DKS.incr n 0 (F t)`.
* `sampleLaw_sqrt_sup_gt_le`: the tail bound `P(√n ‖F_n - F‖_∞ > 10 c + 1) ≤ 22 / c⁴` for
  `c ≥ 1`, uniformly in `n` (outer measure).
* `donskerKS : DonskerKS` (finite samples under `μ^⊗n`) and `donskerKS_iid` (an i.i.d.
  sequence `X` with `IIDSample μ P X`).
-/


namespace QuantileProcess.Core

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- **`√n ‖F_n - F‖_∞` is bounded in probability**: van der Vaart (1998), Thm 19.3 (p. 266;
Donsker's theorem in `D[-∞, ∞]` for an arbitrary cdf), with the continuous mapping theorem for the
supremum norm and the tightness of a convergent sequence of laws, for all large `n`; for the
finitely many other `n`, `√n ‖F_n - F‖_∞ ≤ √n`. Stated for samples of size `n` with law `μ^⊗n`.

Proved below as `donskerKS`; it is not a hypothesis of any theorem. -/
def DonskerKS : Prop :=
  ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (ε : ℝ), 0 < ε → ∃ M : ℝ, ∀ n,
    sampleLaw μ n {x | M < √(n : ℝ) * ⨆ t, |empCdf (finSeq x) n t - cdf μ t|} ≤
      ENNReal.ofReal ε

/-! ### Fourth moments of sums of independent bounded centered variables -/

section Moments

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ι → Ω → ℝ} {h : ℝ}

theorem DKS.integrable_of_bdd {f : Ω → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ ω, |f ω| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun ω => by
    simpa [Real.norm_eq_abs] using hC ω)

omit [MeasurableSpace Ω] in
theorem DKS.abs_sum_le (hb : ∀ i ω, |X i ω| ≤ 1) (s : Finset ι) (ω : Ω) :
    |∑ i ∈ s, X i ω| ≤ s.card := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ s, |X i ω| ≤ ∑ _i ∈ s, (1 : ℝ) := Finset.sum_le_sum fun i _ => hb i ω
    _ = s.card := by simp

theorem DKS.fourth_moment_le (hind : iIndepFun X μ) (hm : ∀ i, Measurable (X i))
    (hb : ∀ i ω, |X i ω| ≤ 1) (h0 : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (h2 : ∀ i, ∫ ω, X i ω ^ 2 ∂μ ≤ h) (s : Finset ι) :
    ∫ ω, (∑ i ∈ s, X i ω) ^ 2 ∂μ ≤ s.card * h ∧
      ∫ ω, (∑ i ∈ s, X i ω) ^ 4 ∂μ ≤ s.card * h + 3 * (s.card : ℝ) ^ 2 * h ^ 2 := by
  classical
  have h4 : ∀ i, ∫ ω, X i ω ^ 4 ∂μ ≤ h := fun i => by
    refine le_trans (integral_mono ?_ ?_ fun ω => ?_) (h2 i)
    · exact DKS.integrable_of_bdd ((hm i).pow_const 4) 1 fun ω => by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hb i ω)
    · exact DKS.integrable_of_bdd ((hm i).pow_const 2) 1 fun ω => by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hb i ω)
    · have h1 : X i ω ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hb i ω)
      have : X i ω ^ 4 = X i ω ^ 2 * X i ω ^ 2 := by ring
      rw [this]; exact mul_le_of_le_one_left (sq_nonneg _) h1
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    obtain ⟨A2, A4⟩ := ih
    have hh : 0 ≤ h := (integral_nonneg fun ω => sq_nonneg (X j ω)).trans (h2 j)
    set S : Ω → ℝ := fun ω => ∑ i ∈ s, X i ω with hSdef
    set Y : Ω → ℝ := X j
    have hSm : Measurable S := Finset.measurable_sum _ fun i _ => hm i
    have hSb : ∀ ω, |S ω| ≤ s.card := DKS.abs_sum_le hb s
    have hind' : IndepFun S Y μ := by
      have := hind.indepFun_finsetSum_of_notMem hm hj
      convert this using 1
      funext ω; simp [hSdef, Finset.sum_apply]
    have hI : ∀ a b : ℕ, Integrable (fun ω => S ω ^ a * Y ω ^ b) μ := fun a b =>
      DKS.integrable_of_bdd ((hSm.pow_const a).mul ((hm j).pow_const b)) ((s.card : ℝ) ^ a)
        fun ω => by
          rw [abs_mul, abs_pow, abs_pow]
          calc |S ω| ^ a * |Y ω| ^ b ≤ (s.card : ℝ) ^ a * 1 :=
                mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hSb ω) a)
                  (pow_le_one₀ (abs_nonneg _) (hb j ω)) (by positivity) (by positivity)
            _ = _ := mul_one _
    have hmul : ∀ a b : ℕ, ∫ ω, S ω ^ a * Y ω ^ b ∂μ = (∫ ω, S ω ^ a ∂μ) * ∫ ω, Y ω ^ b ∂μ :=
      fun a b => hind'.integral_comp_mul_comp (f := fun x => x ^ a) (g := fun x => x ^ b)
        hSm.aemeasurable (hm j).aemeasurable (by fun_prop) (by fun_prop)
    have hS0 : ∫ ω, S ω ∂μ = 0 := by
      rw [hSdef, integral_finsetSum _ fun i _ =>
        DKS.integrable_of_bdd (hm i) 1 (hb i)]
      simp [h0]
    have hY0 : ∫ ω, Y ω ∂μ = 0 := h0 j
    have hS2 : 0 ≤ ∫ ω, S ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
    have hY2 : 0 ≤ ∫ ω, Y ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
    have hsum : ∀ ω, ∑ i ∈ insert j s, X i ω = Y ω + S ω := fun ω => Finset.sum_insert hj
    simp_rw [hsum]
    rw [Finset.card_insert_of_notMem hj]
    push_cast
    have e2 : ∀ ω, (Y ω + S ω) ^ 2 =
        S ω ^ 2 * Y ω ^ 0 + 2 * (S ω ^ 1 * Y ω ^ 1) + S ω ^ 0 * Y ω ^ 2 := fun ω => by ring
    have e4 : ∀ ω, (Y ω + S ω) ^ 4 = S ω ^ 4 * Y ω ^ 0 + 4 * (S ω ^ 3 * Y ω ^ 1) +
        6 * (S ω ^ 2 * Y ω ^ 2) + 4 * (S ω ^ 1 * Y ω ^ 3) + S ω ^ 0 * Y ω ^ 4 :=
      fun ω => by ring
    simp_rw [e2, e4]
    have hint : ∀ {f : Ω → ℝ}, (∃ a b, f = fun ω => S ω ^ a * Y ω ^ b) → Integrable f μ := by
      rintro f ⟨a, b, rfl⟩; exact hI a b
    rw [integral_add, integral_add, integral_add, integral_add, integral_add, integral_add]
    all_goals try (repeat (first | exact hI _ _ | apply Integrable.add | apply Integrable.const_mul))
    simp only [integral_const_mul, hmul]
    simp only [pow_one, hS0, hY0, pow_zero, integral_const,
      probReal_univ, smul_eq_mul, one_mul, mul_one, mul_zero, zero_mul, add_zero]
    have hY2' : ∫ ω, Y ω ^ 2 ∂μ ≤ h := h2 j
    have A2' : ∫ ω, S ω ^ 2 ∂μ ≤ s.card * h := A2
    have A4' : ∫ ω, S ω ^ 4 ∂μ ≤ s.card * h + 3 * (s.card : ℝ) ^ 2 * h ^ 2 := A4
    have hY4' : ∫ ω, Y ω ^ 4 ∂μ ≤ h := h4 j
    have hk : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
    constructor
    · linarith
    · have : (∫ ω, S ω ^ 2 ∂μ) * ∫ ω, Y ω ^ 2 ∂μ ≤ (s.card * h) * h :=
        mul_le_mul A2' hY2' hY2 (by positivity)
      nlinarith

end Moments

/-! ### Increments of the uniform empirical process -/

/-- `1{a < v ≤ b}`. -/
noncomputable def DKS.ind (a b v : ℝ) : ℝ := (Ioc a b).indicator (fun _ => (1 : ℝ)) v

/-- `n^{-1/2} ∑_i (1{a < u_i ≤ b} - (b - a))`. -/
noncomputable def DKS.incr (n : ℕ) (a b : ℝ) (u : Fin n → ℝ) : ℝ :=
  (√(n : ℝ))⁻¹ * ∑ i, (DKS.ind a b (u i) - (b - a))

theorem DKS.measurable_ind (a b : ℝ) : Measurable (DKS.ind a b) :=
  measurable_const.indicator measurableSet_Ioc

theorem DKS.ind_nonneg (a b v : ℝ) : 0 ≤ DKS.ind a b v := by
  unfold DKS.ind; by_cases hv : v ∈ Ioc a b <;> simp [hv]

theorem DKS.ind_le_one (a b v : ℝ) : DKS.ind a b v ≤ 1 := by
  unfold DKS.ind; by_cases hv : v ∈ Ioc a b <;> simp [hv]

theorem DKS.ind_add {a t t' : ℝ} (h1 : a ≤ t) (h2 : t ≤ t') (v : ℝ) :
    DKS.ind a t' v = DKS.ind a t v + DKS.ind t t' v := by
  unfold DKS.ind
  by_cases ha : a < v <;> by_cases ht : v ≤ t <;> by_cases ht' : v ≤ t' <;>
    simp [Set.indicator_apply, mem_Ioc, ha, ht, ht'] <;> linarith

theorem DKS.incr_add {n : ℕ} {a t t' : ℝ} (h1 : a ≤ t) (h2 : t ≤ t') (u : Fin n → ℝ) :
    DKS.incr n a t' u = DKS.incr n a t u + DKS.incr n t t' u := by
  unfold DKS.incr
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [DKS.ind_add h1 h2]; ring

theorem DKS.incr_self (n : ℕ) (a : ℝ) (u : Fin n → ℝ) : DKS.incr n a a u = 0 := by
  simp [DKS.incr, DKS.ind]

theorem DKS.inv_sqrt_mul (n : ℕ) : (√(n : ℝ))⁻¹ * n = √(n : ℝ) := by
  rw [inv_mul_eq_div, Real.div_sqrt]

theorem DKS.incr_ge {n : ℕ} (a b : ℝ) (u : Fin n → ℝ) :
    -(√(n : ℝ) * (b - a)) ≤ DKS.incr n a b u := by
  unfold DKS.incr
  have h : ∑ _i : Fin n, (-(b - a)) ≤ ∑ i, (DKS.ind a b (u i) - (b - a)) :=
    Finset.sum_le_sum fun i _ => by linarith [DKS.ind_nonneg a b (u i)]
  have h' := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (Real.sqrt_nonneg (n : ℝ)))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h'
  calc -(√(n : ℝ) * (b - a)) = (√(n : ℝ))⁻¹ * (n * -(b - a)) := by
        rw [← mul_assoc, DKS.inv_sqrt_mul]; ring
    _ ≤ _ := h'

theorem DKS.unifP_Ioc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    unifP.real (Ioc a b) = b - a := by
  have h : unifP (Ioc a b) = ENNReal.ofReal (b - a) := by
    rw [Measure.restrict_apply measurableSet_Ioc]
    refine le_antisymm ?_ ?_
    · exact (measure_mono inter_subset_left).trans_eq Real.volume_Ioc
    · rw [← Real.volume_Ioo]
      refine measure_mono fun v hv => ⟨Ioo_subset_Ioc_self hv, ?_, ?_⟩
      · linarith [hv.1]
      · linarith [hv.2]
  rw [measureReal_def, h, ENNReal.toReal_ofReal (by linarith)]

/-- The centered indicator `1{a < v ≤ b} - (b - a)`. -/
noncomputable def DKS.xi (a b v : ℝ) : ℝ := DKS.ind a b v - (b - a)

theorem DKS.measurable_xi (a b : ℝ) : Measurable (DKS.xi a b) :=
  (DKS.measurable_ind a b).sub measurable_const

theorem DKS.abs_xi_le {a b : ℝ} (hab : a ≤ b) (hb : b - a ≤ 1) (v : ℝ) : |DKS.xi a b v| ≤ 1 := by
  unfold DKS.xi
  rw [abs_le]
  constructor <;> linarith [DKS.ind_nonneg a b v, DKS.ind_le_one a b v]

theorem DKS.integral_xi {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ v, DKS.xi a b v ∂unifP = 0 := by
  unfold DKS.xi DKS.ind
  rw [integral_sub ((integrable_const (1 : ℝ)).indicator measurableSet_Ioc) (integrable_const _),
    integral_indicator_const _ measurableSet_Ioc, DKS.unifP_Ioc ha hab hb]
  simp

theorem DKS.integral_xi_sq {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ v, DKS.xi a b v ^ 2 ∂unifP ≤ b - a := by
  have e : ∀ v, DKS.xi a b v ^ 2 = (1 - 2 * (b - a)) * DKS.ind a b v + (b - a) ^ 2 := fun v => by
    unfold DKS.xi DKS.ind; by_cases hv : v ∈ Ioc a b <;> simp [hv] <;> ring
  simp_rw [e]
  simp only [DKS.ind]
  rw [integral_add (((integrable_const (1 : ℝ)).indicator measurableSet_Ioc).const_mul _)
    (integrable_const _), integral_const_mul]
  rw [integral_indicator_const _ measurableSet_Ioc, DKS.unifP_Ioc ha hab hb]
  simp
  nlinarith

theorem DKS.integral_incr_pow_four_le {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) :
    ∫ u, DKS.incr n a b u ^ 4 ∂(Measure.pi fun _ : Fin n => unifP) ≤
      (b - a) / n + 3 * (b - a) ^ 2 := by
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
  have key := (DKS.fourth_moment_le hind hm hbd h0 h2 Finset.univ).2
  simp only [Finset.card_univ, Fintype.card_fin] at key
  have e : ∀ u, DKS.incr n a b u ^ 4 = (n ^ 2 : ℝ)⁻¹ * (∑ i, DKS.xi a b (u i)) ^ 4 := fun u => by
    unfold DKS.incr DKS.xi
    rw [mul_pow, inv_pow]
    congr 2
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp_rw [e]
  rw [integral_const_mul]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  calc (n ^ 2 : ℝ)⁻¹ * ∫ u, (∑ i, DKS.xi a b (u i)) ^ 4 ∂μ
      ≤ (n ^ 2 : ℝ)⁻¹ * (n * (b - a) + 3 * (n : ℝ) ^ 2 * (b - a) ^ 2) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = (b - a) / n + 3 * (b - a) ^ 2 := by field_simp

/-! ### Dyadic chaining -/

/-- Every dyadic increment of level `j ≤ K` is at most `c (9/10)^j`. -/
def DKS.Good (n : ℕ) (c : ℝ) (K : ℕ) (u : Fin n → ℝ) : Prop :=
  ∀ j ≤ K, ∀ m : ℕ, m < 2 ^ j →
    |DKS.incr n ((m : ℝ) / 2 ^ j) (((m : ℝ) + 1) / 2 ^ j) u| ≤ c * (9 / 10) ^ j

theorem DKS.chain {n : ℕ} {c : ℝ} (hc : 0 ≤ c) {u : Fin n → ℝ} :
    ∀ K, DKS.Good n c K u → ∀ k : ℕ, k ≤ 2 ^ K →
      |DKS.incr n 0 ((k : ℝ) / 2 ^ K) u| ≤ c * ∑ j ∈ Finset.range (K + 1), (9 / 10 : ℝ) ^ j := by
  intro K
  induction K with
  | zero =>
    intro hg k hk
    simp only [pow_zero] at hk
    interval_cases k
    · simp [DKS.incr_self]; positivity
    · have := hg 0 le_rfl 0 (by norm_num)
      simpa using this
  | succ K ih =>
    intro hg k hk
    have hg' : DKS.Good n c K u := fun j hj m hm => hg j (hj.trans (Nat.le_succ K)) m hm
    have hsum : ∑ j ∈ Finset.range (K + 1 + 1), (9 / 10 : ℝ) ^ j =
        ∑ j ∈ Finset.range (K + 1), (9 / 10 : ℝ) ^ j + (9 / 10) ^ (K + 1) :=
      Finset.sum_range_succ _ _
    have h2 : (0 : ℝ) < 2 ^ K := by positivity
    have hpow : (2 : ℕ) ^ (K + 1) = 2 * 2 ^ K := by rw [pow_succ]; ring
    have hpowR : (2 : ℝ) ^ (K + 1) = 2 * 2 ^ K := by rw [pow_succ]; ring
    have hterm : 0 ≤ c * (9 / 10 : ℝ) ^ (K + 1) := by positivity
    obtain ⟨p, rfl | rfl⟩ := Nat.even_or_odd' k
    · have hp : p ≤ 2 ^ K := by rw [hpow] at hk; omega
      have e : ((2 * p : ℕ) : ℝ) / 2 ^ (K + 1) = (p : ℝ) / 2 ^ K := by
        rw [hpowR]; push_cast; field_simp
      rw [e, hsum, mul_add]
      linarith [ih hg' p hp]
    · have hp : p < 2 ^ K := by rw [hpow] at hk; omega
      have e1 : 2 * (p : ℝ) / 2 ^ (K + 1) = (p : ℝ) / 2 ^ K := by
        rw [hpowR]; field_simp
      have e2 : (2 * (p : ℝ) + 1) / 2 ^ (K + 1) = ((2 * p + 1 : ℕ) : ℝ) / 2 ^ (K + 1) := by
        push_cast; ring
      have hb := hg (K + 1) le_rfl (2 * p) (by rw [hpow]; omega)
      push_cast at hb
      rw [e1, e2] at hb
      have h0 : (0 : ℝ) ≤ (p : ℝ) / 2 ^ K := by positivity
      have hle : (p : ℝ) / 2 ^ K ≤ ((2 * p + 1 : ℕ) : ℝ) / 2 ^ (K + 1) := by
        rw [hpowR, div_le_div_iff₀ h2 (by positivity)]; push_cast; nlinarith
      rw [DKS.incr_add h0 hle, hsum, mul_add]
      exact (abs_add_le _ _).trans (add_le_add (ih hg' p hp.le) hb)

theorem DKS.geom_le (N : ℕ) : ∑ j ∈ Finset.range N, (9 / 10 : ℝ) ^ j ≤ 10 := by
  rw [Finset.range_eq_Ico]
  refine (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans_eq ?_
  norm_num

/-- On the good event, `|DKS.incr n 0 s| ≤ 10 c + √n 2^{-K}` for every `s ∈ [0, 1]`. -/
theorem DKS.abs_incr_le {n : ℕ} {c : ℝ} (hc : 0 ≤ c) {K : ℕ} {u : Fin n → ℝ}
    (hg : DKS.Good n c K u) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |DKS.incr n 0 s u| ≤ 10 * c + √(n : ℝ) / 2 ^ K := by
  have h2 : (0 : ℝ) < 2 ^ K := by positivity
  set k := ⌊s * 2 ^ K⌋₊ with hk
  have hkle : k ≤ 2 ^ K := Nat.floor_le_of_le (by
    push_cast; nlinarith)
  set k' := min (k + 1) (2 ^ K) with hk'
  have hk'le : k' ≤ 2 ^ K := min_le_right _ _
  have hC : ∀ i : ℕ, i ≤ 2 ^ K → |DKS.incr n 0 ((i : ℝ) / 2 ^ K) u| ≤ 10 * c := fun i hi =>
    (DKS.chain hc K hg i hi).trans (by nlinarith [DKS.geom_le (K + 1)])
  set a := (k : ℝ) / 2 ^ K
  set b := (k' : ℝ) / 2 ^ K
  have ha0 : 0 ≤ a := by positivity
  have has : a ≤ s := by
    rw [div_le_iff₀ h2]; exact Nat.floor_le (by positivity)
  have hsb : s ≤ b := by
    rw [le_div_iff₀ h2]
    rcases le_total (k + 1) (2 ^ K) with h | h
    · rw [hk', min_eq_left h]; push_cast
      exact (Nat.lt_floor_add_one _).le
    · rw [hk', min_eq_right h]; push_cast; nlinarith
  have hba : b - a ≤ 1 / 2 ^ K := by
    have : (k' : ℝ) ≤ k + 1 := by exact_mod_cast min_le_left _ _
    rw [div_sub_div_same, div_le_div_iff_of_pos_right h2]; linarith
  have hsq : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
  have hδ : √(n : ℝ) * (b - a) ≤ √(n : ℝ) / 2 ^ K := by
    calc √(n : ℝ) * (b - a) ≤ √(n : ℝ) * (1 / 2 ^ K) := mul_le_mul_of_nonneg_left hba hsq
      _ = _ := by ring
  have hup := DKS.incr_ge (n := n) s b u
  have hlo := DKS.incr_ge (n := n) a s u
  have eb := DKS.incr_add (n := n) (le_trans ha0 has) hsb u
  have ea := DKS.incr_add (n := n) ha0 has u
  have hCa := abs_le.mp (hC k hkle)
  have hCb := abs_le.mp (hC k' hk'le)
  have h1 : √(n : ℝ) * (b - s) ≤ √(n : ℝ) * (b - a) := mul_le_mul_of_nonneg_left (by linarith) hsq
  have h1' : √(n : ℝ) * (s - a) ≤ √(n : ℝ) * (b - a) :=
    mul_le_mul_of_nonneg_left (by linarith) hsq
  rw [abs_le]
  constructor <;> linarith

/-! ### The probability of the bad event -/

theorem DKS.measurable_incr (n : ℕ) (a b : ℝ) : Measurable (DKS.incr n a b) := by
  unfold DKS.incr
  exact (Finset.measurable_sum _ fun i _ =>
    ((DKS.measurable_ind a b).comp (measurable_pi_apply i)).sub measurable_const).const_mul _

theorem DKS.abs_incr_le_sqrt {n : ℕ} {a b : ℝ} (hab : a ≤ b) (hb : b - a ≤ 1) (u : Fin n → ℝ) :
    |DKS.incr n a b u| ≤ √(n : ℝ) := by
  unfold DKS.incr
  have := DKS.abs_sum_le (X := fun (i : Fin n) (u : Fin n → ℝ) => DKS.xi a b (u i))
    (fun i u => DKS.abs_xi_le hab hb _) Finset.univ u
  simp only [DKS.xi, Finset.card_univ, Fintype.card_fin] at this
  rw [abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc _ ≤ (√(n : ℝ))⁻¹ * n := mul_le_mul_of_nonneg_left this (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = √(n : ℝ) := DKS.inv_sqrt_mul n

theorem DKS.markov {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    {l : ℝ} (hl : 0 < l) :
    (Measure.pi fun _ : Fin n => unifP) {u | l < |DKS.incr n a b u|} ≤
      ENNReal.ofReal (((b - a) / n + 3 * (b - a) ^ 2) / l ^ 4) := by
  set μ := Measure.pi fun _ : Fin n => unifP
  have hint : Integrable (fun u => DKS.incr n a b u ^ 4) μ :=
    DKS.integrable_of_bdd ((DKS.measurable_incr n a b).pow_const 4) (√(n : ℝ) ^ 4) fun u => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (DKS.abs_incr_le_sqrt hab (by linarith) u) 4
  have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun u => by positivity) hint (l ^ 4)
  have hsub : {u | l < |DKS.incr n a b u|} ⊆ {u | l ^ 4 ≤ DKS.incr n a b u ^ 4} := fun u hu => by
    have := pow_le_pow_left₀ hl.le (le_of_lt hu) 4
    simpa [Even.pow_abs (by decide : Even 4)] using this
  have hl4 : 0 < l ^ 4 := by positivity
  have hreal : μ.real {u | l < |DKS.incr n a b u|} ≤ ((b - a) / n + 3 * (b - a) ^ 2) / l ^ 4 := by
    rw [le_div_iff₀ hl4]
    calc μ.real {u | l < |DKS.incr n a b u|} * l ^ 4
        ≤ l ^ 4 * μ.real {u | l ^ 4 ≤ DKS.incr n a b u ^ 4} := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (measureReal_mono hsub) hl4.le
      _ ≤ _ := hmk.trans (DKS.integral_incr_pow_four_le hn ha hab hb)
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- The level used for sample size `n`. -/
def DKS.level (n : ℕ) : ℕ := Nat.log 2 n + 1

theorem DKS.lt_two_pow_level (n : ℕ) : n < 2 ^ DKS.level n :=
  Nat.lt_pow_succ_log_self (by norm_num) n

theorem DKS.two_pow_level_le {n : ℕ} (hn : 0 < n) : 2 ^ DKS.level n ≤ 2 * n := by
  unfold DKS.level
  rw [pow_succ, mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hn.ne')

theorem DKS.bad_le {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) :
    (Measure.pi fun _ : Fin n => unifP) {u | ¬ DKS.Good n c (DKS.level n) u} ≤
      ENNReal.ofReal (22 / c ^ 4) := by
  set μ := Measure.pi fun _ : Fin n => unifP
  set K := DKS.level n
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set y : ℕ → ℝ := fun j => 5 * ((2 : ℝ) ^ j)⁻¹ ^ 2 / (c * (9 / 10) ^ j) ^ 4 with hy
  have hsub : {u | ¬ DKS.Good n c K u} ⊆ ⋃ j ∈ Finset.range (K + 1), ⋃ m ∈ Finset.range (2 ^ j),
      {u | c * (9 / 10) ^ j < |DKS.incr n ((m : ℝ) / 2 ^ j) (((m : ℝ) + 1) / 2 ^ j) u|} := by
    intro u hu
    simp only [DKS.Good, not_forall, not_le, mem_ofPred_eq] at hu
    obtain ⟨j, hj, m, hm, h⟩ := hu
    simp only [mem_iUnion, Finset.mem_range, mem_ofPred_eq]
    exact ⟨j, by omega, m, hm, h⟩
  have hterm : ∀ j ∈ Finset.range (K + 1), ∀ m ∈ Finset.range (2 ^ j),
      μ {u | c * (9 / 10) ^ j < |DKS.incr n ((m : ℝ) / 2 ^ j) (((m : ℝ) + 1) / 2 ^ j) u|} ≤
        ENNReal.ofReal (y j) := by
    intro j hj m hm
    rw [Finset.mem_range] at hj hm
    have h2 : (0 : ℝ) < 2 ^ j := by positivity
    have hmR : (m : ℝ) + 1 ≤ 2 ^ j := by exact_mod_cast hm
    have hlen : ((m : ℝ) + 1) / 2 ^ j - (m : ℝ) / 2 ^ j = ((2 : ℝ) ^ j)⁻¹ := by
      field_simp; ring
    refine (DKS.markov hn (by positivity) (by gcongr; linarith)
      ((div_le_one h2).mpr hmR) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hlen, hy]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hjK : (2 : ℝ) ^ j ≤ 2 * n := by
      have : 2 ^ j ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this.trans (DKS.two_pow_level_le hn)
    have : ((2 : ℝ) ^ j)⁻¹ / n ≤ 2 * ((2 : ℝ) ^ j)⁻¹ ^ 2 := by
      rw [div_le_iff₀ hnR]
      have hi : 0 < ((2 : ℝ) ^ j)⁻¹ := by positivity
      have : ((2 : ℝ) ^ j)⁻¹ * 2 ^ j = 1 := inv_mul_cancel₀ h2.ne'
      nlinarith
    linarith
  have hyj : ∀ j, (2 : ℝ) ^ j * y j = 5 / c ^ 4 * (5000 / 6561) ^ j := fun j => by
    have e1 : (c * (9 / 10 : ℝ) ^ j) ^ 4 = c ^ 4 * (6561 / 10000 : ℝ) ^ j := by
      rw [mul_pow, ← pow_mul, mul_comm j 4, pow_mul]; norm_num
    have e2 : (5000 / 6561 : ℝ) ^ j = 1 / 2 ^ j / (6561 / 10000 : ℝ) ^ j := by
      rw [← one_div_pow, ← div_pow]; norm_num
    simp only [hy]
    rw [e1, e2]
    field_simp
  have hy0 : ∀ j, 0 ≤ y j := fun j => by rw [hy]; positivity
  calc μ {u | ¬ DKS.Good n c K u}
      ≤ ∑ j ∈ Finset.range (K + 1), ∑ m ∈ Finset.range (2 ^ j),
          μ {u | c * (9 / 10) ^ j < |DKS.incr n ((m : ℝ) / 2 ^ j) (((m : ℝ) + 1) / 2 ^ j) u|} :=
        (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun j _ => measure_biUnion_finset_le _ _))
    _ ≤ ∑ j ∈ Finset.range (K + 1), ∑ _m ∈ Finset.range (2 ^ j), ENNReal.ofReal (y j) :=
        Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun m hm => hterm j hj m hm
    _ = ENNReal.ofReal (∑ j ∈ Finset.range (K + 1), 5 / c ^ 4 * (5000 / 6561) ^ j) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hyj, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ENNReal.ofReal_mul (by positivity)]
        norm_cast
    _ ≤ ENNReal.ofReal (22 / c ^ 4) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.mul_sum, Finset.range_eq_Ico]
        have hg := geom_sum_Ico_le_of_lt_one (m := 0) (n := K + 1)
          (by norm_num : (0 : ℝ) ≤ 5000 / 6561) (by norm_num)
        have hc4 : 0 < 5 / c ^ 4 := by positivity
        calc 5 / c ^ 4 * ∑ i ∈ Finset.Ico 0 (K + 1), (5000 / 6561 : ℝ) ^ i
            ≤ 5 / c ^ 4 * ((5000 / 6561) ^ 0 / (1 - 5000 / 6561)) :=
              mul_le_mul_of_nonneg_left hg hc4.le
          _ ≤ 22 / c ^ 4 := by
              rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
              norm_num

/-! ### The quantile transform and the proof of `DonskerKS` -/

theorem DKS.measurable_finSeq (n i : ℕ) : Measurable fun x : Fin n → ℝ => finSeq x i := by
  by_cases h : i < n
  · simp only [finSeq, h, dite_true]; exact measurable_pi_apply _
  · simp only [finSeq, h, dite_false]; exact measurable_const

theorem DKS.measurable_empCdf (n : ℕ) (t : ℝ) :
    Measurable fun x : Fin n → ℝ => empCdf (finSeq x) n t := by
  unfold empCdf
  exact (Finset.measurable_sum _ fun i _ => Measurable.ite
    (measurableSet_le (DKS.measurable_finSeq n i) measurable_const) measurable_const
    measurable_const).const_mul _

theorem DKS.empCdf_finSeq (n : ℕ) (x : Fin n → ℝ) (t : ℝ) :
    empCdf (finSeq x) n t = (n : ℝ)⁻¹ * ∑ i : Fin n, if x i ≤ t then 1 else 0 := by
  unfold empCdf
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun i => if finSeq x i ≤ t then (1 : ℝ) else 0) n]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [finSeq, i.isLt]

/-- On the event that every `u_i` lies in `(0, 1)` and `Q(u_i)` is the quantile at `u_i`,
`√n (F_n(t) - F(t)) = DKS.incr n 0 (F t) u` for the sample `x = Q ∘ u`. -/
theorem DKS.sqrt_mul_empCdf_sub {G : ℝ → ℝ} (hG : IsCDF G) {n : ℕ} (hn : 0 < n)
    {u : Fin n → ℝ} (hu : ∀ i, u i ∈ Ioo 0 1 ∧ quantileMk G (u i) = quantileFn G (u i)) (t : ℝ) :
    √(n : ℝ) * (empCdf (finSeq fun i => quantileMk G (u i)) n t - G t) = DKS.incr n 0 (G t) u := by
  rw [DKS.empCdf_finSeq]
  have hind : ∀ i, (if quantileMk G (u i) ≤ t then (1 : ℝ) else 0) = DKS.ind 0 (G t) (u i) := fun i => by
    simp only [(hu i).2, hG.quantile_le_iff (hu i).1]
    unfold DKS.ind
    by_cases h : u i ≤ G t <;> simp [h, (hu i).1.1]
  simp_rw [hind]
  unfold DKS.incr
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : (n : ℝ) = √(n : ℝ) * √(n : ℝ) := (Real.mul_self_sqrt hnR.le).symm
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnR
  set A := ∑ i : Fin n, DKS.ind 0 (G t) (u i)
  set r := √(n : ℝ)
  rw [hsq]
  field_simp
  ring

theorem DKS.cdf_mem (R : Measure ℝ) [IsProbabilityMeasure R] (t : ℝ) :
    cdf R t ∈ Icc (0 : ℝ) 1 :=
  ⟨cdf_nonneg R t, cdf_le_one R t⟩

/-- **Tail bound for `√n ‖F_n - F‖_∞`**, uniform in `n`: for every law `R` on `ℝ` and every
`c ≥ 1`, `P(√n ‖F_n - F‖_∞ > 10 c + 1) ≤ 22 / c⁴`. Proved by chaining over dyadic intervals with
a fourth-moment bound (`DKS.bad_le`); no Dvoretzky–Kiefer–Wolfowitz inequality is used. -/
theorem sampleLaw_sqrt_sup_gt_le (R : Measure ℝ) [IsProbabilityMeasure R] {c : ℝ}
    (hc1 : 1 ≤ c) (n : ℕ) :
    sampleLaw R n {x | 10 * c + 1 < √(n : ℝ) * ⨆ t, |empCdf (finSeq x) n t - cdf R t|} ≤
      ENNReal.ofReal (22 / c ^ 4) := by
  have hc0 : 0 < c := lt_of_lt_of_le one_pos hc1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : {x : Fin 0 → ℝ | 10 * c + 1 <
        √((0 : ℕ) : ℝ) * ⨆ t, |empCdf (finSeq x) 0 t - cdf R t|} = ∅ := by
      ext x; simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul, mem_ofPred_eq,
        mem_empty_iff_false, iff_false, not_lt]
      linarith
    rw [this, measure_empty]; exact bot_le
  set F : ℝ → ℝ := ⇑(cdf R)
  have hF : IsCDF F := isCDF_cdf R
  set Q := quantileMk F
  have hmap : unifP.map Q = R := by
    exact map_quantileMk_cdf R
  have : SigmaFinite (unifP.map Q) := by rw [hmap]; infer_instance
  set μ := Measure.pi fun _ : Fin n => unifP
  set g : (Fin n → ℝ) → (Fin n → ℝ) := fun u i => Q (u i)
  have hg : Measurable g := measurable_pi_iff.mpr fun i => (measurable_quantileMk F).comp
    (measurable_pi_apply i)
  have hlaw : sampleLaw R n = μ.map g := by
    unfold sampleLaw
    rw [Measure.pi_map_pi (fun _ => (measurable_quantileMk F).aemeasurable), hmap]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnR
  set M := 10 * c + 1
  set S' : Set (Fin n → ℝ) := ⋃ q : ℚ, {x | M < √(n : ℝ) * |empCdf (finSeq x) n q - F q|}
  have hS'm : MeasurableSet S' := MeasurableSet.iUnion fun q => measurableSet_lt measurable_const
    ((continuous_abs.measurable.comp ((DKS.measurable_empCdf n q).sub_const _)).const_mul _)
  have hsub : {x : Fin n → ℝ | M < √(n : ℝ) * ⨆ t, |empCdf (finSeq x) n t - F t|} ⊆ S' := by
    intro x hx
    have hx' : M / √(n : ℝ) < ⨆ t, |empCdf (finSeq x) n t - F t| := by
      rw [div_lt_iff₀ hs, mul_comm]; exact hx
    obtain ⟨t, ht⟩ := exists_lt_of_lt_ciSup hx'
    have hMt : M < √(n : ℝ) * |empCdf (finSeq x) n t - F t| := by
      rw [div_lt_iff₀ hs, mul_comm] at ht; exact ht
    have hcont : ContinuousWithinAt (fun s => √(n : ℝ) * |empCdf (finSeq x) n s - F s|)
        (Ici t) t :=
      continuousWithinAt_const.mul
        (((isCDF_empCdf (finSeq x) hn).rightCts t).sub (hF.rightCts t)).abs
    obtain ⟨v, hv, hsubv⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp
      (hcont.eventually_const_lt hMt)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < v from hv)
    exact mem_iUnion.mpr ⟨q, hsubv ⟨hq1.le, hq2⟩⟩
  set Gd : Set ℝ := {v | v ∈ Ioo 0 1 ∧ Q v = quantileFn F v}
  have hGd : ∀ᵐ v ∂unifP, v ∈ Gd :=
    (ae_restrict_mem measurableSet_Ioo).and (hF.quantileFn_ae_eq_quantileMk.mono fun v hv => hv.symm)
  have hnull : μ {u | ¬ ∀ i, u i ∈ Gd} = 0 := by
    rw [← ae_iff]
    exact ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval _ i).ae hGd
  have hpre : g ⁻¹' S' ⊆ {u | ¬ ∀ i, u i ∈ Gd} ∪ {u | ¬ DKS.Good n c (DKS.level n) u} := by
    intro u hu
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hcon
    obtain ⟨hGu, hgood⟩ := hcon
    obtain ⟨q, hq⟩ := mem_iUnion.mp hu
    simp only [mem_ofPred_eq, g] at hq
    rw [← abs_of_pos hs, ← abs_mul, DKS.sqrt_mul_empCdf_sub hF hn hGu] at hq
    have hb := DKS.abs_incr_le hc0.le hgood (DKS.cdf_mem R q).1 (DKS.cdf_mem R q).2
    have hK : √(n : ℝ) / 2 ^ DKS.level n ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h1 : (n : ℝ) < 2 ^ DKS.level n := by exact_mod_cast DKS.lt_two_pow_level n
      have h2 : √(n : ℝ) ≤ n := by
        have : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
        nlinarith [Real.mul_self_sqrt hnR.le]
      linarith
    linarith
  calc sampleLaw R n {x | M < √(n : ℝ) * ⨆ t, |empCdf (finSeq x) n t - F t|}
      ≤ sampleLaw R n S' := measure_mono hsub
    _ = μ (g ⁻¹' S') := by rw [hlaw, Measure.map_apply hg hS'm]
    _ ≤ μ {u | ¬ ∀ i, u i ∈ Gd} + μ {u | ¬ DKS.Good n c (DKS.level n) u} :=
        (measure_mono hpre).trans (measure_union_le _ _)
    _ ≤ 0 + ENNReal.ofReal (22 / c ^ 4) := by rw [hnull]; gcongr; exact DKS.bad_le hn hc0
    _ = ENNReal.ofReal (22 / c ^ 4) := zero_add _

theorem donskerKS : DonskerKS := by
  intro R _ ε hε
  set c : ℝ := max 1 (22 / ε) with hcdef
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc0 : 0 < c := lt_of_lt_of_le one_pos hc1
  refine ⟨10 * c + 1, fun n => (sampleLaw_sqrt_sup_gt_le R hc1 n).trans ?_⟩
  refine ENNReal.ofReal_le_ofReal ?_
  have hc4 : c ≤ c ^ 4 := le_self_pow₀ hc1 (by norm_num)
  have hce : 22 / ε ≤ c := le_max_right _ _
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hε] at hce
  nlinarith

/-- The empirical cdf of the first `n` points depends only on them. -/
theorem empCdf_finSeq_restrict (y : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    empCdf (finSeq fun i : Fin n => y i) n t = empCdf y n t := by
  unfold empCdf
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [finSeq, Finset.mem_range.mp hi]

/-- **`√n ‖F_n - F‖_∞` is bounded in probability** for an i.i.d. sequence with law `μ`. -/
theorem donskerKS_iid {Ω : Type*} [MeasurableSpace Ω] {μ : Measure ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : IIDSample μ P X) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, ∀ n : ℕ, P {ω | M < √(n : ℝ) * ⨆ t, |empCdf (fun i => X i ω) n t - cdf μ t|} ≤
      ENNReal.ofReal ε := by
  have := hX.isProbabilityMeasure
  obtain ⟨M, hM⟩ := donskerKS μ ε hε
  refine ⟨M, fun n => ?_⟩
  set Φ : Ω → Fin n → ℝ := fun ω i => X i ω with hΦdef
  have hΦ : Measurable Φ := measurable_pi_iff.mpr fun i => hX.measurable i
  have hset : {ω | M < √(n : ℝ) * ⨆ t, |empCdf (fun i => X i ω) n t - cdf μ t|} =
      Φ ⁻¹' {x | M < √(n : ℝ) * ⨆ t, |empCdf (finSeq x) n t - cdf μ t|} := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, hΦdef, empCdf_finSeq_restrict (fun i => X i ω)]
  rw [hset]
  calc P (Φ ⁻¹' _) ≤ P.map Φ _ := Measure.le_map_apply hΦ.aemeasurable _
    _ = sampleLaw μ n _ := by rw [hX.map_fin n]
    _ ≤ _ := hM n

end QuantileProcess.Core
