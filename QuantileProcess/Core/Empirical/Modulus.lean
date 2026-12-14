/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.Core.Empirical.DonskerKS

/-!
# The modulus of continuity of the uniform empirical process

On the chaining event `DKS.Good n c K u` (every dyadic increment of level `j ≤ K` is at most
`c (9/10)^j`), every increment of the uniform empirical process over an interval of length at
most `2^{-m}`, `m ≤ K`, is at most `25 c (9/10)^m + 2 √n 2^{-K}` (`DKS.abs_incr_le_modulus`).
With `DKS.bad_le` this gives asymptotic equicontinuity in probability
(`DKS.modulus_bad_le`): for `c > 0`, `m ≤ level n`,

  `P(∃ s ≤ t in [0, 1], t - s ≤ 2^{-m}, |𝔾_n(t) - 𝔾_n(s)| > 25 c (9/10)^m + 2/√n) ≤ 22/c⁴`,

where `P` of a set that need not be measurable is its outer measure. The i.i.d. transfer
(`DKS.iid_modBad_le`) is stated for a measurable event over rational pairs.

* `DKS.chain_from`: chaining from a dyadic point of level `m` to its descendants, the
  generalization of `DKS.chain` (the case `m = 0`).
-/

namespace QuantileProcess.Core

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Chaining from the level-`m` ancestor `⌊k / 2^d⌋ / 2^m` of the dyadic point `k / 2^{m+d}`. -/
theorem DKS.chain_from {n : ℕ} {c : ℝ} (hc : 0 ≤ c) {u : Fin n → ℝ} (m : ℕ) :
    ∀ d : ℕ, DKS.Good n c (m + d) u → ∀ k : ℕ, k ≤ 2 ^ (m + d) →
      |DKS.incr n (((k / 2 ^ d : ℕ) : ℝ) / 2 ^ m) ((k : ℝ) / 2 ^ (m + d)) u| ≤
        c * ∑ j ∈ Finset.range d, (9 / 10 : ℝ) ^ (m + 1 + j) := by
  intro d
  induction d with
  | zero =>
    intro _ k _
    simp [DKS.incr_self]
  | succ d ih =>
    intro hg k hk
    have hg' : DKS.Good n c (m + d) u := fun j hj l hl => hg j (by omega) l hl
    have hsum : ∑ j ∈ Finset.range (d + 1), (9 / 10 : ℝ) ^ (m + 1 + j) =
        ∑ j ∈ Finset.range d, (9 / 10 : ℝ) ^ (m + 1 + j) + (9 / 10) ^ (m + 1 + d) :=
      Finset.sum_range_succ _ _
    have h2 : (0 : ℝ) < 2 ^ (m + d) := by positivity
    have hpow : (2 : ℕ) ^ (m + (d + 1)) = 2 * 2 ^ (m + d) := by
      rw [← Nat.add_assoc, pow_succ]; ring
    have hpowR : (2 : ℝ) ^ (m + (d + 1)) = 2 * 2 ^ (m + d) := by
      rw [← Nat.add_assoc, pow_succ]; ring
    have hterm : 0 ≤ c * (9 / 10 : ℝ) ^ (m + 1 + d) := by positivity
    have hanc : ∀ p : ℕ, (2 * p) / 2 ^ (d + 1) = p / 2 ^ d ∧ (2 * p + 1) / 2 ^ (d + 1) = p / 2 ^ d := by
      intro p
      rw [pow_succ, mul_comm (2 ^ d) 2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      constructor
      · rw [Nat.mul_div_cancel_left _ (by norm_num)]
      · congr 1; omega
    obtain ⟨p, rfl | rfl⟩ := Nat.even_or_odd' k
    · have hp : p ≤ 2 ^ (m + d) := by rw [hpow] at hk; omega
      have e : ((2 * p : ℕ) : ℝ) / 2 ^ (m + (d + 1)) = (p : ℝ) / 2 ^ (m + d) := by
        rw [hpowR]; push_cast; field_simp
      rw [(hanc p).1, e, hsum, mul_add]
      linarith [ih hg' p hp]
    · have hp : p < 2 ^ (m + d) := by rw [hpow] at hk; omega
      rw [(hanc p).2]
      have e1 : 2 * (p : ℝ) / 2 ^ (m + (d + 1)) = (p : ℝ) / 2 ^ (m + d) := by
        rw [hpowR]; field_simp
      have e2 : (2 * (p : ℝ) + 1) / 2 ^ (m + (d + 1)) =
          ((2 * p + 1 : ℕ) : ℝ) / 2 ^ (m + (d + 1)) := by
        push_cast; ring
      have hb := hg (m + (d + 1)) le_rfl (2 * p) (by rw [hpow]; omega)
      push_cast at hb
      rw [e1, e2] at hb
      have hA0 : (0 : ℝ) ≤ ((p / 2 ^ d : ℕ) : ℝ) / 2 ^ m := by positivity
      have hAp : ((p / 2 ^ d : ℕ) : ℝ) / 2 ^ m ≤ (p : ℝ) / 2 ^ (m + d) := by
        rw [pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
        have : ((p / 2 ^ d : ℕ) : ℝ) * 2 ^ d ≤ p := by exact_mod_cast Nat.div_mul_le_self p (2 ^ d)
        nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) m]
      have hle : (p : ℝ) / 2 ^ (m + d) ≤ ((2 * p + 1 : ℕ) : ℝ) / 2 ^ (m + (d + 1)) := by
        rw [hpowR, div_le_div_iff₀ h2 (by positivity)]; push_cast; nlinarith
      rw [DKS.incr_add hAp hle, hsum, mul_add]
      have hb' : |DKS.incr n ((p : ℝ) / 2 ^ (m + d)) (((2 * p + 1 : ℕ) : ℝ) / 2 ^ (m + (d + 1))) u|
          ≤ c * (9 / 10 : ℝ) ^ (m + 1 + d) := by
        rw [show m + 1 + d = m + (d + 1) by ring]; exact hb
      exact (abs_add_le _ _).trans (add_le_add (ih hg' p hp.le) hb')

theorem DKS.geom_from_le (m d : ℕ) :
    ∑ j ∈ Finset.range d, (9 / 10 : ℝ) ^ (m + 1 + j) ≤ 9 * (9 / 10 : ℝ) ^ m := by
  have e : ∑ j ∈ Finset.range d, (9 / 10 : ℝ) ^ (m + 1 + j) =
      (9 / 10 : ℝ) ^ (m + 1) * ∑ j ∈ Finset.range d, (9 / 10 : ℝ) ^ j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [pow_add]
  rw [e, pow_succ]
  have := DKS.geom_le d
  have h0 : (0 : ℝ) ≤ (9 / 10) ^ m := by positivity
  nlinarith

/-- An increment over a subinterval of a cell of the level-`K` grid. -/
theorem DKS.abs_incr_le_cell {n : ℕ} {c : ℝ} (hc : 0 ≤ c) {K : ℕ} {u : Fin n → ℝ}
    (hg : DKS.Good n c K u) {k : ℕ} (hk : k ≤ 2 ^ K) {s : ℝ}
    (hs1 : (k : ℝ) / 2 ^ K ≤ s) (hs2 : s < ((k : ℝ) + 1) / 2 ^ K) (hs : s ≤ 1) :
    |DKS.incr n ((k : ℝ) / 2 ^ K) s u| ≤ c * (9 / 10) ^ K + √(n : ℝ) / 2 ^ K := by
  have h2 : (0 : ℝ) < 2 ^ K := by positivity
  have hsq : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
  have hlo := DKS.incr_ge (n := n) ((k : ℝ) / 2 ^ K) s u
  have hδ : √(n : ℝ) * (s - (k : ℝ) / 2 ^ K) ≤ √(n : ℝ) / 2 ^ K := by
    have : s - (k : ℝ) / 2 ^ K ≤ 1 / 2 ^ K := by
      have e : ((k : ℝ) + 1) / 2 ^ K = (k : ℝ) / 2 ^ K + 1 / 2 ^ K := add_div _ _ _
      linarith
    calc √(n : ℝ) * (s - (k : ℝ) / 2 ^ K) ≤ √(n : ℝ) * (1 / 2 ^ K) :=
          mul_le_mul_of_nonneg_left this hsq
      _ = _ := by ring
  rcases lt_or_ge k (2 ^ K) with hkK | hkK
  · -- `s` lies in the dyadic cell `(k/2^K, (k+1)/2^K]`
    have hb := hg K le_rfl k hkK
    have hs' : s ≤ ((k : ℝ) + 1) / 2 ^ K := hs2.le
    have eadd := DKS.incr_add (n := n) hs1 hs' u
    have hup := DKS.incr_ge (n := n) s (((k : ℝ) + 1) / 2 ^ K) u
    have hδ' : √(n : ℝ) * (((k : ℝ) + 1) / 2 ^ K - s) ≤ √(n : ℝ) / 2 ^ K := by
      have : ((k : ℝ) + 1) / 2 ^ K - s ≤ 1 / 2 ^ K := by
        have : (k : ℝ) / 2 ^ K + 1 / 2 ^ K = ((k : ℝ) + 1) / 2 ^ K := (add_div _ _ _).symm
        linarith
      calc √(n : ℝ) * (((k : ℝ) + 1) / 2 ^ K - s) ≤ √(n : ℝ) * (1 / 2 ^ K) :=
            mul_le_mul_of_nonneg_left this hsq
        _ = _ := by ring
    rw [abs_le] at hb ⊢
    constructor <;> linarith [hb.1, hb.2]
  · -- `k = 2^K`, so `s = 1`
    have hkeq : (k : ℝ) / 2 ^ K = 1 := by
      have : k = 2 ^ K := le_antisymm hk hkK
      rw [this]; push_cast; exact div_self h2.ne'
    have hs1' : s = 1 := le_antisymm hs (hkeq ▸ hs1)
    rw [hkeq, hs1', DKS.incr_self, abs_zero]
    positivity

/-- **Modulus of continuity on the chaining event**: for `0 ≤ s ≤ t ≤ 1` with
`t - s ≤ 2^{-m}` and `m ≤ K`, `|𝔾_n(s, t]| ≤ 25 c (9/10)^m + 2 √n 2^{-K}`. -/
theorem DKS.abs_incr_le_modulus {n : ℕ} {c : ℝ} (hc : 0 ≤ c) {m K : ℕ} (hmK : m ≤ K)
    {u : Fin n → ℝ} (hg : DKS.Good n c K u) {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (ht1 : t ≤ 1)
    (hd : t - s ≤ 1 / 2 ^ m) :
    |DKS.incr n s t u| ≤ 25 * c * (9 / 10) ^ m + 2 * (√(n : ℝ) / 2 ^ K) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmK
  set K := m + d with hKdef
  have h2 : (0 : ℝ) < 2 ^ K := by positivity
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have h2d : (0 : ℝ) < 2 ^ d := by positivity
  have hKR : (2 : ℝ) ^ K = 2 ^ m * 2 ^ d := by rw [hKdef, pow_add]
  -- grid points below `s` and `t`
  set ks := ⌊s * 2 ^ K⌋₊ with hks
  set kt := ⌊t * 2 ^ K⌋₊ with hkt
  have hksle : ks ≤ 2 ^ K := Nat.floor_le_of_le (by push_cast; nlinarith)
  have hktle : kt ≤ 2 ^ K := Nat.floor_le_of_le (by push_cast; nlinarith)
  have hS1 : (ks : ℝ) / 2 ^ K ≤ s := by
    rw [div_le_iff₀ h2]; exact Nat.floor_le (by positivity)
  have hS2 : s < ((ks : ℝ) + 1) / 2 ^ K := by
    rw [lt_div_iff₀ h2]; exact Nat.lt_floor_add_one _
  have hT1 : (kt : ℝ) / 2 ^ K ≤ t := by
    rw [div_le_iff₀ h2]; exact Nat.floor_le (by nlinarith)
  have hT2 : t < ((kt : ℝ) + 1) / 2 ^ K := by
    rw [lt_div_iff₀ h2]; exact Nat.lt_floor_add_one _
  have hkst : ks ≤ kt := Nat.floor_le_floor (by nlinarith)
  have hkt_le : kt ≤ ks + 2 ^ d := by
    have : t * 2 ^ K ≤ s * 2 ^ K + ((2 ^ d : ℕ) : ℝ) := by
      push_cast
      have : (t - s) * 2 ^ K ≤ 1 / 2 ^ m * 2 ^ K := mul_le_mul_of_nonneg_right hd h2.le
      rw [hKR] at this ⊢
      field_simp at this
      nlinarith
    calc kt ≤ ⌊s * 2 ^ K + ((2 ^ d : ℕ) : ℝ)⌋₊ := Nat.floor_le_floor this
      _ = ks + 2 ^ d := Nat.floor_add_natCast (by positivity) _
  -- ancestors at level `m`
  set as := ks / 2 ^ d with has
  set at' := kt / 2 ^ d with hat
  have has_at : as ≤ at' := Nat.div_le_div_right hkst
  have hat_as : at' ≤ as + 1 := by
    calc at' ≤ (ks + 2 ^ d) / 2 ^ d := Nat.div_le_div_right hkt_le
      _ = as + 1 := by rw [Nat.add_div_right _ (by positivity)]
  have hat_le : at' ≤ 2 ^ m := by
    calc at' ≤ 2 ^ K / 2 ^ d := Nat.div_le_div_right hktle
      _ = 2 ^ m := by rw [hKdef, pow_add, Nat.mul_div_cancel _ (by positivity)]
  set S := (ks : ℝ) / 2 ^ K
  set T := (kt : ℝ) / 2 ^ K
  set As := (as : ℝ) / 2 ^ m
  set At := (at' : ℝ) / 2 ^ m
  have hAnc : ∀ k : ℕ, ((k / 2 ^ d : ℕ) : ℝ) / 2 ^ m ≤ (k : ℝ) / 2 ^ K := fun k => by
    rw [hKR, div_le_div_iff₀ h2m (by positivity)]
    have : ((k / 2 ^ d : ℕ) : ℝ) * 2 ^ d ≤ k := by exact_mod_cast Nat.div_mul_le_self k (2 ^ d)
    nlinarith
  have hAsS : As ≤ S := hAnc ks
  have hAtT : At ≤ T := hAnc kt
  have hAsAt : As ≤ At := by
    rw [div_le_div_iff_of_pos_right h2m]; exact_mod_cast has_at
  have hAs0 : 0 ≤ As := by positivity
  have hST : S ≤ T := by rw [div_le_div_iff_of_pos_right h2]; exact_mod_cast hkst
  have hS0 : 0 ≤ S := by positivity
  -- the pieces
  have hcS := DKS.chain_from hc m d hg ks hksle
  have hcT := DKS.chain_from hc m d hg kt hktle
  have hgeo := DKS.geom_from_le m d
  have hAA : |DKS.incr n As At u| ≤ c * (9 / 10) ^ m := by
    rcases Nat.eq_or_lt_of_le has_at with h | h
    · rw [show At = As by simp only [At, As, h], DKS.incr_self, abs_zero]; positivity
    · have h1 : at' = as + 1 := by omega
      have hlt : as < 2 ^ m := by omega
      have hb := hg m (by omega) as hlt
      rw [show At = ((as : ℝ) + 1) / 2 ^ m by simp only [At, h1]; push_cast; ring]
      exact hb
  have hcellS := DKS.abs_incr_le_cell hc hg hksle hS1 hS2 (hst.trans ht1)
  have hcellT := DKS.abs_incr_le_cell hc hg hktle hT1 hT2 ht1
  have hpowK : (9 / 10 : ℝ) ^ K ≤ (9 / 10) ^ m := pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (by omega)
  -- decompositions
  have e1 := DKS.incr_add (n := n) hS1 hst u        -- S → s → t
  have e2 := DKS.incr_add (n := n) hST hT1 u         -- S → T → t
  have e3 := DKS.incr_add (n := n) hAsS hST u        -- As → S → T
  have e4 := DKS.incr_add (n := n) hAsAt hAtT u      -- As → At → T
  -- `incr s t = incr S T + incr T t - incr S s`, `incr S T = incr As At + incr At T - incr As S`
  have key : DKS.incr n s t u = (DKS.incr n As At u + DKS.incr n At T u - DKS.incr n As S u) +
      DKS.incr n T t u - DKS.incr n S s u := by linarith
  rw [key]
  have bS : |DKS.incr n As S u| ≤ c * (9 * (9 / 10) ^ m) := hcS.trans (by gcongr)
  have bT : |DKS.incr n At T u| ≤ c * (9 * (9 / 10) ^ m) := hcT.trans (by gcongr)
  have hcm : c * (9 / 10 : ℝ) ^ K ≤ c * (9 / 10) ^ m := mul_le_mul_of_nonneg_left hpowK hc
  calc |DKS.incr n As At u + DKS.incr n At T u - DKS.incr n As S u + DKS.incr n T t u -
        DKS.incr n S s u|
      ≤ |DKS.incr n As At u| + |DKS.incr n At T u| + |DKS.incr n As S u| +
          |DKS.incr n T t u| + |DKS.incr n S s u| := by
        have := abs_sub (DKS.incr n As At u + DKS.incr n At T u - DKS.incr n As S u +
          DKS.incr n T t u) (DKS.incr n S s u)
        have := abs_add_le (DKS.incr n As At u + DKS.incr n At T u - DKS.incr n As S u)
          (DKS.incr n T t u)
        have := abs_sub (DKS.incr n As At u + DKS.incr n At T u) (DKS.incr n As S u)
        have := abs_add_le (DKS.incr n As At u) (DKS.incr n At T u)
        linarith
    _ ≤ c * (9 / 10) ^ m + c * (9 * (9 / 10) ^ m) + c * (9 * (9 / 10) ^ m) +
          (c * (9 / 10) ^ K + √(n : ℝ) / 2 ^ K) + (c * (9 / 10) ^ K + √(n : ℝ) / 2 ^ K) := by
        gcongr
    _ ≤ 25 * c * (9 / 10) ^ m + 2 * (√(n : ℝ) / 2 ^ K) := by
        nlinarith [hcm, mul_nonneg hc (pow_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 10) m)]

/-- **Asymptotic equicontinuity of the uniform empirical process**: for `c > 0` and
`m ≤ level n`, with probability at least `1 - 22/c⁴` every increment of `𝔾_n` over an interval
of length at most `2^{-m}` is at most `25 c (9/10)^m + 2/√n`. -/
theorem DKS.modulus_bad_le {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) {m : ℕ}
    (hm : m ≤ DKS.level n) :
    (Measure.pi fun _ : Fin n => unifP)
      {u | ∃ s t : ℝ, 0 ≤ s ∧ s ≤ t ∧ t ≤ 1 ∧ t - s ≤ 1 / 2 ^ m ∧
        25 * c * (9 / 10) ^ m + 2 / √(n : ℝ) < |DKS.incr n s t u|} ≤
      ENNReal.ofReal (22 / c ^ 4) := by
  refine le_trans (measure_mono fun u hu => ?_) (DKS.bad_le hn hc)
  obtain ⟨s, t, hs0, hst, ht1, hd, hlt⟩ := hu
  intro hg
  have hb := DKS.abs_incr_le_modulus hc.le hm hg hs0 hst ht1 hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hK : √(n : ℝ) / 2 ^ DKS.level n ≤ 1 / √(n : ℝ) := by
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnR
    have h1 : (n : ℝ) < 2 ^ DKS.level n := by exact_mod_cast DKS.lt_two_pow_level n
    rw [div_le_div_iff₀ (by positivity) hs]
    nlinarith [Real.mul_self_sqrt hnR.le]
  have : 2 * (√(n : ℝ) / 2 ^ DKS.level n) ≤ 2 / √(n : ℝ) := by
    rw [show 2 / √(n : ℝ) = 2 * (1 / √(n : ℝ)) by ring]; linarith
  linarith

/-! ### Transfer to an i.i.d. sample from an arbitrary law -/

/-- The bad event of the modulus over rational pairs, for a sample `x : Fin n → ℝ`:
some `q, r ∈ ℚ` with `|F(q) - F(r)| < δ` and `√n |(F_n - F)(r) - (F_n - F)(q)| > a`. -/
def DKS.modBad (F : ℝ → ℝ) (n : ℕ) (δ a : ℝ) : Set (Fin n → ℝ) :=
  ⋃ q : ℚ, ⋃ r : ℚ, {x | |F q - F r| < δ ∧
    a < √(n : ℝ) * |(empCdf (finSeq x) n r - F r) - (empCdf (finSeq x) n q - F q)|}

theorem DKS.measurableSet_modBad (F : ℝ → ℝ) (n : ℕ) (δ a : ℝ) :
    MeasurableSet (DKS.modBad F n δ a) := by
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun r => ?_
  by_cases h : |F q - F r| < δ
  · simp only [h, true_and]
    exact measurableSet_lt measurable_const
      ((continuous_abs.measurable.comp (((DKS.measurable_empCdf n r).sub_const _).sub
        ((DKS.measurable_empCdf n q).sub_const _))).const_mul _)
  · simp [h]

/-- **Asymptotic equicontinuity in the `F` scale**: for samples from any law `R`,
`P(∃ q, r ∈ ℚ, |F(q) - F(r)| < 2^{-m}, √n |(F_n - F)(r) - (F_n - F)(q)| > 25 c (9/10)^m + 2/√n)
≤ 22/c⁴` for `c > 0` and `m ≤ level n`. -/
theorem DKS.sampleLaw_modBad_le (R : Measure ℝ) [IsProbabilityMeasure R] {n : ℕ} (hn : 0 < n)
    {c : ℝ} (hc : 0 < c) {m : ℕ} (hm : m ≤ DKS.level n) :
    sampleLaw R n (DKS.modBad (cdf R) n (1 / 2 ^ m) (25 * c * (9 / 10) ^ m + 2 / √(n : ℝ))) ≤
      ENNReal.ofReal (22 / c ^ 4) := by
  set F : ℝ → ℝ := ⇑(cdf R)
  have hF : IsCDF F := isCDF_cdf R
  set Q := quantileMk F
  have hmap : unifP.map Q = R := map_quantileMk_cdf R
  have : SigmaFinite (unifP.map Q) := by rw [hmap]; infer_instance
  set μ := Measure.pi fun _ : Fin n => unifP
  set g : (Fin n → ℝ) → (Fin n → ℝ) := fun u i => Q (u i)
  have hg : Measurable g := measurable_pi_iff.mpr fun i => (measurable_quantileMk F).comp
    (measurable_pi_apply i)
  have hlaw : sampleLaw R n = μ.map g := by
    unfold sampleLaw
    rw [Measure.pi_map_pi (fun _ => (measurable_quantileMk F).aemeasurable), hmap]
  set Gd : Set ℝ := {v | v ∈ Ioo 0 1 ∧ Q v = quantileFn F v}
  have hGd : ∀ᵐ v ∂unifP, v ∈ Gd :=
    (ae_restrict_mem measurableSet_Ioo).and (hF.quantileFn_ae_eq_quantileMk.mono fun v hv => hv.symm)
  have hnull : μ {u | ¬ ∀ i, u i ∈ Gd} = 0 := by
    rw [← ae_iff]
    exact ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval _ i).ae hGd
  set a := 25 * c * (9 / 10) ^ m + 2 / √(n : ℝ)
  have hpre : g ⁻¹' DKS.modBad F n (1 / 2 ^ m) a ⊆ {u | ¬ ∀ i, u i ∈ Gd} ∪
      {u | ∃ s t : ℝ, 0 ≤ s ∧ s ≤ t ∧ t ≤ 1 ∧ t - s ≤ 1 / 2 ^ m ∧ a < |DKS.incr n s t u|} := by
    intro u hu
    by_cases hGu : ∀ i, u i ∈ Gd
    · right
      obtain ⟨q, hu⟩ := mem_iUnion.mp hu
      obtain ⟨r, hu⟩ := mem_iUnion.mp hu
      obtain ⟨hqr, hlt⟩ := hu
      have hq := DKS.sqrt_mul_empCdf_sub hF hn hGu q
      have hr := DKS.sqrt_mul_empCdf_sub hF hn hGu r
      have hdiff : √(n : ℝ) * |(empCdf (finSeq fun i => Q (u i)) n r - F r) -
          (empCdf (finSeq fun i => Q (u i)) n q - F q)| =
          |DKS.incr n 0 (F r) u - DKS.incr n 0 (F q) u| := by
        rw [← hq, ← hr, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      change a < √(n : ℝ) * |(empCdf (finSeq fun i => Q (u i)) n r - F r) -
          (empCdf (finSeq fun i => Q (u i)) n q - F q)| at hlt
      rw [hdiff] at hlt
      have hFq := DKS.cdf_mem R q
      have hFr := DKS.cdf_mem R r
      rcases le_total (F q) (F r) with hle | hle
      · refine ⟨F q, F r, hFq.1, hle, hFr.2, ?_, ?_⟩
        · have := abs_sub_comm (F q) (F r) ▸ hqr; rw [abs_lt] at this; linarith
        · rwa [DKS.incr_add hFq.1 hle u, add_sub_cancel_left] at hlt
      · refine ⟨F r, F q, hFr.1, hle, hFq.2, ?_, ?_⟩
        · rw [abs_lt] at hqr; linarith
        · rwa [DKS.incr_add hFr.1 hle u, sub_add_cancel_left, abs_neg] at hlt
    · left; exact hGu
  calc sampleLaw R n (DKS.modBad F n (1 / 2 ^ m) a)
      = μ (g ⁻¹' DKS.modBad F n (1 / 2 ^ m) a) := by
        rw [hlaw, Measure.map_apply hg (DKS.measurableSet_modBad _ _ _ _)]
    _ ≤ μ {u | ¬ ∀ i, u i ∈ Gd} + μ {u | ∃ s t : ℝ, 0 ≤ s ∧ s ≤ t ∧ t ≤ 1 ∧
          t - s ≤ 1 / 2 ^ m ∧ a < |DKS.incr n s t u|} :=
        (measure_mono hpre).trans (measure_union_le _ _)
    _ ≤ 0 + ENNReal.ofReal (22 / c ^ 4) := by
        rw [hnull]; gcongr; exact DKS.modulus_bad_le hn hc hm
    _ = _ := zero_add _

/-- The same bound for an i.i.d. sequence `X` with law `R`. -/
theorem DKS.iid_modBad_le {Ω : Type*} [MeasurableSpace Ω] {R : Measure ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : IIDSample R P X) {n : ℕ} (hn : 0 < n)
    {c : ℝ} (hc : 0 < c) {m : ℕ} (hm : m ≤ DKS.level n) :
    P {ω | (fun i : Fin n => X i ω) ∈
      DKS.modBad (cdf R) n (1 / 2 ^ m) (25 * c * (9 / 10) ^ m + 2 / √(n : ℝ))} ≤
      ENNReal.ofReal (22 / c ^ 4) := by
  have := hX.isProbabilityMeasure
  set Φ : Ω → Fin n → ℝ := fun ω i => X i ω
  have hΦ : Measurable Φ := measurable_pi_iff.mpr fun i => hX.measurable i
  calc P {ω | Φ ω ∈ DKS.modBad (cdf R) n (1 / 2 ^ m) (25 * c * (9 / 10) ^ m + 2 / √(n : ℝ))}
      = P.map Φ (DKS.modBad (cdf R) n (1 / 2 ^ m) (25 * c * (9 / 10) ^ m + 2 / √(n : ℝ))) :=
        (Measure.map_apply hΦ (DKS.measurableSet_modBad _ _ _ _)).symm
    _ = sampleLaw R n _ := by rw [hX.map_fin n]
    _ ≤ _ := DKS.sampleLaw_modBad_le R hn hc hm

end QuantileProcess.Core
