/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.QuantileL1.EmpiricalL1
import Mathlib.MeasureTheory.Function.Floor

/-!
# Grid approximations on `[-k, k)`

For `k ≥ 1` the cells `[j/k, (j+1)/k)`, `-k² ≤ j < k²`, partition `[-k, k)`. A function `w` is
approximated by the step function equal to `w((j+1)/k)` on the `j`-th cell and to `0` off
`[-k, k)`; at `x ∈ [-k, k)` it takes the value `w(gridUp k x)`, where
`gridUp k x = (⌊k x⌋ + 1)/k ∈ (x, x + 1/k]`.

For a cdf `F`, `gridVar F k x` is the common variance of the approximation errors used for the
empirical process and for `B ∘ F` with `B` a Brownian bridge:
`p (1 - p)` with `p = F(gridUp k x) - F(x)` on `[-k, k)`, and `F(x)(1 - F(x))` off it.
`tendsto_lintegral_sqrt_gridVar`: `∫ √(gridVar F k) → 0` when `∫ √(F(1 - F)) < ∞`.
-/

namespace QuantileProcess.QuantileL1

open Set Filter Topology MeasureTheory QuantileProcess.Core
open scoped ENNReal

variable {F : ℝ → ℝ} {k : ℕ} {j : ℤ} {x : ℝ}

/-- The cell indices `-k² ≤ j < k²`. -/
def gridIdx (k : ℕ) : Finset ℤ := Finset.Ico (-(k : ℤ) ^ 2) ((k : ℤ) ^ 2)

/-- The cell `[j/k, (j+1)/k)`. -/
def cell (k : ℕ) (j : ℤ) : Set ℝ := Ico ((j : ℝ) / k) (((j : ℝ) + 1) / k)

/-- The right endpoint `(j+1)/k` of the `j`-th cell. -/
noncomputable def gridPt (k : ℕ) (j : ℤ) : ℝ := ((j : ℝ) + 1) / k

/-- The grid point to the right of `x`. -/
noncomputable def gridUp (k : ℕ) (x : ℝ) : ℝ := gridPt k ⌊(k : ℝ) * x⌋

theorem mem_cell_iff (hk : 0 < k) : x ∈ cell k j ↔ ⌊(k : ℝ) * x⌋ = j := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [Int.floor_eq_iff, cell, mem_Ico, div_le_iff₀ hk', lt_div_iff₀ hk']
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem measurableSet_cell (k : ℕ) (j : ℤ) : MeasurableSet (cell k j) := measurableSet_Ico

theorem floor_mem_gridIdx (hk : 0 < k) : ⌊(k : ℝ) * x⌋ ∈ gridIdx k ↔ x ∈ Ico (-(k : ℝ)) k := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [gridIdx, Finset.mem_Ico, Int.le_floor, Int.floor_lt, mem_Ico]
  push_cast
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by nlinarith, by nlinarith⟩

/-- The step function `∑_j a_j 1_{cell j}` evaluated at `x`. -/
theorem sum_cell_indicator (hk : 0 < k) (a : ℤ → ℝ) (x : ℝ) :
    ∑ j ∈ gridIdx k, (cell k j).indicator (fun _ => a j) x =
      if x ∈ Ico (-(k : ℝ)) k then a ⌊(k : ℝ) * x⌋ else 0 := by
  split_ifs with hx
  · rw [Finset.sum_eq_single ⌊(k : ℝ) * x⌋]
    · exact indicator_of_mem ((mem_cell_iff hk).mpr rfl) _
    · intro b _ hb
      exact indicator_of_notMem (fun h => hb ((mem_cell_iff hk).mp h).symm) _
    · intro h
      exact absurd ((floor_mem_gridIdx hk).mpr hx) h
  · refine Finset.sum_eq_zero fun j hj => indicator_of_notMem (fun h => ?_) _
    exact hx ((floor_mem_gridIdx hk).mp (((mem_cell_iff hk).mp h) ▸ hj))

theorem lt_gridUp (hk : 0 < k) (x : ℝ) : x < gridUp k x := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [gridUp, gridPt, lt_div_iff₀ hk']
  have := Int.lt_floor_add_one ((k : ℝ) * x)
  linarith

theorem gridUp_le (hk : 0 < k) (x : ℝ) : gridUp k x ≤ x + 1 / k := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [gridUp, gridPt, div_le_iff₀ hk']
  have := Int.floor_le ((k : ℝ) * x)
  have : (x + 1 / k) * k = k * x + 1 := by field_simp
  linarith

theorem measurable_gridUp (k : ℕ) : Measurable (gridUp k) := by
  unfold gridUp gridPt
  exact ((measurable_from_top.comp (Int.measurable_floor.comp
    (measurable_const.mul measurable_id))).add_const _).div_const _

/-! ### The common variance of the approximation errors -/

/-- `p (1 - p)` with `p = F(gridUp k x) - F(x)` on `[-k, k)`, and `F(x)(1 - F(x))` off it. -/
noncomputable def gridVar (F : ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Ico (-(k : ℝ)) k then
    (F (gridUp k x) - F x) * (1 - (F (gridUp k x) - F x))
  else F x * (1 - F x)

theorem gridVar_nonneg (hF : IsCDF F) (hk : 0 < k) (x : ℝ) : 0 ≤ gridVar F k x := by
  unfold gridVar
  split_ifs
  · have h1 : F x ≤ F (gridUp k x) := hF.mono (lt_gridUp hk x).le
    have h2 := hF.le_one (gridUp k x)
    have h3 := hF.nonneg x
    exact mul_nonneg (by linarith) (by linarith)
  · exact mul_nonneg (hF.nonneg x) (by linarith [hF.le_one x])

theorem measurable_gridVar (hF : IsCDF F) (k : ℕ) : Measurable (gridVar F k) := by
  unfold gridVar
  refine Measurable.ite measurableSet_Ico ?_ ?_
  · exact ((hF.measurable.comp (measurable_gridUp k)).sub hF.measurable).mul
      (measurable_const.sub ((hF.measurable.comp (measurable_gridUp k)).sub hF.measurable))
  · exact hF.measurable.mul (measurable_const.sub hF.measurable)

/-- `y ≤ √y` on `[0, 1]`, and `y (1 - y) ≥ y / 2` for `y ≤ 1/2`, give the domination. -/
theorem sqrt_le_sqrt_two_mul {y p : ℝ}
    (h : p ≤ 2 * (F y * (1 - F y))) : √p ≤ √2 * √(F y * (1 - F y)) := by
  rw [← Real.sqrt_mul (by norm_num)]
  exact Real.sqrt_le_sqrt h

/-- **`∫ √(gridVar F k) → 0`.** -/
theorem tendsto_lintegral_sqrt_gridVar (hF : IsCDF F)
    (hPQ : ∫⁻ x, ENNReal.ofReal √(F x * (1 - F x)) < ∞) :
    Tendsto (fun k : ℕ => ∫⁻ x, ENNReal.ofReal √(gridVar F (k + 1) x)) atTop (𝓝 0) := by
  set c := quantileFn F (1 / 2) with hc
  have hu : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  set s : ℝ → ℝ := fun x => √(F x * (1 - F x)) with hs
  set G : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (√2 * s x) + ENNReal.ofReal (√2 * s (x + 1)) +
    (Icc (c - 1) c).indicator 1 x with hG
  have hsm : Measurable s := Real.continuous_sqrt.measurable.comp
    (hF.measurable.mul (measurable_const.sub hF.measurable))
  -- domination
  have hdom : ∀ (k : ℕ) x, ENNReal.ofReal √(gridVar F (k + 1) x) ≤ G x := by
    intro k x
    have hk : 0 < k + 1 := k.succ_pos
    have hF1 := hF.le_one x
    have hF0 := hF.nonneg x
    unfold gridVar
    split_ifs with hx
    · set g := gridUp (k + 1) x
      have hxg := lt_gridUp hk x
      have hg1 : g ≤ x + 1 := (gridUp_le hk x).trans (by
        have : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact_mod_cast hk
        linarith)
      have hmono : F x ≤ F g := hF.mono hxg.le
      have hFg1 := hF.le_one g
      set p := F g - F x
      have hp0 : 0 ≤ p := by linarith
      have hp1 : p ≤ 1 := by linarith [hF.nonneg g]
      have hv : √(p * (1 - p)) ≤ √p := Real.sqrt_le_sqrt (by nlinarith)
      refine (ENNReal.ofReal_le_ofReal hv).trans ?_
      by_cases h1 : c ≤ x
      · have hFx : 1 / 2 ≤ F x := (hF.le_apply_iff_quantileFn_le hu).mpr h1
        have : p ≤ 2 * (F x * (1 - F x)) := by nlinarith
        refine le_trans ?_ (le_add_right (le_add_right le_rfl))
        exact ENNReal.ofReal_le_ofReal (sqrt_le_sqrt_two_mul (F := F) this)
      · by_cases h2 : x < c - 1
        · have hx1 : x + 1 < c := by linarith
          have hF1' : F (x + 1) < 1 / 2 := by
            by_contra hh
            exact (not_le.mpr hx1) ((hF.le_apply_iff_quantileFn_le hu).mp (not_lt.mp hh))
          have hFg : F g ≤ F (x + 1) := hF.mono hg1
          have : p ≤ 2 * (F (x + 1) * (1 - F (x + 1))) := by
            have := hF.nonneg (x + 1)
            nlinarith
          refine le_trans ?_ (le_add_right (le_add_left le_rfl))
          exact ENNReal.ofReal_le_ofReal (sqrt_le_sqrt_two_mul (F := F) this)
        · have hmem : x ∈ Icc (c - 1) c := ⟨not_lt.mp h2, (not_le.mp h1).le⟩
          refine le_trans ?_ (le_add_left le_rfl)
          rw [indicator_of_mem hmem, Pi.one_apply, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by
            rw [Real.sqrt_le_one]; exact hp1)
    · refine le_trans ?_ (le_add_right (le_add_right le_rfl))
      refine ENNReal.ofReal_le_ofReal ?_
      have : 1 ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
      nlinarith [Real.sqrt_nonneg (F x * (1 - F x))]
  -- integrability of the bound
  have hint : ∫⁻ x, G x ≠ ∞ := by
    have h1 : ∫⁻ x, ENNReal.ofReal (√2 * s x) < ∞ := by
      calc ∫⁻ x, ENNReal.ofReal (√2 * s x) = ENNReal.ofReal √2 * ∫⁻ x, ENNReal.ofReal (s x) := by
            rw [← lintegral_const_mul _ hsm.ennreal_ofReal]
            exact lintegral_congr fun x => ENNReal.ofReal_mul (Real.sqrt_nonneg _)
        _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hPQ
    have h2 : ∫⁻ x, ENNReal.ofReal (√2 * s (x + 1)) < ∞ := by
      rw [lintegral_add_right_eq_self (fun x => ENNReal.ofReal (√2 * s x)) (1 : ℝ)]
      exact h1
    have h3 : ∫⁻ x, (Icc (c - 1) c).indicator (1 : ℝ → ℝ≥0∞) x < ∞ := by
      rw [lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
      exact ENNReal.ofReal_lt_top
    have hm1 : Measurable fun x => ENNReal.ofReal (√2 * s x) :=
      (measurable_const.mul hsm).ennreal_ofReal
    have hm2 : Measurable fun x => ENNReal.ofReal (√2 * s (x + 1)) :=
      (measurable_const.mul (hsm.comp (measurable_id.add_const 1))).ennreal_ofReal
    show ∫⁻ x, (ENNReal.ofReal (√2 * s x) + ENNReal.ofReal (√2 * s (x + 1)) +
      (Icc (c - 1) c).indicator 1 x) ≠ ∞
    have hm12 : Measurable fun x =>
        ENNReal.ofReal (√2 * s x) + ENNReal.ofReal (√2 * s (x + 1)) := hm1.add hm2
    rw [lintegral_add_left hm12, lintegral_add_left hm1]
    exact (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨h1, h2⟩, h3⟩).ne
  -- pointwise limit
  have hlim : ∀ x, Tendsto (fun k : ℕ => ENNReal.ofReal √(gridVar F (k + 1) x)) atTop (𝓝 0) := by
    intro x
    have hg : Tendsto (fun k : ℕ => gridUp (k + 1) x) atTop (𝓝[>] x) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k => lt_gridUp k.succ_pos x⟩
      have hup : Tendsto (fun k : ℕ => x + 1 / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 x) := by
        have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have := h0.const_add x
        simp only [add_zero] at this
        refine this.congr fun k => ?_
        push_cast
        ring
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
        (fun k => (lt_gridUp k.succ_pos x).le) (fun k => gridUp_le k.succ_pos x)
    have hFg : Tendsto (fun k : ℕ => F (gridUp (k + 1) x)) atTop (𝓝 (F x)) :=
      (((hF.rightCts x).mono Ioi_subset_Ici_self).tendsto).comp hg
    have hp : Tendsto (fun k : ℕ => F (gridUp (k + 1) x) - F x) atTop (𝓝 0) := by
      simpa using hFg.sub_const (F x)
    have hv : Tendsto (fun k : ℕ => ENNReal.ofReal √((F (gridUp (k + 1) x) - F x) *
        (1 - (F (gridUp (k + 1) x) - F x)))) atTop (𝓝 0) := by
      have hc : Continuous fun p : ℝ => ENNReal.ofReal √(p * (1 - p)) :=
        ENNReal.continuous_ofReal.comp
          (Real.continuous_sqrt.comp (continuous_id.mul (continuous_const.sub continuous_id)))
      have := (hc.tendsto 0).comp hp
      simp only [zero_mul, Real.sqrt_zero, ENNReal.ofReal_zero] at this
      exact this
    have hev : ∀ᶠ k : ℕ in atTop, x ∈ Ico (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) := by
      obtain ⟨N, hN⟩ := exists_nat_gt |x|
      filter_upwards [eventually_ge_atTop N] with k hk
      have : (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (hk.trans k.le_succ)
      have := neg_abs_le x
      have := le_abs_self x
      exact ⟨by linarith, by linarith⟩
    refine hv.congr' (hev.mono fun k hk => ?_)
    simp only [gridVar, ite_eq_left hk]
  have hmeas : ∀ k : ℕ, Measurable fun x => ENNReal.ofReal √(gridVar F (k + 1) x) := fun k =>
    (Real.continuous_sqrt.measurable.comp (measurable_gridVar hF (k + 1))).ennreal_ofReal
  have := tendsto_lintegral_of_dominated_convergence G hmeas (fun k => ae_of_all _ (hdom k)) hint
    (ae_of_all _ hlim)
  simpa using this

end QuantileProcess.QuantileL1
