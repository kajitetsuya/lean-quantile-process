/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Pólya's theorem for monotone functions

`PolyaMonotone` states, and `polyaMonotone` proves, Pólya's theorem for monotone functions
(Resnick 2005, *A Probability Path*, §8.8, Exercise 5(a)): if functions `f n`, each nondecreasing on `[0, 1]`, converge pointwise on `[0, 1]` to a limit
`g` that is continuous on `[0, 1]`, then the convergence is uniform on `[0, 1]`.

## Proof

The limit `g` is uniformly continuous on the compact interval `[0, 1]`. Given `ε > 0`, pick
`δ > 0` with `|g x - g y| < ε / 2` whenever `x, y ∈ [0, 1]` and `|x - y| < δ`, and a grid
`t_j = j / (N + 1)`, `j = 0, …, N + 1`, of mesh `1 / (N + 1) < δ`. For `n` large,
`|f n t_j - g t_j| < ε / 2` at every grid point, since there are finitely many. For `u ∈ [0, 1]`
with `t_j ≤ u ≤ t_{j+1}`, monotonicity gives `f n t_j ≤ f n u ≤ f n t_{j+1}`, and hence
`|f n u - g u| < ε`.

Mathlib's Dini theorem (`Monotone.tendstoUniformlyOn_of_forall_tendsto`) concerns sequences that
are monotone in the index `n`, not in the variable, so it does not apply here.
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology

/-- **Pólya's theorem** for monotone functions (Resnick 2005, *A Probability Path*, §8.8,
Exercise 5(a), p. 284: nondecreasing functions on `ℝ` converging pointwise to a continuous
limit converge uniformly on compact intervals).

If nondecreasing functions on `[0, 1]` converge pointwise on `[0, 1]` to a continuous limit,
the convergence is uniform on `[0, 1]`. This follows from Exercise 5(a) by extending each
function by constants outside `[0, 1]`. The statement is proved below as `polyaMonotone`. -/
def PolyaMonotone : Prop :=
  ∀ (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ), (∀ n, MonotoneOn (f n) (Icc 0 1)) →
    ContinuousOn g (Icc 0 1) →
      (∀ u ∈ Icc (0 : ℝ) 1, Tendsto (fun n => f n u) atTop (𝓝 (g u))) →
        TendstoUniformlyOn f g atTop (Icc 0 1)

/-- The grid point `j / (N + 1)` lies in `[0, 1]` when `j ≤ N + 1`. -/
lemma grid_mem_Icc {N j : ℕ} (hj : j ≤ N + 1) :
    (j : ℝ) / (N + 1) ∈ Icc (0 : ℝ) 1 := by
  have hpos : (0 : ℝ) < N + 1 := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_le_one hpos]
  exact_mod_cast hj

/-- **Pólya's theorem** for monotone functions on `[0, 1]`: pointwise convergence of
nondecreasing functions to a continuous limit is uniform on `[0, 1]`. -/
theorem polyaMonotone : PolyaMonotone := by
  intro f g hf hg hlim
  have huc : UniformContinuousOn g (Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hgδ⟩ := huc (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (K := ℝ) hδ
  have hpos : (0 : ℝ) < N + 1 := by positivity
  -- Eventually, `f n` is `ε / 2`-close to `g` at every grid point.
  have hev : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (N + 2),
      dist (f n ((j : ℝ) / (N + 1))) (g ((j : ℝ) / (N + 1))) < ε / 2 := by
    rw [eventually_all_finset]
    intro j hj
    have hj' : j ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact Metric.tendsto_nhds.mp (hlim _ (grid_mem_Icc hj')) _ (half_pos hε)
  filter_upwards [hev] with n hn u hu
  rw [dist_comm]
  set j : ℕ := ⌊u * (N + 1)⌋₊ with hj_def
  have hu0 : 0 ≤ u * (N + 1) := mul_nonneg hu.1 hpos.le
  have hj_le : (j : ℝ) ≤ u * (N + 1) := Nat.floor_le hu0
  have hj_lt : u * (N + 1) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  rcases lt_or_ge j (N + 1) with hjN | hjN
  · -- Generic case: `u` lies between the grid points `a = t_j` and `b = t_{j+1}`.
    set a : ℝ := (j : ℝ) / (N + 1) with ha_def
    set b : ℝ := ((j + 1 : ℕ) : ℝ) / (N + 1) with hb_def
    have ha : a ∈ Icc (0 : ℝ) 1 := grid_mem_Icc hjN.le
    have hb : b ∈ Icc (0 : ℝ) 1 := grid_mem_Icc (Nat.succ_le_of_lt hjN)
    have hau : a ≤ u := by
      rw [ha_def, div_le_iff₀ hpos]; exact hj_le
    have hub : u ≤ b := by
      rw [hb_def, le_div_iff₀ hpos]; push_cast; exact hj_lt.le
    have hba : b - a = 1 / (N + 1) := by
      rw [ha_def, hb_def]; push_cast; ring
    have hda : dist u a < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
    have hdb : dist u b < δ := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
    have hga := hgδ u hu a ha hda
    have hgb := hgδ u hu b hb hdb
    have hfa := hn j (Finset.mem_range.mpr (by omega))
    have hfb := hn (j + 1) (Finset.mem_range.mpr (by omega))
    rw [← ha_def] at hfa
    rw [← hb_def] at hfb
    have hmono_a : f n a ≤ f n u := hf n ha hu hau
    have hmono_b : f n u ≤ f n b := hf n hu hb hub
    rw [Real.dist_eq, abs_lt] at hga hgb hfa hfb ⊢
    constructor <;> linarith [hga.1, hga.2, hgb.1, hgb.2, hfa.1, hfa.2, hfb.1, hfb.2]
  · -- Endpoint case: `u = 1`, itself a grid point.
    have hN1 : ((N + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast hjN
    push_cast at hN1
    have hu1 : u = 1 := by
      refine le_antisymm hu.2 (le_of_mul_le_mul_right ?_ hpos)
      linarith
    have h1 := hn (N + 1) (Finset.mem_range.mpr (by omega))
    have hgrid : ((N + 1 : ℕ) : ℝ) / (N + 1) = u := by
      rw [hu1]; push_cast; exact div_self hpos.ne'
    rw [hgrid] at h1
    calc dist (f n u) (g u) < ε / 2 := h1
      _ < ε := half_lt_self hε

end QuantileProcess.IntegratedQuantile
