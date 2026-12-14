/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.PPProcess.Defs
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.MeasureTheory.Measure.Stieltjes

/-!
# The quantile function of `F(Y_i)` (Lemma 2)

Let `F` be the cdf of `X_i` and `Q` the quantile function of `Y_i`.

* `quantile_map_eq_leftLim`: the quantile function of the law of `F(Y_i)` is the left-continuous
  version `R̄ = leftLim R` of the P–P curve `R = F ∘ Q` on `(0, 1)`;
* `quantile_map_ae_eq`: hence it equals `R` almost everywhere on `(0, 1)`;
* `empQuantile_comp`: for every nondecreasing `F` and `n ≥ 1`, `F ∘ Q_n` is the empirical quantile
  function of `{F(Y_i)}_{i<n}` on `(0, 1)`.

The proofs go through two abstract sandwich bounds for the quantile function of a monotone image
(`quantileFn_le_comp`, `comp_quantileFn_le`) instead of through the law of `R̄(U)`, `U` uniform.
-/

namespace QuantileProcess.PPProcess

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core Function
open scoped ENNReal

/-! ### Quantile functions -/

section Generic

variable {G H F : ℝ → ℝ} (hG : IsCDF G) (hH : IsCDF H)

include hH in
theorem lt_quantileFn_of_lt {u x : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hx : H x < u) :
    x < quantileFn H u :=
  not_le.mp fun h => absurd ((hH.quantile_le_iff hu).mp h) (not_le.mpr hx)

include hH in
/-- Left continuity of a quantile function on `(0, 1)`. -/
theorem exists_forall_lt_quantileFn {u x : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hx : x < quantileFn H u) : ∃ v < u, ∀ w ∈ Ioo v u, x < quantileFn H w := by
  have hHx : H x < u := hH.apply_lt_of_lt_quantile hu hx
  refine ⟨max (H x) 0, max_lt hHx hu.1, fun w hw => ?_⟩
  have h1 := (le_max_left (H x) 0).trans_lt hw.1
  have h0 := (le_max_right (H x) 0).trans_lt hw.1
  exact lt_quantileFn_of_lt hH ⟨h0, hw.2.trans hu.2⟩ h1

include hG hH in
/-- Upper sandwich bound: if `G ≤ H ∘ F`, then `H⁻¹ ≤ F ∘ G⁻¹` on `(0, 1)`. -/
theorem quantileFn_le_comp (hA : ∀ y, G y ≤ H (F y)) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    quantileFn H u ≤ F (quantileFn G u) :=
  (hH.quantile_le_iff hu).mpr ((hG.le_apply_quantile hu).trans (hA _))

include hG hH in
/-- Lower sandwich bound: `F(G⁻¹(v)) ≤ H⁻¹(u)` for `v < u`, if `H(x)` is at most the left limit
of `G` at `a` whenever `x < F(a)`. -/
theorem comp_quantileFn_le
    (hB : ∀ a x u, x < F a → 0 ≤ u → (∀ t < a, G t ≤ u) → H x ≤ u)
    {u v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) (hvu : v < u) :
    F (quantileFn G v) ≤ quantileFn H u := by
  refine le_of_forall_lt fun x hx => ?_
  have h : H x ≤ v := hB _ x v hx hv.1.le fun t ht => (hG.apply_lt_of_lt_quantile hv ht).le
  exact lt_quantileFn_of_lt hH hu (h.trans_lt hvu)

include hG hH in
/-- Lower sandwich bound at `v = u`, under a strict version of the hypothesis. -/
theorem comp_quantileFn_le_of_strict
    (hB : ∀ a x u, x < F a → (∀ t < a, G t < u) → H x < u)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : F (quantileFn G u) ≤ quantileFn H u :=
  le_of_forall_lt fun x hx =>
    lt_quantileFn_of_lt hH hu (hB _ x u hx fun _ ht => hG.apply_lt_of_lt_quantile hu ht)

end Generic

/-! ### The population: Lemma 2, first assertion -/

section Population

variable (μX μY : Measure ℝ) [IsProbabilityMeasure μY]

theorem measurable_cdf_coe : Measurable (cdf μX) := (cdf μX).mono.measurable

theorem cdf_map_cdf_eq (t : ℝ) :
    cdf (μY.map (cdf μX)) t = μY.real (cdf μX ⁻¹' Iic t) := by
  rw [cdf_eq_real, map_measureReal_apply (measurable_cdf_coe μX) measurableSet_Iic]

theorem cdf_le_cdf_map (y : ℝ) : cdf μY y ≤ cdf (μY.map (cdf μX)) (cdf μX y) := by
  rw [cdf_map_cdf_eq, cdf_eq_real]
  exact measureReal_mono fun z (hz : z ≤ y) => ((cdf μX).mono hz : cdf μX z ≤ cdf μX y)

theorem cdf_map_le {a x u : ℝ} (hx : x < cdf μX a) (hu : 0 ≤ u) (h : ∀ t < a, cdf μY t ≤ u) :
    cdf (μY.map (cdf μX)) x ≤ u := by
  rw [cdf_map_cdf_eq, measureReal_def]
  have hsub : cdf μX ⁻¹' Iic x ⊆ Iio a := fun z (hz : cdf μX z ≤ x) =>
    not_le.mp fun haz => absurd ((cdf μX).mono haz) (not_le.mpr (hz.trans_lt hx))
  have hIio : μY (Iio a) ≤ ENNReal.ofReal u := by
    rw [← measure_cdf μY, StieltjesFunction.measure_Iio _ (tendsto_cdf_atBot μY), sub_zero]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Monotone.leftLim_eq_sSup (cdf μY).mono]
    exact csSup_le (nonempty_Iio.image _) (by rintro _ ⟨t, ht, rfl⟩; exact h t ht)
  exact ENNReal.toReal_le_of_le_ofReal hu ((measure_mono hsub).trans hIio)

theorem quantile_map_le_ppCurve {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    quantile (μY.map (cdf μX)) u ≤ ppCurve μX μY u := by
  rw [ppCurve_of_mem μX μY hu]
  exact quantileFn_le_comp (isCDF_cdf μY) (isCDF_cdf _) (cdf_le_cdf_map μX μY) hu

theorem ppCurve_le_quantile_map {u v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hvu : v < u) : ppCurve μX μY v ≤ quantile (μY.map (cdf μX)) u := by
  rw [ppCurve_of_mem μX μY hv]
  exact comp_quantileFn_le (isCDF_cdf μY) (isCDF_cdf _)
    (fun a x u hx hu h => cdf_map_le μX μY hx hu h) hv hu hvu

/-- **Lemma 2**, first assertion: on `(0, 1)` the quantile function of `F(Y_i)` is the
left-continuous version `R̄ = leftLim R` of the P–P curve. -/
theorem quantile_map_eq_leftLim {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    quantile (μY.map (cdf μX)) u = leftLim (ppCurve μX μY) u := by
  have hR := monotone_ppCurve μX μY
  have hbdd : BddAbove (ppCurve μX μY '' Iio u) :=
    ⟨1, by rintro _ ⟨t, _, rfl⟩; exact (ppCurve_mem_Icc μX μY t).2⟩
  rw [hR.leftLim_eq_sSup]
  refine le_antisymm (le_of_forall_lt fun x hx => ?_) (csSup_le (nonempty_Iio.image _) ?_)
  · obtain ⟨v, hvu, hv⟩ := exists_forall_lt_quantileFn (isCDF_cdf _) hu hx
    set w := (max v 0 + u) / 2 with hwdef
    have hw1 : max v 0 < w := by rw [hwdef]; linarith [max_lt hvu hu.1]
    have hw2 : w < u := by rw [hwdef]; linarith [max_lt hvu hu.1]
    have hw : w ∈ Ioo (0 : ℝ) 1 := ⟨(le_max_right v 0).trans_lt hw1, hw2.trans hu.2⟩
    calc x < quantile (μY.map (cdf μX)) w := hv w ⟨(le_max_left v 0).trans_lt hw1, hw2⟩
      _ ≤ ppCurve μX μY w := quantile_map_le_ppCurve μX μY hw
      _ ≤ sSup (ppCurve μX μY '' Iio u) := le_csSup hbdd ⟨w, hw2, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    by_cases ht0 : t ≤ 0
    · have hh : u / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      exact (hR (ht0.trans hh.1.le)).trans
        (ppCurve_le_quantile_map μX μY hh hu (by linarith [hu.1]))
    · exact ppCurve_le_quantile_map μX μY ⟨not_le.mp ht0, ht.trans hu.2⟩ hu ht

/-- The quantile function of `F(Y_i)` equals the P–P curve almost everywhere on `(0, 1)`. -/
theorem quantile_map_ae_eq :
    ∀ᵐ u ∂unifP, quantile (μY.map (cdf μX)) u = ppCurve μX μY u := by
  have hR := monotone_ppCurve μX μY
  have h0 : volume {u | ¬ContinuousAt (ppCurve μX μY) u} = 0 :=
    hR.countable_not_continuousAt.measure_zero _
  filter_upwards [ae_restrict_of_ae (ae_iff.2 h0), ae_restrict_mem measurableSet_Ioo]
    with u hcu hu
  rw [quantile_map_eq_leftLim μX μY hu,
    hR.continuousWithinAt_Iio_iff_leftLim_eq.1 hcu.continuousWithinAt]

end Population

/-! ### The sample: Lemma 2, second assertion -/

section Sample

variable {F : ℝ → ℝ} (hF : Monotone F) (y : ℕ → ℝ) {n : ℕ} (hn : 0 < n)

include hF in
theorem empCdf_le_empCdf_comp (z : ℝ) : empCdf y n z ≤ empCdf (fun i => F (y i)) n (F z) := by
  unfold empCdf
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  split_ifs with h1 h2 <;> norm_num
  exact h2 (hF h1)

include hF in
theorem empCdf_comp_lt {a x u : ℝ} (hx : x < F a) (h : ∀ t < a, empCdf y n t < u) :
    empCdf (fun i => F (y i)) n x < u := by
  set S := (Finset.range n).filter fun i => y i < a
  set ts := (insert (a - 1) (S.image y)).max' (Finset.insert_nonempty _ _) with htsdef
  have hts : ts < a := by
    rw [htsdef, Finset.max'_lt_iff]
    intro z hz
    rw [Finset.mem_insert, Finset.mem_image] at hz
    rcases hz with rfl | ⟨i, hi, rfl⟩
    · linarith
    · exact (Finset.mem_filter.1 hi).2
  refine lt_of_le_of_lt ?_ (h ts hts)
  unfold empCdf
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (by positivity)
  split_ifs with h1 h2 <;> norm_num
  have hia : y i < a := not_le.mp fun hai => absurd (hF hai) (not_le.mpr (h1.trans_lt hx))
  exact h2 (Finset.le_max' _ _ (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem y (Finset.mem_filter.2 ⟨hi, hia⟩))))

include hF hn in
/-- **Lemma 2**, second assertion: for nondecreasing `F`, `F ∘ Q_n` is the empirical quantile
function of `{F(Y_i)}_{i<n}` on `(0, 1)`. -/
theorem empQuantile_comp {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    empQuantile (fun i => F (y i)) n u = F (empQuantile y n u) :=
  le_antisymm
    (quantileFn_le_comp (isCDF_empCdf y hn) (isCDF_empCdf _ hn) (empCdf_le_empCdf_comp hF y) hu)
    (comp_quantileFn_le_of_strict (isCDF_empCdf y hn) (isCDF_empCdf _ hn)
      (fun _ _ _ hx h => empCdf_comp_lt hF y hx h) hu)

end Sample

end QuantileProcess.PPProcess
