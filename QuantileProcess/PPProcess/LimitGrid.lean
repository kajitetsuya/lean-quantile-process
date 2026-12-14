/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.PPProcess.LimitPair
import QuantileProcess.PPProcess.Covariance

/-!
# Step approximations on `(0, 1)`

The grid of mesh `1/k` on `[0, 1)` has cells `[j/k, (j+1)/k)`, `j < k` (`cell k j`). For a
monotone `g` and a weight `w ≥ 0` whose mass on every cell is at most `M`, the weighted `L¹`
distance between `g` and the step function with values `g(t_j)` at tags `t_j` in the closed cells
is at most `M (g(1) - g(0))` (`lintegral_osc_le`): on each cell the error is at most the increment
of `g` across the cell, and the increments telescope.
-/

namespace QuantileProcess.PPProcess

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
  QuantileProcess.QuantileL1
open scoped ENNReal

/-! ### The cells of the grid on `[0, 1)` -/

/-- The index of the cell of `[0, 1)` containing `u`. -/
noncomputable def cellIdx {k : ℕ} (hk : 0 < k) (u : ℝ) (hu : u ∈ Ico (0 : ℝ) 1) : Fin k :=
  ⟨(⌊(k : ℝ) * u⌋).toNat, by
    have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have h1 : ⌊(k : ℝ) * u⌋ < k := Int.floor_lt.mpr (by
      have := mul_lt_mul_of_pos_left hu.2 hk'; push_cast; linarith)
    omega⟩

theorem cellIdx_eq {k : ℕ} (hk : 0 < k) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    (((cellIdx hk u hu : ℕ) : ℤ)) = ⌊(k : ℝ) * u⌋ := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h0 : 0 ≤ ⌊(k : ℝ) * u⌋ := Int.floor_nonneg.mpr (mul_nonneg hk'.le hu.1)
  simp [cellIdx, Int.toNat_of_nonneg h0]

theorem mem_cell_cellIdx {k : ℕ} (hk : 0 < k) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    u ∈ cell k ((cellIdx hk u hu : ℕ) : ℤ) :=
  (mem_cell_iff hk).mpr (cellIdx_eq hk hu).symm

theorem eq_cellIdx_of_mem {k : ℕ} (hk : 0 < k) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) {j : Fin k}
    (h : u ∈ cell k ((j : ℕ) : ℤ)) : j = cellIdx hk u hu := by
  have h1 := (mem_cell_iff hk).mp h
  have h2 := cellIdx_eq hk hu
  ext
  exact_mod_cast h1.symm.trans h2.symm

theorem cell_subset_Icc (k : ℕ) (j : ℕ) :
    cell k (j : ℤ) ⊆ Icc ((j : ℝ) / k) (((j : ℝ) + 1) / k) := by
  intro u hu; simp only [cell, Int.cast_natCast, mem_Ico] at hu; exact ⟨hu.1, hu.2.le⟩

/-- A sum of cell indicators is the value on the cell containing the point. -/
theorem sum_cell_indicator_fin {k : ℕ} (hk : 0 < k) {E : Type*} [AddCommMonoid E] (c : Fin k → E)
    {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    ∑ j : Fin k, (cell k ((j : ℕ) : ℤ)).indicator (fun _ => c j) u = c (cellIdx hk u hu) := by
  rw [Finset.sum_eq_single (cellIdx hk u hu)]
  · exact indicator_of_mem (mem_cell_cellIdx hk hu) _
  · intro j _ hj
    exact indicator_of_notMem (fun h => hj (eq_cellIdx_of_mem hk hu h)) _
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The increments of `g` across the cells telescope. -/
theorem sum_fin_increment (g : ℝ → ℝ) {k : ℕ} (hk : 0 < k) :
    ∑ j : Fin k, (g (((j : ℝ) + 1) / k) - g ((j : ℝ) / k)) = g 1 - g 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => g (((j : ℝ) + 1) / k) - g ((j : ℝ) / k))]
  have := Finset.sum_range_sub (fun j : ℕ => g ((j : ℝ) / k)) k
  simp only [Nat.cast_succ] at this
  rw [this]
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  simp [div_self hk']

/-! ### The oscillation bound -/

/-- **Oscillation bound**: for monotone `g`, a weight `w ≥ 0` with mass at most `M` on every
cell, and tags `t_j` in the closed cells,
`∫_{[0,1)} w |g - ∑_j 1_{cell j} g(t_j)| ≤ M (g(1) - g(0))`. -/
theorem lintegral_osc_le {g : ℝ → ℝ} (hg : Monotone g) {w : ℝ → ℝ} (hw : Measurable w)
    {k : ℕ} (hk : 0 < k) {M : ℝ≥0∞}
    (hM : ∀ j : Fin k, ∫⁻ u in cell k ((j : ℕ) : ℤ), ENNReal.ofReal (w u) ≤ M) (t : Fin k → ℝ)
    (ht : ∀ j : Fin k, t j ∈ Icc ((j : ℝ) / k) (((j : ℝ) + 1) / k)) :
    ∫⁻ u in Ico 0 1, ENNReal.ofReal (w u) *
        ENNReal.ofReal |g u - ∑ j : Fin k, (cell k ((j : ℕ) : ℤ)).indicator (fun _ => g (t j)) u| ≤
      M * ENNReal.ofReal (g 1 - g 0) := by
  set Δ : Fin k → ℝ := fun j => g (((j : ℝ) + 1) / k) - g ((j : ℝ) / k) with hΔ
  have hΔ0 : ∀ j, 0 ≤ Δ j := fun j => sub_nonneg.mpr (hg (by
    have : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    exact div_le_div_of_nonneg_right (by linarith) this.le))
  have hpt : ∀ u ∈ Ico (0 : ℝ) 1, ENNReal.ofReal (w u) *
      ENNReal.ofReal |g u - ∑ j : Fin k, (cell k ((j : ℕ) : ℤ)).indicator (fun _ => g (t j)) u| ≤
      ∑ j : Fin k, (cell k ((j : ℕ) : ℤ)).indicator
        (fun u => ENNReal.ofReal (w u) * ENNReal.ofReal (Δ j)) u := by
    intro u hu
    set j0 := cellIdx hk u hu
    rw [sum_cell_indicator_fin hk _ hu]
    have hmem := mem_cell_cellIdx hk hu
    refine le_trans ?_ (Finset.single_le_sum (f := fun j : Fin k => (cell k ((j : ℕ) : ℤ)).indicator
      (fun u => ENNReal.ofReal (w u) * ENNReal.ofReal (Δ j)) u) (fun _ _ => bot_le)
      (Finset.mem_univ j0))
    rw [indicator_of_mem hmem]
    refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
    have hu' := cell_subset_Icc k j0 hmem
    have ht' := ht j0
    rw [abs_le]
    constructor
    · have := hg ht'.2; have := hg hu'.1; simp only [hΔ]; linarith
    · have := hg hu'.2; have := hg ht'.1; simp only [hΔ]; linarith
  calc ∫⁻ u in Ico 0 1, ENNReal.ofReal (w u) *
        ENNReal.ofReal |g u - ∑ j : Fin k, (cell k ((j : ℕ) : ℤ)).indicator (fun _ => g (t j)) u|
      ≤ ∫⁻ u in Ico 0 1, ∑ j : Fin k, (cell k ((j : ℕ) : ℤ)).indicator
          (fun u => ENNReal.ofReal (w u) * ENNReal.ofReal (Δ j)) u :=
        setLIntegral_mono' measurableSet_Ico fun u hu => hpt u hu
    _ ≤ ∫⁻ u, ∑ j : Fin k, (cell k ((j : ℕ) : ℤ)).indicator
          (fun u => ENNReal.ofReal (w u) * ENNReal.ofReal (Δ j)) u :=
        setLIntegral_le_lintegral _ _
    _ = ∑ j : Fin k, ENNReal.ofReal (Δ j) * ∫⁻ u in cell k ((j : ℕ) : ℤ), ENNReal.ofReal (w u) := by
        rw [lintegral_finsetSum _ fun j _ => (Measurable.indicator
          (hw.ennreal_ofReal.mul_const _) (measurableSet_cell _ _))]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [lintegral_indicator (measurableSet_cell _ _), lintegral_mul_const _ hw.ennreal_ofReal,
          mul_comm]
    _ ≤ ∑ j : Fin k, ENNReal.ofReal (Δ j) * M := Finset.sum_le_sum fun j _ =>
        mul_le_mul' le_rfl (hM j)
    _ = M * ENNReal.ofReal (g 1 - g 0) := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun j _ => hΔ0 j,
          sum_fin_increment g hk, mul_comm]

/-! ### The weighted influence function `ψ^a` -/

section PsiA

variable (μX μY : Measure ℝ) [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]

/-- `ψ^a(x, y)(u) = a (1{x ≤ Q(u)} - R(u)) - r(u) (1{F(y) ≤ R(u)} - H(R(u)))`; `ψ = ψ^1`. -/
noncomputable def psiA (a x y u : ℝ) : ℝ :=
  a * ((if x ≤ quantile μY u then 1 else 0) - ppCurve μX μY u) -
    deriv (ppCurve μX μY) u *
      ((if cdf μX y ≤ ppCurve μX μY u then 1 else 0) -
        cdf (μY.map (cdf μX)) (ppCurve μX μY u))

omit [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] in
theorem psi_eq_psiA (x y u : ℝ) : psi μX μY x y u = psiA μX μY 1 x y u := by
  simp [psi, psiA]

omit [IsProbabilityMeasure μX] in
theorem measurable_psiA (a : ℝ) :
    Measurable fun p : (ℝ × ℝ) × ℝ => psiA μX μY a p.1.1 p.1.2 p.2 := by
  have hR : Measurable (ppCurve μX μY) := (monotone_ppCurve μX μY).measurable
  have hQ : Measurable (quantile μY) := (isCDF_cdf μY).measurable_quantileFn
  have hF : Measurable (cdf μX) := measurable_cdf_coe μX
  have hH : Measurable (cdf (μY.map (cdf μX))) := (cdf _).mono.measurable
  unfold psiA
  refine (measurable_const.mul ((Measurable.ite (measurableSet_le measurable_fst.fst
    (hQ.comp measurable_snd)) measurable_const measurable_const).sub (hR.comp measurable_snd))).sub
    (((measurable_deriv _).comp measurable_snd).mul ((Measurable.ite
      (measurableSet_le (hF.comp measurable_fst.snd) (hR.comp measurable_snd))
      measurable_const measurable_const).sub (hH.comp (hR.comp measurable_snd))))

omit [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] in
theorem abs_psiA_le (a x y u : ℝ) :
    |psiA μX μY a x y u| ≤ |a| + |deriv (ppCurve μX μY) u| := by
  have hRu := ppCurve_mem_Icc μX μY u
  have h1 : |(if x ≤ quantile μY u then (1 : ℝ) else 0) - ppCurve μX μY u| ≤ 1 := by
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith [hRu.1, hRu.2]
  have h2 : |(if cdf μX y ≤ ppCurve μX μY u then (1 : ℝ) else 0) -
      cdf (μY.map (cdf μX)) (ppCurve μX μY u)| ≤ 1 := by
    have := cdf_nonneg (μY.map (cdf μX)) (ppCurve μX μY u)
    have := cdf_le_one (μY.map (cdf μX)) (ppCurve μX μY u)
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  unfold psiA
  calc _ ≤ |a * ((if x ≤ quantile μY u then (1 : ℝ) else 0) - ppCurve μX μY u)| +
        |deriv (ppCurve μX μY) u * ((if cdf μX y ≤ ppCurve μX μY u then 1 else 0) -
          cdf (μY.map (cdf μX)) (ppCurve μX μY u))| := abs_sub _ _
    _ ≤ |a| * 1 + |deriv (ppCurve μX μY) u| * 1 := by
        rw [abs_mul, abs_mul]; gcongr
    _ = _ := by ring

variable {μX μY} (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1)
include hR

theorem memLp_psiA (a x y : ℝ) : MemLp (psiA μX μY a x y) 1 unifP := by
  refine memLp_one_iff_integrable.mpr (Integrable.mono'
    ((integrable_const |a|).add (integrableOn_deriv_ppCurve hR).abs) ?_
    (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact abs_psiA_le μX μY a x y u))
  exact ((measurable_psiA μX μY a).comp ((measurable_const : Measurable fun _ : ℝ => (x, y)).prodMk
    measurable_id)).aestronglyMeasurable

/-- `ψ^a(x, y)` as an element of `L¹(0, 1)`. -/
noncomputable def psiAL (a : ℝ) (q : ℝ × ℝ) : L1Unit := (memLp_psiA hR a q.1 q.2).toLp _

omit [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] in
theorem integrable_deriv_ppCurve_indicator (k j : ℕ) :
    MemLp ((cell k j).indicator (deriv (ppCurve μX μY))) 1 unifP :=
  memLp_one_iff_integrable.mpr ((integrableOn_deriv_ppCurve hR).indicator (measurableSet_cell k j))

end PsiA

/-! ### Elements of `L¹(0, 1)` on the grid -/

/-- The class of `1_{[j/k, (j+1)/k)}` in `L¹(0, 1)`. -/
noncomputable def cellU (k j : ℕ) : L1Unit :=
  indicatorConstLp 1 (measurableSet_cell k j) (measure_ne_top unifP _) (1 : ℝ)

section Grid

variable {μX μY : Measure ℝ} [IsProbabilityMeasure μY]
  (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1)

/-- The class of `r 1_{[j/k, (j+1)/k)}` in `L¹(0, 1)`. -/
noncomputable def wcellU (k j : ℕ) : L1Unit :=
  (integrable_deriv_ppCurve_indicator hR k j).toLp _

theorem coeFn_step (k : ℕ) (c d : Fin k → ℝ) :
    ((∑ j : Fin k, (c j • cellU k j - d j • wcellU hR k j) : L1Unit) : ℝ → ℝ) =ᵐ[unifP]
      fun u => ∑ j : Fin k, (cell k ((j : ℕ) : ℤ)).indicator (fun _ => c j) u -
        deriv (ppCurve μX μY) u *
          ∑ j : Fin k, (cell k ((j : ℕ) : ℤ)).indicator (fun _ => d j) u := by
  have hall : ∀ᵐ u ∂unifP, ∀ j ∈ (Finset.univ : Finset (Fin k)),
      ((c j • cellU k j - d j • wcellU hR k j : L1Unit) : ℝ → ℝ) u =
        (cell k ((j : ℕ) : ℤ)).indicator (fun _ => c j) u -
          deriv (ppCurve μX μY) u * (cell k ((j : ℕ) : ℤ)).indicator (fun _ => d j) u := by
    refine (Filter.eventually_all_finset _).mpr fun j _ => ?_
    filter_upwards [Lp.coeFn_sub (c j • cellU k j) (d j • wcellU hR k j),
      Lp.coeFn_smul (c j) (cellU k j), Lp.coeFn_smul (d j) (wcellU hR k j),
      indicatorConstLp_coeFn (p := 1) (μ := unifP) (hs := measurableSet_cell k j)
        (hμs := measure_ne_top unifP _) (c := (1 : ℝ)),
      MemLp.coeFn_toLp (integrable_deriv_ppCurve_indicator hR k j)] with u e1 e2 e3 e4 e5
    rw [e1, Pi.sub_apply, e2, e3, Pi.smul_apply, Pi.smul_apply, cellU, e4, wcellU, e5]
    by_cases hu : u ∈ cell k ((j : ℕ) : ℤ)
    · simp [indicator_of_mem hu]; ring
    · simp [indicator_of_notMem hu]
  filter_upwards [Lp.coeFn_finsetSum (μ := unifP) (p := 1) Finset.univ
    (fun j : Fin k => c j • cellU k j - d j • wcellU hR k j), hall] with u h1 h2
  rw [h1, Finset.sum_apply, Finset.sum_congr rfl h2, Finset.sum_sub_distrib, Finset.mul_sum]

end Grid

/-! ### Tags and the step approximation of `ψ^a` -/

section Approx

variable (μX μY : Measure ℝ)

/-- The midpoint tag of the `j`-th cell. -/
noncomputable def tagB (k j : ℕ) : ℝ := ((j : ℝ) + 1 / 2) / k

open Classical in
/-- The tag for the `B₂` terms: a point `s` of the open cell with `H(R(s)) ≤ s` if there is one,
and the midpoint otherwise. -/
noncomputable def tagY (k j : ℕ) : ℝ :=
  if h : ∃ s ∈ Ioo ((j : ℝ) / k) (((j : ℝ) + 1) / k),
      cdf (μY.map (cdf μX)) (ppCurve μX μY s) ≤ s then h.choose else tagB k j

variable {μX μY}

theorem tagB_mem {k j : ℕ} (hk : 0 < k) : tagB k j ∈ Ioo ((j : ℝ) / k) (((j : ℝ) + 1) / k) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  unfold tagB
  constructor <;> exact div_lt_div_of_pos_right (by linarith) hk'

theorem tagY_mem {k j : ℕ} (hk : 0 < k) :
    tagY μX μY k j ∈ Ioo ((j : ℝ) / k) (((j : ℝ) + 1) / k) := by
  unfold tagY
  split_ifs with h
  · exact h.choose_spec.1
  · exact tagB_mem hk

theorem Ioo_cell_subset {k : ℕ} (hk : 0 < k) (j : Fin k) :
    Ioo (((j : ℕ) : ℝ) / k) ((((j : ℕ) : ℝ) + 1) / k) ⊆ Ioo 0 1 := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hj : ((j : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast j.2
  intro u hu
  exact ⟨lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hk'.le) hu.1,
    hu.2.trans_le ((div_le_one hk').mpr hj)⟩

theorem tagY_good {k j : ℕ}
    (h : ∃ s ∈ Ioo ((j : ℝ) / k) (((j : ℝ) + 1) / k),
      cdf (μY.map (cdf μX)) (ppCurve μX μY s) ≤ s) :
    cdf (μY.map (cdf μX)) (ppCurve μX μY (tagY μX μY k j)) ≤ tagY μX μY k j := by
  unfold tagY
  rw [dite_eq_left h]
  exact h.choose_spec.2

theorem ind_le_ind {p p' : Prop} [Decidable p] [Decidable p'] (h : p → p') :
    (if p then (1 : ℝ) else 0) ≤ if p' then 1 else 0 := by
  by_cases hp : p
  · simp [hp, h hp]
  · by_cases hp' : p' <;> simp [hp, hp']

variable [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
  (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1)

/-- The step approximation `ψ_k^a(x, y)` of `ψ^a(x, y)`. -/
noncomputable def psiK (a : ℝ) (k : ℕ) (q : ℝ × ℝ) : L1Unit :=
  ∑ j : Fin k, ((a * ((if q.1 ≤ quantile μY (tagB k j) then 1 else 0) -
      ppCurve μX μY (tagB k j))) • cellU k j -
    ((if cdf μX q.2 ≤ ppCurve μX μY (tagY μX μY k j) then 1 else 0) -
      cdf (μY.map (cdf μX)) (ppCurve μX μY (tagY μX μY k j))) • wcellU hR k j)

theorem deriv_ppCurve_nonneg (u : ℝ) : 0 ≤ deriv (ppCurve μX μY) u :=
  (monotone_ppCurve μX μY).deriv_nonneg

include hR in
/-- `∫_{cell} r = R((j+1)/k) - R(j/k)`. -/
theorem lintegral_cell_deriv {k : ℕ} (hk : 0 < k) (j : Fin k) :
    ∫⁻ u in cell k ((j : ℕ) : ℤ), ENNReal.ofReal (deriv (ppCurve μX μY) u) =
      ENNReal.ofReal (ppCurve μX μY ((((j : ℕ) : ℝ) + 1) / k) - ppCurve μX μY (((j : ℕ) : ℝ) / k)) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  set a : ℝ := ((j : ℕ) : ℝ) / k
  set b : ℝ := (((j : ℕ) : ℝ) + 1) / k
  have ha : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) hk'.le
  have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hk'.le
  have hb : b ≤ 1 := (div_le_one hk').mpr (by exact_mod_cast j.2)
  have hc : cell k ((j : ℕ) : ℤ) = Ico a b := by simp [cell, a, b]
  have hac : AbsolutelyContinuousOnInterval (ppCurve μX μY) a b :=
    hR.mono (by rw [uIcc_of_le hab, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha hb)
  have hint : IntegrableOn (deriv (ppCurve μX μY)) (Ioc a b) := by
    have := hac.intervalIntegrable_deriv
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at this
  rw [hc, setLIntegral_congr Ico_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun u => deriv_ppCurve_nonneg u), ← intervalIntegral.integral_of_le hab,
    hac.integral_deriv_eq_sub]

theorem lintegral_cell_const {k : ℕ} (hk : 0 < k) (j : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    ∫⁻ _u in cell k (j : ℤ), ENNReal.ofReal c = ENNReal.ofReal (c / k) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [setLIntegral_const, cell, Real.volume_Ico, ← ENNReal.ofReal_mul hc]
  congr 1
  push_cast
  field_simp
  ring

include hR in
/-- **Uniform approximation of `ψ^a`**: if every increment of `R` across a cell is at most `ε`,
then `‖ψ^a(x, y) - ψ_k^a(x, y)‖ ≤ 2 |a| / k + 2 ε` for every `(x, y)`. -/
theorem norm_psiAL_sub_psiK_le (a : ℝ) {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 ≤ ε)
    (hinc : ∀ j : Fin k, ppCurve μX μY ((((j : ℕ) : ℝ) + 1) / k) -
      ppCurve μX μY (((j : ℕ) : ℝ) / k) ≤ ε) (q : ℝ × ℝ) :
    ‖psiAL hR a q - psiK hR a k q‖ ≤ 2 * |a| / k + 2 * ε := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  set R := ppCurve μX μY with hRdef
  set r := deriv R with hrdef
  set H := cdf (μY.map (cdf μX)) with hHdef
  set g1 : ℝ → ℝ := endExt fun v => if q.1 ≤ quantile μY v then 1 else 0 with hg1def
  set g2 : ℝ → ℝ := fun v => if cdf μX q.2 ≤ R v then 1 else 0 with hg2def
  set HR : ℝ → ℝ := fun v => H (R v) with hHRdef
  set tB : Fin k → ℝ := fun j => tagB k j with htBdef
  set tY : Fin k → ℝ := fun j => tagY μX μY k j with htYdef
  set S : (Fin k → ℝ) → ℝ → ℝ := fun c u =>
    ∑ j : Fin k, (cell k ((j : ℕ) : ℤ)).indicator (fun _ => c j) u with hSdef
  set c : Fin k → ℝ := fun j => a * ((if q.1 ≤ quantile μY (tB j) then 1 else 0) - R (tB j))
  set d : Fin k → ℝ := fun j => (if cdf μX q.2 ≤ R (tY j) then 1 else 0) - H (R (tY j))
  have hK : psiK hR a k q = ∑ j : Fin k, (c j • cellU k j - d j • wcellU hR k j) := rfl
  -- monotonicity and ranges
  have hQm : MonotoneOn (fun v => if q.1 ≤ quantile μY v then (1 : ℝ) else 0) (Ioo 0 1) := by
    intro u hu v hv huv
    have := (isCDF_cdf μY).monotoneOn_quantile hu hv huv
    exact ind_le_ind fun h1 => h1.trans this
  have h01 : ∀ v ∈ Ioo (0 : ℝ) 1, (0 : ℝ) ≤ (if q.1 ≤ quantile μY v then 1 else 0) :=
    fun v _ => by split_ifs <;> norm_num
  have h11 : ∀ v ∈ Ioo (0 : ℝ) 1, (if q.1 ≤ quantile μY v then (1 : ℝ) else 0) ≤ 1 :=
    fun v _ => by split_ifs <;> norm_num
  have hg1m : Monotone g1 := monotone_endExt hQm h01 h11
  have hg1r : g1 1 - g1 0 ≤ 1 := by
    have := endExt_mem_Icc h01 h11 1; have := endExt_mem_Icc h01 h11 0
    simp only [mem_Icc] at *; linarith
  have hRm : Monotone R := monotone_ppCurve μX μY
  have hRr : R 1 - R 0 ≤ 1 := by
    have := ppCurve_mem_Icc μX μY 1; have := ppCurve_mem_Icc μX μY 0
    simp only [mem_Icc] at *; linarith
  have hg2m : Monotone g2 := by
    intro u v huv
    have := hRm huv
    exact ind_le_ind fun h1 => h1.trans this
  have hg2r : g2 1 - g2 0 ≤ 1 := by simp only [hg2def]; split_ifs <;> norm_num
  have hHRm : Monotone HR := (cdf _).mono.comp hRm
  have hHRr : HR 1 - HR 0 ≤ 1 := by
    have := cdf_le_one (μY.map (cdf μX)) (R 1); have := cdf_nonneg (μY.map (cdf μX)) (R 0)
    simp only [hHRdef, hHdef]; linarith
  have hr0 : ∀ u, 0 ≤ r u := fun u => deriv_ppCurve_nonneg u
  have htB : ∀ j : Fin k, tB j ∈ Icc (((j : ℕ) : ℝ) / k) ((((j : ℕ) : ℝ) + 1) / k) :=
    fun j => Ioo_subset_Icc_self (tagB_mem hk)
  have htY : ∀ j : Fin k, tY j ∈ Icc (((j : ℕ) : ℝ) / k) ((((j : ℕ) : ℝ) + 1) / k) :=
    fun j => Ioo_subset_Icc_self (tagY_mem hk)
  have hSm : ∀ c : Fin k → ℝ, Measurable (S c) := fun c =>
    Finset.measurable_sum _ fun j _ => measurable_const.indicator (measurableSet_cell _ _)
  -- the four error terms
  set T1 : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal |a| * ENNReal.ofReal |g1 u - S (fun j => g1 (tB j)) u|
  set T2 : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal |a| * ENNReal.ofReal |R u - S (fun j => R (tB j)) u|
  set T3 : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (r u) * ENNReal.ofReal |g2 u - S (fun j => g2 (tY j)) u|
  set T4 : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (r u) * ENNReal.ofReal |HR u - S (fun j => HR (tY j)) u|
  have hpt : ∀ᵐ u ∂unifP, ‖((psiAL hR a q - psiK hR a k q : L1Unit) : ℝ → ℝ) u‖ₑ ≤
      T1 u + T2 u + T3 u + T4 u := by
    filter_upwards [Lp.coeFn_sub (psiAL hR a q) (psiK hR a k q),
      MemLp.coeFn_toLp (memLp_psiA hR a q.1 q.2), hK ▸ coeFn_step hR k c d,
      ae_restrict_mem measurableSet_Ioo] with u e1 e2 e3 hu
    have hu' : u ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hu
    set j0 := cellIdx hk u hu'
    have hB0 : tB j0 ∈ Ioo (0 : ℝ) 1 := Ioo_cell_subset hk j0 (tagB_mem hk)
    have e4 : ((psiAL hR a q : L1Unit) : ℝ → ℝ) u = psiA μX μY a q.1 q.2 u := e2
    rw [e1, Pi.sub_apply, e4, e3]
    simp only [T1, T2, T3, T4, hSdef, sum_cell_indicator_fin hk _ hu']
    rw [hg1def, endExt_of_mem hu, endExt_of_mem hB0]
    have hid : psiA μX μY a q.1 q.2 u - (c j0 - r u * d j0) =
        a * (((if q.1 ≤ quantile μY u then 1 else 0) -
          (if q.1 ≤ quantile μY (tB j0) then 1 else 0)) - (R u - R (tB j0))) -
        r u * ((g2 u - g2 (tY j0)) - (HR u - HR (tY j0))) := by
      simp only [psiA, c, d, hg2def, hHRdef]; ring
    have hr := hr0 u
    rw [hid, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg _),
      ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul hr,
      ← ENNReal.ofReal_mul hr,
      ← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))) (mul_nonneg hr (abs_nonneg _)),
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))) (mul_nonneg hr (abs_nonneg _)))
        (mul_nonneg hr (abs_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ |a * (((if q.1 ≤ quantile μY u then (1 : ℝ) else 0) -
            (if q.1 ≤ quantile μY (tB j0) then 1 else 0)) - (R u - R (tB j0)))| +
          |r u * ((g2 u - g2 (tY j0)) - (HR u - HR (tY j0)))| := abs_sub _ _
      _ ≤ |a| * (|(if q.1 ≤ quantile μY u then (1 : ℝ) else 0) -
            (if q.1 ≤ quantile μY (tB j0) then 1 else 0)| + |R u - R (tB j0)|) +
          r u * (|g2 u - g2 (tY j0)| + |HR u - HR (tY j0)|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hr]
          gcongr <;> exact abs_sub _ _
      _ = _ := by ring
  -- integrate
  have hT1 : ∫⁻ u in Ico 0 1, T1 u ≤ ENNReal.ofReal (|a| / k) := by
    refine (lintegral_osc_le (w := fun _ => |a|) hg1m measurable_const hk
      (M := ENNReal.ofReal (|a| / k)) (fun j => (lintegral_cell_const hk j |a| (abs_nonneg a)).le)
      tB htB).trans ?_
    calc ENNReal.ofReal (|a| / k) * ENNReal.ofReal (g1 1 - g1 0)
        ≤ ENNReal.ofReal (|a| / k) * ENNReal.ofReal 1 := by gcongr
      _ = _ := by rw [ENNReal.ofReal_one, mul_one]
  have hT2 : ∫⁻ u in Ico 0 1, T2 u ≤ ENNReal.ofReal (|a| / k) := by
    refine (lintegral_osc_le (w := fun _ => |a|) hRm measurable_const hk
      (M := ENNReal.ofReal (|a| / k)) (fun j => (lintegral_cell_const hk j |a| (abs_nonneg a)).le)
      tB htB).trans ?_
    calc ENNReal.ofReal (|a| / k) * ENNReal.ofReal (R 1 - R 0)
        ≤ ENNReal.ofReal (|a| / k) * ENNReal.ofReal 1 := by gcongr
      _ = _ := by rw [ENNReal.ofReal_one, mul_one]
  have hMr : ∀ j : Fin k, ∫⁻ u in cell k ((j : ℕ) : ℤ), ENNReal.ofReal (r u) ≤ ENNReal.ofReal ε :=
    fun j => (lintegral_cell_deriv hR hk j).trans_le (ENNReal.ofReal_le_ofReal (hinc j))
  have hT3 : ∫⁻ u in Ico 0 1, T3 u ≤ ENNReal.ofReal ε := by
    refine (lintegral_osc_le hg2m (measurable_deriv _) hk hMr tY htY).trans ?_
    calc ENNReal.ofReal ε * ENNReal.ofReal (g2 1 - g2 0)
        ≤ ENNReal.ofReal ε * ENNReal.ofReal 1 := by gcongr
      _ = _ := by rw [ENNReal.ofReal_one, mul_one]
  have hT4 : ∫⁻ u in Ico 0 1, T4 u ≤ ENNReal.ofReal ε := by
    refine (lintegral_osc_le hHRm (measurable_deriv _) hk hMr tY htY).trans ?_
    calc ENNReal.ofReal ε * ENNReal.ofReal (HR 1 - HR 0)
        ≤ ENNReal.ofReal ε * ENNReal.ofReal 1 := by gcongr
      _ = _ := by rw [ENNReal.ofReal_one, mul_one]
  have hm1 : Measurable T1 := measurable_const.mul
    ((continuous_abs.measurable.comp (hg1m.measurable.sub (hSm _))).ennreal_ofReal)
  have hm2 : Measurable T2 := measurable_const.mul
    ((continuous_abs.measurable.comp (hRm.measurable.sub (hSm _))).ennreal_ofReal)
  have hm3 : Measurable T3 := (measurable_deriv _).ennreal_ofReal.mul
    ((continuous_abs.measurable.comp (hg2m.measurable.sub (hSm _))).ennreal_ofReal)
  have htot : ENNReal.ofReal ‖psiAL hR a q - psiK hR a k q‖ ≤
      ENNReal.ofReal (2 * |a| / k + 2 * ε) := by
    rw [ofReal_norm_L1Unit]
    calc ∫⁻ u, ‖((psiAL hR a q - psiK hR a k q : L1Unit) : ℝ → ℝ) u‖ₑ ∂unifP
        ≤ ∫⁻ u in Ioo 0 1, (T1 u + T2 u + T3 u + T4 u) := lintegral_mono_ae hpt
      _ ≤ ∫⁻ u in Ico 0 1, (T1 u + T2 u + T3 u + T4 u) :=
          lintegral_mono_set Ioo_subset_Ico_self
      _ = (∫⁻ u in Ico 0 1, T1 u) + (∫⁻ u in Ico 0 1, T2 u) + (∫⁻ u in Ico 0 1, T3 u) +
          (∫⁻ u in Ico 0 1, T4 u) := by
          have h12 : Measurable fun u => T1 u + T2 u := hm1.add hm2
          have h123 : Measurable fun u => T1 u + T2 u + T3 u := h12.add hm3
          rw [lintegral_add_left h123, lintegral_add_left h12, lintegral_add_left hm1]
      _ ≤ ENNReal.ofReal (|a| / k) + ENNReal.ofReal (|a| / k) + ENNReal.ofReal ε +
          ENNReal.ofReal ε := by gcongr
      _ = ENNReal.ofReal (2 * |a| / k + 2 * ε) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) hε, ← ENNReal.ofReal_add (by positivity) hε]
          congr 1; ring
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htot

end Approx

end QuantileProcess.PPProcess
