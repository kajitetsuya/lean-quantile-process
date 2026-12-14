/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.PPProcess.Covariance
import QuantileProcess.Core.Bootstrap.L1
import Mathlib.Analysis.Real.Cardinality

/-!
# The bootstrap of the linear term

Let `L_n^*(I) = n^{-1/2} ∑_{j<n} (ψ(X_{I_j}, Y_{I_j}) - ψ(X_j, Y_j))` be Efron's bootstrap of the
linear term `L_n = n^{-1/2} ∑ ψ(X_i, Y_i)`. Almost surely its conditional law given the data
converges in `d_BL` to the Gaussian limit `ν` of `L_n` (`ae_tendsto_dBL_linBoot`).

This is `banachBootstrap_l1` (Core) for the kernel `ψ`.
The pairs `(X_i, Y_i)` are encoded as reals through a Borel isomorphism `ℝ × ℝ ≃ ℝ`
(`pairEquiv`), because `banachBootstrap_l1` is stated for real-valued samples.

* `measurable_toLp_psi`, `measurable_linN`: the linear term is a measurable function of the
  data.
-/

namespace QuantileProcess.PPProcess

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
  QuantileProcess.QuantileL1
open scoped ENNReal

/-- A Borel isomorphism `ℝ × ℝ ≃ ℝ`. -/
noncomputable def pairEquiv : ℝ × ℝ ≃ᵐ ℝ :=
  PolishSpace.measurableEquivOfNotCountable not_countable not_countable

variable {μX μY : Measure ℝ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]

section Measurable

variable (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1)
include hR

omit [IsProbabilityMeasure μX] in
theorem measurable_toLp_psi :
    Measurable fun q : ℝ × ℝ => (memLp_psi hR q.1 q.2).toLp (psi μX μY q.1 q.2) := by
  refine measurable_of_measurable_dist fun e => ?_
  have hdist : ∀ q : ℝ × ℝ, dist ((memLp_psi hR q.1 q.2).toLp (psi μX μY q.1 q.2)) e =
      ∫ u, |psi μX μY q.1 q.2 u - (e : ℝ → ℝ) u| ∂unifP := by
    intro q
    rw [dist_eq_norm, L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((memLp_psi hR q.1 q.2).toLp (psi μX μY q.1 q.2)) e,
      MemLp.coeFn_toLp (memLp_psi hR q.1 q.2)] with u h1 h2
    rw [h1, Pi.sub_apply, h2, Real.norm_eq_abs]
  simp_rw [hdist]
  exact (StronglyMeasurable.integral_prod_right' (ν := unifP)
    (f := fun p : (ℝ × ℝ) × ℝ => |psi μX μY p.1.1 p.1.2 p.2 - (e : ℝ → ℝ) p.2|)
    (continuous_abs.measurable.comp ((measurable_psi μX μY).sub
      ((Lp.stronglyMeasurable e).measurable.comp measurable_snd))).stronglyMeasurable).measurable

omit [IsProbabilityMeasure μX] in
theorem measurable_linN {Ω : Type*} [MeasurableSpace Ω] {X Y : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (n : ℕ) :
    Measurable fun ω => linN hR (fun i => X i ω) (fun i => Y i ω) n := by
  unfold linN
  refine Measurable.const_smul (Finset.measurable_sum (Finset.range n)
    (f := fun i (ω : Ω) => (memLp_psi hR (X i ω) (Y i ω)).toLp (psi μX μY (X i ω) (Y i ω)))
    fun i _ => ?_) ((√(n : ℝ))⁻¹)
  exact (measurable_toLp_psi hR).comp ((hX i).prodMk (hY i))

end Measurable

/-! ### The bootstrap of the linear term -/

/-- The bootstrap of the linear term, `n^{-1/2} ∑_j (ψ(x_{I_j}, y_{I_j}) - ψ(x_j, y_j))`. -/
noncomputable def linBoot (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1)
    (x y : ℕ → ℝ) (n : ℕ) (I : Fin n → Fin n) : L1Unit :=
  (√(n : ℝ))⁻¹ • ∑ j : Fin n, ((memLp_psi hR (x (I j)) (y (I j))).toLp
    (psi μX μY (x (I j)) (y (I j))) - (memLp_psi hR (x j) (y j)).toLp (psi μX μY (x j) (y j)))

omit [IsProbabilityMeasure μX] in
theorem linBoot_eq (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1) (x y : ℕ → ℝ)
    (n : ℕ) (I : Fin n → Fin n) :
    linBoot hR x y n I = linN hR (resample x n I) (resample y n I) n - linN hR x y n := by
  unfold linBoot linN
  rw [← smul_sub, ← Fin.sum_univ_eq_sum_range (fun i =>
      (memLp_psi hR (resample x n I i) (resample y n I i)).toLp
        (psi μX μY (resample x n I i) (resample y n I i))) n,
    ← Fin.sum_univ_eq_sum_range (fun i => (memLp_psi hR (x i) (y i)).toLp
      (psi μX μY (x i) (y i))) n, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [resample]

omit [IsProbabilityMeasure μX] in
/-- **Bootstrap of the linear term**: almost surely, `d_BL(𝓛*(L_n^*), ν) → 0`, where `ν` is the
limit of `L_n`. -/
theorem ae_tendsto_dBL_linBoot {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ} (h : IIDPairSample μX μY P X Y)
    (hR : AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1) (ν : Measure L1Unit)
    [IsProbabilityMeasure ν]
    (hlin : TendstoInDistribution (fun n ω => linN hR (fun i => X i ω) (fun i => Y i ω) n)
      atTop id (fun _ => P) ν) :
    ∀ᵐ ω ∂P, Tendsto (fun n => dBL (bootLaw n fun I =>
      linBoot hR (fun i => X i ω) (fun i => Y i ω) n I) ν) atTop (𝓝 0) := by
  set e := pairEquiv
  set Z : ℕ → Ω → ℝ := fun i ω => e (X i ω, Y i ω) with hZ
  have hZm : ∀ i, Measurable (Z i) := fun i => e.measurable.comp (h.measurable_pair i)
  have hS : IIDSample (P.map (Z 0)) P Z :=
    { measurable := hZm
      indep := h.indep.comp (fun _ => e) fun _ => e.measurable
      identDistrib := fun i => (h.identDistrib i).comp e.measurable
      map_eq := rfl }
  set k : ℝ → ℝ → ℝ := fun z u => psi μX μY (e.symm z).1 (e.symm z).2 u with hk
  have hkm : Measurable (Function.uncurry k) :=
    (measurable_psi μX μY).comp ((e.symm.measurable.comp measurable_fst).prodMk measurable_snd)
  have hkL : ∀ z, MemLp (k z) 1 unifP := fun z => memLp_psi hR _ _
  have hkZ : ∀ i ω, k (Z i ω) = psi μX μY (X i ω) (Y i ω) := fun i ω => by
    simp only [hk, hZ, MeasurableEquiv.symm_apply_apply]
  have hmean : ∀ᵐ s ∂unifP, Integrable (fun ω => k (Z 0 ω) s) P ∧ ∫ ω, k (Z 0 ω) s ∂P = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    simp only [hkZ]
    exact integral_psi_eq_zero h hs
  have hpg : ∫⁻ s, (∫⁻ ω, ENNReal.ofReal (k (Z 0 ω) s ^ 2) ∂P) ^ ((1 : ℝ) / 2) ∂unifP < ∞ := by
    simp only [hkZ]
    exact lintegral_psi_pregaussian_lt_top (P := P) (X := X) (Y := Y) hR
  have htoLp : ∀ i ω, (hkL (Z i ω)).toLp (k (Z i ω)) =
      (memLp_psi hR (X i ω) (Y i ω)).toLp (psi μX μY (X i ω) (Y i ω)) := fun i ω => by
    congr 1; simp only [hkZ]
  have hclt : TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ •
      ∑ i ∈ Finset.range n, (hkL (Z i ω)).toLp (k (Z i ω))) atTop id (fun _ => P) ν := by
    simp only [htoLp]
    exact hlin
  filter_upwards [banachBootstrap_l1 P unifP Z hS k hkm hkL hmean hpg ν hclt] with ω hω
  simpa only [htoLp, linBoot] using hω

end QuantileProcess.PPProcess
