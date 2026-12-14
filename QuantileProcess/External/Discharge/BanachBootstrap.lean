/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.External.BanachBootstrap
import EmpiricalProcess.Bootstrap.SeparableBanach

/-!
# Proof of `BanachBootstrap`

The proof comes from the separate empirical-process package `EmpiricalProcess`, a Lake path
dependency of this package: `EmpiricalProcess.ae_tendsto_dBL_banachBootLaw` is the almost sure
bootstrap central limit theorem in a separable Banach space for an i.i.d. sequence `Y₀, Y₁, …`
with `E‖Y₀‖² < ∞` whose normalized centred sums converge weakly (Giné and Zinn 1990, Thm 2.4 and
Remark 2.5). It is applied to `Yᵢ = ψ(Xᵢ)`. The bridging steps are:

* `Yᵢ = ψ ∘ Xᵢ` is measurable, independent and identically distributed, since `ψ` is measurable;
* the two packages define `unifLaw`, `BL1` and `dBL` with the same bodies, so they agree by
  `rfl`;
* with `E ψ(X₀) = 0`, the normalized sum `n^{-1/2} ∑_{i<n} ψ(Xᵢ)` over `Finset.range n` is
  `EmpiricalProcess.banachSum` of the first `n` observations, a sum over `Fin n`, and for
  measurable maps the package's weak convergence `WeakConv` to `ν = ν ∘ id⁻¹` is Mathlib's
  `TendstoInDistribution` (`EmpiricalProcess.weakConv_iff_tendstoInDistribution`);
* the bootstrap sum `n^{-1/2} ∑_j (ψ(X_{I j}) − ψ(X_j))` equals Efron's bootstrap sum
  `n^{-1/2} ∑_j (ψ(X_{I j}) − n⁻¹ ∑_i ψ(X_i))` of the package, since
  `∑_j ψ(X_j) = n · n⁻¹ ∑_i ψ(X_i)` (both sums are empty when `n = 0`).
-/

namespace QuantileProcess.External

open Filter Topology MeasureTheory ProbabilityTheory

/-- The two packages' uniform finite mixtures agree. -/
theorem core_unifLaw_eq {W B : Type*} [Fintype W] [MeasurableSpace B] (f : W → B) :
    Core.unifLaw f = EmpiricalProcess.unifLaw f :=
  rfl

/-- The two packages' bounded Lipschitz distances agree. -/
theorem core_dBL_eq {B : Type*} [PseudoMetricSpace B] [MeasurableSpace B] (μ ν : Measure B) :
    Core.dBL μ ν = EmpiricalProcess.dBL μ ν :=
  rfl

/-- The bootstrap sum `n^{-1/2} ∑_j (x_{I j} − x_j)` has the conditional law of Efron's bootstrap
sum `n^{-1/2} ∑_j (x_{I j} − n⁻¹ ∑_i x_i)`. -/
theorem core_bootLaw_eq_banachBootLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {n : ℕ} (x : Fin n → E) :
    Core.bootLaw n (fun I => (√(n : ℝ))⁻¹ • ∑ j : Fin n, (x (I j) - x j)) =
      EmpiricalProcess.banachBootLaw x := by
  rw [Core.bootLaw, core_unifLaw_eq, EmpiricalProcess.banachBootLaw]
  congr 1
  funext I
  rw [EmpiricalProcess.banachBootProc, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  congr 2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_smul]

/-- **The bootstrap of normalized sums in a separable Banach space** (Giné and Zinn 1990,
Thm 2.4, p. 857, and Remark 2.5, p. 860), proved in the separate empirical-process package. -/
theorem banachBootstrap : BanachBootstrap := by
  intro B _ _ _ _ _ _ Ω _ P _ μ X hX ψ hψ hψ2 hψ0 ν _ hclt
  set Y : ℕ → Ω → B := fun i ω => ψ (X i ω) with hYdef
  have hYm : ∀ i, Measurable (Y i) := fun i => hψ.comp (hX.measurable i)
  have hYind : iIndepFun Y P := hX.indep.comp (fun _ => ψ) fun _ => hψ
  have hYid : ∀ i, IdentDistrib (Y i) (Y 0) P P := fun i => (hX.identDistrib i).comp hψ
  have hsum : ∀ n ω, EmpiricalProcess.banachSum (∫ ω, Y 0 ω ∂P) (fun i : Fin n => Y i ω) =
      (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, ψ (X i ω) := by
    intro n ω
    rw [EmpiricalProcess.banachSum, hYdef, hψ0, Finset.sum_range]
    simp only [sub_zero]
  have hSm : ∀ n : ℕ, Measurable fun ω => (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, ψ (X i ω) :=
    fun n => (Finset.measurable_sum _ fun i _ => hYm i).const_smul _
  have hweak : EmpiricalProcess.WeakConv (fun _ : ℕ => P)
      (fun n ω => EmpiricalProcess.banachSum (∫ ω, Y 0 ω ∂P) (fun i : Fin n => Y i ω)) atTop
      ν := by
    simp only [hsum]
    have h := (EmpiricalProcess.weakConv_iff_tendstoInDistribution (l := atTop)
      (μ := fun _ : ℕ => P) hSm (μ' := ν) measurable_id).2 hclt
    rwa [Measure.map_id] at h
  filter_upwards [EmpiricalProcess.ae_tendsto_dBL_banachBootLaw hYm hYind hYid hψ2 hweak]
    with ω hω
  refine hω.congr fun n => ?_
  rw [core_dBL_eq, ← core_bootLaw_eq_banachBootLaw]

end QuantileProcess.External
