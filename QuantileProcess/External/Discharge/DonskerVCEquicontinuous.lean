/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.External.DonskerVCEquicontinuous
import QuantileProcess.Core.Empirical.DonskerContinuous
import EmpiricalProcess.Donsker.VCDonsker

/-!
# Proof of `DonskerVCEquicontinuous`, hence of `DonskerVCContinuous`

The proof comes from the separate empirical-process package `EmpiricalProcess`, a Lake path
dependency of this package: `EmpiricalProcess.eventually_measure_empProc_le_of_vc_of_forall`
is the asymptotic equicontinuity (2.1.8) of a pointwise separable VC-subgraph class with a
square-integrable envelope (van der Vaart and Wellner 2023, Thm 2.6.8). The bridging steps are:

* the strict subgraphs `Core.subgraphLT` and the shattering relation have the same bodies in the
  two packages; the form "for some `n`, no `n`-point set is shattered" of `Core.IsVCClass`
  implies the bounded-cardinality form of `EmpiricalProcess.IsVCClass`;
* `MemLp (F ∘ X₀) 2 P` is `MemLp F 2 (P ∘ X₀⁻¹)`, and the `L²` distance written as an integral
  over `Ω` is the `eLpNorm` over the law of `X₀`;
* `Core.classEmpProc`, a sum over `Finset.range n`, is `EmpiricalProcess.empProc` of the first
  `n` observations, a sum over `Fin n`.

With `donskerVCContinuous_of_equicontinuous`, this proves `Core.DonskerVCContinuous`.
-/

namespace QuantileProcess.External

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The form "for some `n`, no `n`-point set is shattered" of a VC class implies the
bounded-cardinality form of the empirical-process package. -/
theorem empiricalProcess_isVCClass_of_core {α : Type*} {C : Set (Set α)}
    (h : Core.IsVCClass C) : EmpiricalProcess.IsVCClass C := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, fun s hs => ?_⟩
  by_contra hlt
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (le_of_lt (not_le.1 hlt))
  exact hn t htc (hs.mono_right hts)

/-- `eLpNorm h 2 μ = √(∫ h²)` for `h ∈ L²`. -/
theorem eLpNorm_two_eq_ofReal_sqrt_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h : α → ℝ} (hh : MemLp h 2 μ) :
    eLpNorm h 2 μ = ENNReal.ofReal (Real.sqrt (∫ z, h z ^ 2 ∂μ)) := by
  rw [← ENNReal.ofReal_toReal hh.eLpNorm_ne_top]
  congr 1
  have h1 := hh.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
  rw [h1, ENNReal.toReal_ofReal (by positivity)]
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rw [Real.sqrt_eq_rpow, one_div]

/-- **Asymptotic equicontinuity of a VC-subgraph class with square-integrable envelope**
(van der Vaart and Wellner 2023, Thm 2.6.8), proved in the separate empirical-process
package. -/
theorem donskerVCEquicontinuous : DonskerVCEquicontinuous := by
  intro 𝓕 hVC h𝓕m Ω _ P _ μ X hX ⟨F, hFm, hF, hF2⟩ ⟨𝓖, h𝓖𝓕, h𝓖c, happ⟩ x hx η hη
  have hXm := hX.measurable
  set Q := P.map (X 0)
  have hF2' : MemLp F 2 Q :=
    (memLp_map_measure_iff hFm.aestronglyMeasurable (hXm 0).aemeasurable).2 hF2
  have hmem : ∀ f ∈ 𝓕, MemLp f 2 Q := fun f hf =>
    hF2'.of_le (h𝓕m f hf).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        simpa [Real.norm_eq_abs] using (hF f hf z).trans (le_abs_self _))
  have hsq : ∀ f ∈ 𝓕, ∀ g ∈ 𝓕, eLpNorm (f - g) 2 Q =
      ENNReal.ofReal (Real.sqrt (∫ ω, (f (X 0 ω) - g (X 0 ω)) ^ 2 ∂P)) := by
    intro f hf g hg
    rw [eLpNorm_two_eq_ofReal_sqrt_integral ((hmem f hf).sub (hmem g hg)),
      integral_map (hXm 0).aemeasurable
        ((((h𝓕m f hf).sub (h𝓕m g hg)).pow_const 2).aestronglyMeasurable)]
    rfl
  have hVC' : EmpiricalProcess.IsVCClass (EmpiricalProcess.subgraph '' 𝓕) :=
    empiricalProcess_isVCClass_of_core hVC
  have happ' : ∀ f ∈ 𝓕, ∃ g : ℕ → ℝ → ℝ, (∀ m, g m ∈ 𝓖) ∧
      Tendsto (fun m => eLpNorm (g m - f) 2 Q) atTop (𝓝 0) ∧
      ∀ z, Tendsto (fun m => g m z) atTop (𝓝 (f z)) := by
    intro f hf
    obtain ⟨g, hg𝓖, hgL, hgp⟩ := happ f hf
    refine ⟨g, hg𝓖, ?_, hgp⟩
    simp_rw [hsq _ (h𝓖𝓕 (hg𝓖 _)) f hf]
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have := (Real.continuous_sqrt.tendsto 0).comp hgL
    simpa [Function.comp_def] using this
  obtain ⟨δ, hδ, hev⟩ := EmpiricalProcess.eventually_measure_empProc_le_of_vc_of_forall P X
    hXm hX.indep hX.identDistrib hVC' h𝓕m hFm hF hF2' h𝓖𝓕 h𝓖c happ' hx hη
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hev] with n hn
  refine le_trans (measure_mono ?_) hn
  rintro ω ⟨f, hf, g, hg, hfg, hxfg⟩
  refine ⟨f, hf, g, hg, ?_, ?_⟩
  · rw [hsq f hf g hg]
    refine (ENNReal.ofReal_lt_ofReal_iff hδ).2 ?_
    rw [Real.sqrt_lt' hδ]
    exact hfg
  · convert hxfg using 2
    rw [EmpiricalProcess.empProc, Core.classEmpProc, Fin.sum_univ_eq_sum_range
      (fun i => (f - g) (X i ω) - ∫ z, (f - g) z ∂Q) n, integral_map (hXm 0).aemeasurable
      (((h𝓕m f hf).sub (h𝓕m g hg)).aestronglyMeasurable)]

/-- **Donsker theorem for VC-subgraph classes, in the separable continuous-index form**, with no
literature hypothesis: `donskerVCContinuous_of_equicontinuous` applied to
`donskerVCEquicontinuous`. -/
theorem donskerVCContinuous : Core.DonskerVCContinuous :=
  Core.donskerVCContinuous_of_equicontinuous donskerVCEquicontinuous

end QuantileProcess.External
