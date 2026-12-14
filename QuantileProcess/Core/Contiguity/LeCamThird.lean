/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.Core.Contiguity.Defs
import EmpiricalProcess.Statistics.Contiguity

/-!
# Le Cam's third lemma

* `leCamThird`: a proof of `LeCamThird` (`Core/Contiguity/Defs.lean`), Le Cam's third lemma
  (van der Vaart and Wellner 2023, *Weak Convergence and Empirical Processes*, 2nd ed.,
  Thm 3.11.7, p. 552) for laws `Q_n = L_n · P_n` and a separable metric space `𝔻`.

The proof comes from the separate empirical-process package `EmpiricalProcess`:
`EmpiricalProcess.Contiguous.leCam_third` is Thm 3.11.7 for contiguous nets of laws, stated with
the likelihood ratio `EmpiricalProcess.likelihoodRatio Q P = dQ/dP` and the limit law
`EmpiricalProcess.leCamLaw μ`, `B ↦ ∫_{X ∈ B} V dμ`. The bridging steps are:

* contiguity in the sequential form `P_n(A_n) → 0 ⇒ Q_n(A_n) → 0` is
  `EmpiricalProcess.Contiguous` along `atTop` (`EmpiricalProcess.contiguous_atTop_iff`,
  Thm 3.11.5 (i) ⇔ (v), p. 551);
* the density `L_n` equals `dQ_n/dP_n` `P_n`-almost everywhere, since `Q_n = L_n · P_n`
  (Mathlib's `Measure.rnDeriv_withDensity`), so `(X_n, L_n)` and `(X_n, dQ_n/dP_n)` have the
  same law under `P_n`;
* for measurable maps the package's weak convergence `WeakConv` is Mathlib's
  `TendstoInDistribution` (`EmpiricalProcess.weakConv_iff_tendstoInDistribution`).
-/

namespace QuantileProcess.Core

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- **Le Cam's third lemma** (`LeCamThird`, van der Vaart and Wellner 2023, Thm 3.11.7, p. 552),
from `EmpiricalProcess.Contiguous.leCam_third`. -/
theorem leCamThird : LeCamThird := by
  intro 𝔻 _ _ _ _ Ω _ Pn Qn _ _ Ln hLm hL0 hQ hcont X hX μ _ hconv
  set V : ∀ n, Ω n → ℝ := fun n => EmpiricalProcess.likelihoodRatio (Qn n) (Pn n) with hV
  have hcon : EmpiricalProcess.Contiguous Qn Pn atTop :=
    EmpiricalProcess.contiguous_atTop_iff.2 hcont
  have hae : ∀ n, Ln n =ᵐ[Pn n] V n := by
    intro n
    have h1 : (Qn n).rnDeriv (Pn n) =ᵐ[Pn n] fun ω => ENNReal.ofReal (Ln n ω) := by
      rw [hQ n]
      exact Measure.rnDeriv_withDensity _ (hLm n).ennreal_ofReal
    filter_upwards [h1] with ω hω
    simp only [hV, EmpiricalProcess.likelihoodRatio, hω, ENNReal.toReal_ofReal (hL0 n ω)]
  have hXVm : ∀ n, Measurable fun ω => (X n ω, V n ω) := fun n =>
    (hX n).prodMk (EmpiricalProcess.measurable_likelihoodRatio _ _)
  have hw : EmpiricalProcess.WeakConv Pn (fun n ω => (X n ω, V n ω)) atTop μ := by
    have h := (EmpiricalProcess.weakConv_iff_tendstoInDistribution hXVm (μ' := μ)
      measurable_id).2 ⟨fun n => (hXVm n).aemeasurable, aemeasurable_id,
        hconv.tendsto.congr fun n => Subtype.ext (Measure.map_congr ((hae n).mono
          fun ω hω => by simp only [hω]))⟩
    rwa [Measure.map_id] at h
  obtain ⟨hprob, hQw⟩ := hcon.leCam_third hw
  refine ⟨EmpiricalProcess.leCamLaw μ, hprob, fun s hs => ?_, ?_⟩
  · rw [EmpiricalProcess.leCamLaw_apply _ hs, ← lintegral_indicator (measurable_fst hs)]
    refine lintegral_congr fun p => ?_
    by_cases hp : p.1 ∈ s
    · simp [hp]
    · simp [hp]
  · refine (EmpiricalProcess.weakConv_iff_tendstoInDistribution hX measurable_id).1 ?_
    rwa [Measure.map_id]

end QuantileProcess.Core
