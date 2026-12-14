/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.Core.Weak.DBL

/-!
# Efron's bootstrap: resamples, multinomial weights, conditional laws

* Efron's resample of `x_0, …, x_{n-1}` is `x_{I_0}, …, x_{I_{n-1}}` for an index map
  `I : Fin n → Fin n` drawn uniformly (`resample x n I`).
* `bootWeight I i = M_{n,i} = #{j : I_j = i}`, the multinomial weights; under the uniform law
  of `I` they are multinomial with `n` trials and cell probabilities `1/n`, and
  `∑_i M_{n,i} = n`. The bootstrap empirical objects `F_n^*, Q_n^*, …` are
  the empirical objects of `resample x n I`.
* `bootLaw n T`: the conditional law of a bootstrap statistic `T(I)` given the data, the
  uniform mixture over `I`.
-/

namespace QuantileProcess.Core

open MeasureTheory

/-- Efron's resample `x_{I_0}, …, x_{I_{n-1}}`, extended by `0` from index `n` on. -/
def resample (x : ℕ → ℝ) (n : ℕ) (I : Fin n → Fin n) : ℕ → ℝ :=
  fun j => if h : j < n then x (I ⟨j, h⟩) else 0

/-- The multinomial weight `M_{n,i} = #{j : I_j = i}`. -/
def bootWeight {n : ℕ} (I : Fin n → Fin n) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j => I j = i).card

/-- The index maps `I : Fin n → Fin n` form a nonempty type (it contains `id`), so the uniform
mixture `bootLaw n T` is a probability measure for every `n`. -/
instance nonempty_index_map (n : ℕ) : Nonempty (Fin n → Fin n) := ⟨id⟩

/-- The conditional law of a bootstrap statistic `T I` given the data. -/
noncomputable abbrev bootLaw (n : ℕ) {B : Type*} [MeasurableSpace B]
    (T : (Fin n → Fin n) → B) : Measure B :=
  unifLaw T

end QuantileProcess.Core
