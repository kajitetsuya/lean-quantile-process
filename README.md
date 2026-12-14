# Lean Formalization of Results on the Quantile, P-P and Integrated Quantile Processes

This Lean package formalizes the results of three papers by Brendan K. Beare and Tetsuya Kaji:
[*A Necessary and Sufficient Condition for Convergence in Distribution of the Quantile Process
in L¹(0,1)*](https://doi.org/10.3150/26-BEJ2003), forthcoming in *Bernoulli*;
[*Convergence in Distribution of the P–P Process in L¹[0,1]*](https://doi.org/10.1002/sta4.70177),
*Stat* (2026); and [*The Integrated Quantile Process under Heavy
Tails*](https://doi.org/10.48550/arXiv.2612.17959), arXiv:2612.17959. The first
two papers give exact conditions for the quantile process and the P–P process to converge in
distribution in L¹; the third gives exact conditions for the integrated quantile process in
L¹(0,1), in the Alexiewicz norm and in the uniform norm, with the bootstrap, the Lorenz curve,
the Gini coefficient and efficiency.

Every result is proved with no `sorry`, and every declaration depends only on the axioms
`propext`, `Classical.choice`, and `Quot.sound`. No result takes a literature result as a
hypothesis: each one the papers cite is stated as a `Prop` and proved. General results of
empirical process theory, such as the delta methods, Le Cam's third lemma, the Donsker theorem
for VC classes, the bootstrap in separable Banach spaces and the existence of Brownian bridges,
come from the package
[lean-empirical-process](https://github.com/kajitetsuya/lean-empirical-process), version 0.1.0,
a Lake dependency. [External/REGISTRY.md](QuantileProcess/External/REGISTRY.md)
lists each literature result with its source and its proof.

## The quantile process in L¹(0,1)

The quantile process √n(Q_n − Q) converges in distribution in L¹(0,1) if and only if Property Q
holds: the quantile function Q is locally absolutely continuous on (0,1) and
∫₀¹ √(u(1−u)) dQ(u) < ∞. The limit is −qB for a Brownian bridge B, the L¹ Bahadur representation
holds, and the bootstrap is consistent. The formalization covers the Hadamard differentiability
of the inverse map into L¹(0,1) (Theorem 2.1) and its lemmas, the limit of the empirical process
in L¹(ℝ), the lower bound used for necessity, the generalized-inverse facts of Appendix A, and
the claims of the introduction: the Bernoulli counterexample, the identity
∫₀¹ |Q_n − Q| = ∫ |F_n − F|, Hoeffding's moment comparisons, and the identities for the Parzen
estimator. Lemma 2.1 and Theorem 2.1 are proved without the paper's assumption that Q is
integrable, for all integrable Borel perturbations.

## The P–P process in L¹[0,1]

The P–P process √n(R_n − R), built from an i.i.d. sample of pairs, converges in distribution in
L¹[0,1] if and only if the P–P curve R is absolutely continuous (Theorems 1–3). The limit is
Gaussian and the bootstrap is consistent. The formalization also covers the Hadamard
differentiability of the composition map (Lemma 1), Lemmas 2 and 3, the claims of the
introduction (including the explicit limit through a tied-down Brownian sheet), and the
two-sample versions of Section 4.

## The integrated quantile process under heavy tails

For an i.i.d. sample with cdf F and quantile function Q, the integrated quantile process
converges in distribution in the uniform norm if and only if E X² < ∞ and Q is continuous on
(0,1). Under the weak condition (W) that makes it well defined in the integral norms, it
converges in L¹(0,1) if and only if E X₋² < ∞ and ∫₀^∞ (1 − F)^{3/2} < ∞, and in the
Alexiewicz norm A(0,1) if and only if E K(X)² < ∞, where
K(x) = ∫₀ˣ (1 − F). Neither integral-norm condition requires a finite mean. The package
proves these exact conditions with the limits identified, the comparison of the tail conditions,
the bootstrap in each norm, the Lorenz process and the Gini coefficient at the √n rate and at
slower rates (including a Pareto example with a stable limit), and efficiency of the empirical
generalized Lorenz curve, the Lorenz curve and the Gini coefficient along bounded tilts.

See the [result map](docs/Results.md) for every result and its declarations. The
[mathematical notes](NOTES.md) explain how the formal statements relate to those in the papers:
formal readings, strengthenings, the literature results, and the results formalized in part.
[NOTATION.md](NOTATION.md) lists the notation shared by the three libraries.

## Layout

| Path | Contents |
| --- | --- |
| [QuantileProcess/Core](QuantileProcess/Core) | Cdfs and quantile functions, empirical processes, the L¹ central limit theorem for pregaussian kernels, functional and conditional delta methods, Le Cam's third lemma, bootstrap tools, efficiency along bounded tilts |
| [QuantileProcess/External](QuantileProcess/External) | Results from the literature, each stated as a `Prop` and proved, and [REGISTRY.md](QuantileProcess/External/REGISTRY.md) |
| [QuantileProcess/QuantileL1](QuantileProcess/QuantileL1) | The quantile process in L¹(0,1) (*Bernoulli*) |
| [QuantileProcess/PPProcess](QuantileProcess/PPProcess) | The P–P process in L¹[0,1] (*Stat*) |
| [QuantileProcess/IntegratedQuantile](QuantileProcess/IntegratedQuantile) | The integrated quantile process (arXiv preprint) |
| [QuantileProcess/Papers](QuantileProcess/Papers) | One entry file per paper: each result with a one-line statement, its declarations and its status |

Statistical objects are functions of the law `μ : Measure ℝ`, with value `0` off their natural
domain. Data are a sequence `x : ℕ → ℝ`, and an empirical object at sample size `n` reads
`x 0, …, x (n-1)`; random samples are i.i.d. sequences `X : ℕ → Ω → ℝ` (`IIDSample μ P X`).

## Build and verify

Install [Lean through elan](https://github.com/leanprover/elan), then run these commands from the
package directory:

```sh
lake exe cache get
lake build
python scripts/verify.py
```

The toolchain is Lean `4.35.0`; mathlib is pinned to commit
`56a005855ea17e0b0958f73ec801ae140b0a1679` in the Lake files, and lean-empirical-process to its
tag `v0.1.0` (commit `8224ecc778542de65a87e1c6b266a4117b445dbf`), which uses the same Lean and
mathlib. `lake build` compiles the part of lean-empirical-process that this package imports. The
verifier checks the file
inventory against [snapshot.json](snapshot.json), the dependency pins, and the
[declaration manifest](declarations.json). It then builds the library and audits the axioms of
every local declaration, including private and unused ones.

Import the root module to use the library:

```lean
import QuantileProcess

#check QuantileProcess.QuantileL1.propertyQ_iff_exists_tendstoInDistribution
#check QuantileProcess.PPProcess.exists_tendstoInDistribution_ppProcN_iff_of_brownianExists
#check QuantileProcess.IntegratedQuantile.uniform_exact
```

## Citation and license

Brendan K. Beare and Tetsuya Kaji, "A Necessary and Sufficient Condition for Convergence in
Distribution of the Quantile Process in L¹(0,1)," *Bernoulli*, forthcoming,
[doi:10.3150/26-BEJ2003](https://doi.org/10.3150/26-BEJ2003). Brendan K. Beare and Tetsuya Kaji
(2026), "Convergence in Distribution of the P–P Process in L¹[0,1]," *Stat* 15, e70177,
[doi:10.1002/sta4.70177](https://doi.org/10.1002/sta4.70177). Brendan K. Beare and Tetsuya Kaji,
"The Integrated Quantile Process under Heavy Tails," arXiv:2612.17959,
[doi:10.48550/arXiv.2612.17959](https://doi.org/10.48550/arXiv.2612.17959). Citation metadata is in
[CITATION.cff](CITATION.cff) and [references.bib](references.bib), which also cite
lean-empirical-process. Version `0.1.0` is released
under [Apache-2.0](LICENSE).
