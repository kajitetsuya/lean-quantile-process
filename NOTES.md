# Mathematical notes

These notes describe how the formal statements relate to the three papers: the *Bernoulli*
paper on the quantile process ([doi:10.3150/26-BEJ2003](https://doi.org/10.3150/26-BEJ2003)),
the *Stat* paper on the P–P process ([doi:10.1002/sta4.70177](https://doi.org/10.1002/sta4.70177)),
and the paper on the integrated quantile process (arXiv:2612.17959). Numbers for the first two
papers refer to the published versions. For the integrated quantile paper, labels in brackets,
such as [thm:uniform], are its LaTeX labels, readable from the paper's TeX source on its arXiv
page under "TeX Source"; the number given with a label's first mention, as in [thm:uniform]
(Theorem 4.3), refers to version 1 of the paper on arXiv. The [result map](docs/Results.md)
lists every result with its declarations.

**Formal readings** spell out how a statement is made precise in Lean. **Strengthenings** record
hypotheses that the formal proofs do not need. **Literature results** explains how the results
that the papers cite from the literature are proved. **Partial results** says what is missing
where a result is formalized in part. **Proofs** records where a formal proof takes a different
route from the paper's.

Every point below is backed by a Lean proof that uses only the standard axioms `propext`,
`Classical.choice`, and `Quot.sound`.

## Formal readings

1. **Laws, not samples.** Statistical objects (cdf, quantile function, endpoints of the support,
   the centring of each process) are total functions of the law `μ : Measure ℝ`, with value `0`
   off their natural domain. Empirical objects are deterministic functions of a data sequence
   `x : ℕ → ℝ` and the sample size `n`; a random sample is an i.i.d. sequence `X : ℕ → Ω → ℝ`
   (`IIDSample μ P X`), and a random empirical object is the deterministic one at
   `x = fun i => X i ω`. Moment, continuity and tail conditions appear only as hypotheses of
   theorems.
2. **Convergence in distribution and tightness** are mathlib's `TendstoInDistribution` and
   `IsTightMeasureSet`, in separable spaces with their Borel σ-algebras: `L¹(0,1)`, `L¹(ℝ)`, and
   closed subspaces of continuous functions with the sup norm.
3. **The Alexiewicz spaces through primitives.** The space `A(0,1)` is represented isometrically
   by the primitives `J₀h(u) = ∫₀ᵘ h` in the continuous functions on `[0,1]` that vanish at `0`,
   and the space `A` on the line by the primitives that vanish at `−∞`, in the continuous
   functions on the extended reals. Convergence in an Alexiewicz norm is convergence of the
   primitives in the sup norm.
4. **A Brownian bridge given or constructed.** The proofs of the main theorems of the
   *Bernoulli* and *Stat* papers use a Brownian bridge. The statements whose limits are written
   through a bridge take the bridge as an argument. The statements that match the papers' form,
   with no bridge given (`quantileTheorem_of_brownianExists`,
   `propertyQ_of_tendstoInDistribution_of_brownianExists`,
   `exists_tendstoInDistribution_ppProcN_iff_of_brownianExists`), construct it from the existence
   of Brownian motion (`BrownianExists`, proved as `brownianExists`).
5. **The P–P process in `L¹(0,1)`.** The P–P plot is the composition `F_n ∘ Q_n` with its
   endpoint limits, so the P–P process is an element of `L¹(0,1)`, which is `L¹[0,1]` as a space
   of classes.
6. **Right-tail conditions of the integrated quantile paper.** The conditions (R1) `E X₊^{2/3} < ∞`,
   (R2) `∫₀^∞ (1 − F)^{3/2} < ∞` and (R3) `E K(X₊)² < ∞` are `CondC1`, `CondC2` and `CondC3`
   in Lean. `CondC4`, finiteness of `E X₊^r` for every `r ∈ (0, 2/3)`, is an auxiliary condition
   that the paper uses in [prop:conditions] (Proposition 3.3) without a name.
7. **The uniform norm.** The integrated quantile process in the uniform norm is stated in the
   continuous functions on `[0,1]`. Every path vanishes at `0` and the subspace of functions
   vanishing at `0` is closed, so tightness and convergence in distribution there are the same
   as in `C₀([0,1])` (`uniform_exact`, for [thm:uniform]).
8. **Efficiency along bounded tilts.** For a bounded score `h` (`P h = 0`), the tilt is
   `P_{t,h} = (1 + t h) P` (`tilt`), a probability law for `|t| ‖h‖_∞ < 1`. A parameter `θ` is
   differentiable along bounded tilts (`DiffAlongTilts`) when `(θ(P_{t,h}) − θ(P))/t → θ̇ h` as
   `t → 0` through nonzero reals, with `θ̇` linear and bounded in `‖h‖_{P,2}`, as in Section 7 of
   the integrated quantile paper. Regularity and efficiency (`IsRegular`, `IsEfficient`) are along
   the local laws `P_{n,h} = P_{n^{−1/2},h}` (`pathLaw`); the derivative gives
   `√n (θ(P_{n,h}) − θ(P)) → θ̇ h` (`DiffAlongTilts.tendsto_pathLaw`).
9. **The Gini influence function.** The Gini limits are stated with the influence function
   `giniInfl`, defined for every law with a finite nonzero mean. For `X ≥ 0` it is the
   `γ(x) = ((1 − g)(x + μ) − 2K(x))/μ` of [cor:gini] (Corollary 6.3) (`giniInfl_eq_of_nonneg`).
10. **Uniform Hadamard differentiability** of the inverse map, [thm:inverse] (Theorem 4.2), at
   moving base points along `t_n ↓ 0`, is `uniformHadamardDiffAt_inverse`.

## Strengthenings

1. **The inverse map without an integrable quantile function.** Lemma 2.1 and Theorem 2.1 of the
   *Bernoulli* paper assume that `Q` is integrable, and Theorem 2.1 also that each perturbed cdf
   has an integrable quantile function. Neither is needed
   (`integrableOn_comp_quantileFn_mul_density`, `tendsto_lintegral_quantile_perturbation`). The
   perturbations are integrable Borel functions rather than integrable càdlàg functions.
2. **Lemma 3.4 of the *Bernoulli* paper at every pair of levels.** The paper states the lower
   bound for continuity points `a < b` of `Q`. The Lean statement holds for all `0 ≤ a ≤ b ≤ 1`,
   with `E ∫ 1(a < F < b) |B∘F|` on the left; at continuity points the two left sides agree by
   Lemma A.2 (`lintegral_bridge_le_liminf`).
3. **No sign condition in the Lorenz results.** The paper's section on the Lorenz process
   assumes `X ≥ 0`. The joint limit of `(√n (GL_n − GL), √n (X̄_n − E X))` in `L¹(0,1) × ℝ`, its
   representation as `(−Z ∘ Q, −Z(∞))`, and the Lorenz limit as its image under
   `(w, v) ↦ (w − vL)/E X` hold under `E X² < ∞` and `E X ≠ 0` with no sign condition
   (`lorenz_joint_l1`, `lorenz_joint_l1_image`, `lorenz_joint_l1_rep`). The same is true of the
   Lorenz limit in `L¹(0,1)` (`lorenz_limit_l1`), its covariance kernel, the bootstrap
   (`lorenz_bootstrap_l1`, `lorenz_bootstrap_alex`, `lorenz_bootstrap_uniform`), the Gini
   coefficient (`gini_limit` and its expansion, `gini_deriv`, `gini_regular_efficient`),
   and efficiency for the Lorenz curve. Nonnegativity is used only where the
   equivalences of [thm:lorenz] (Theorem 6.1) run from tightness back to `E X² < ∞`, and for
   the positivity of the Gini functional in `gini_not_regular`.
4. **Slower rates.** The negative result for the Lorenz process at slower rates in the uniform
   norm (`lorenzSlow_not_unifAsympTight`) needs only `E X₋² < ∞` and `E X ≠ 0`; it uses neither
   `E X² = ∞` nor `r_n → ∞`.
5. **Necessity in the uniform norm from tightness alone.** In the exact condition in the uniform
   norm ([thm:uniform]; `uniform_exact`) the Donsker theorem is used only for sufficiency;
   tightness in the uniform norm gives `E X² < ∞` and continuity of `Q` directly
   (`quantile_necessity`).

## Literature results

Each result that the papers cite from the literature is stated as a `Prop` in
`QuantileProcess/External` and proved, so no theorem takes it as a hypothesis;
[REGISTRY.md](QuantileProcess/External/REGISTRY.md) lists its source, locator and proof.

1. **Imported from lean-empirical-process.** General results of empirical process theory come
   from the package [lean-empirical-process](https://github.com/kajitetsuya/lean-empirical-process),
   version 0.1.0, a Lake dependency:
   - the existence of Brownian motion (Karatzas and Shreve 1991, Corollary 2.2.11), which yields
     the Brownian bridges in the main theorems of the *Bernoulli* and *Stat* papers, and of a
     tied-down Brownian sheet with a given copula (Gänssler and Stute 1987, p. 52), for the
     explicit form of the P–P limit in the introduction of the *Stat* paper;
   - the asymptotic equicontinuity of the empirical process over a VC-subgraph class with
     square-integrable envelope (van der Vaart and Wellner 2023, Theorem 2.6.8 with Corollary
     2.3.12). It gives the Donsker theorem for the primitive of the empirical process in the sup
     norm (`DonskerVCContinuous`), which the uniform-norm and Alexiewicz-norm results of the
     integrated quantile paper use, applied to the piecewise-linear index functions, a
     VC-subgraph class (van de Geer 2006, Section 4.4);
   - the bootstrap central limit theorem in a separable Banach space (Giné and Zinn 1990, Remark
     2.5 and Theorem 2.4; [lem:banach-bootstrap], Lemma 5.1), for the bootstrap in each norm;
   - the functional and conditional delta methods (van der Vaart and Wellner 2023, Theorems
     3.10.4 and 3.10.13) and Le Cam's third lemma (Theorem 3.11.7).
2. **Proved in this package.** The central limit theorem in `L¹` for pregaussian kernels, the
   Donsker theorem in the Kolmogorov–Smirnov form with explicit constants, the functional delta
   method tangentially to a subset, and Hoeffding's moment comparisons. Lemma 3.3 of the
   *Bernoulli* paper, which cites del Barrio, Giné and Matrán (1999), Theorems 2.1(b) and 2.4(a),
   is proved in the form Theorem 3.2 uses (`l1DistTightNecessity`, `l1DistSecondMoment`):
   stochastic boundedness of `√n ‖F_n − F‖₁` forces `∫ √(F(1−F)) < ∞`, and under that condition
   the second moment of `√n ‖F_n − F‖₁` converges to a finite limit. The first proof differs from
   the source: a Paley–Zygmund bound on truncations to bounded intervals replaces
   Montgomery-Smith's Lévy-type inequality and Hoffmann-Jørgensen's inequality (what is not
   formalized is listed under Partial results).

## Partial results

1. **The Parzen estimator** (*Bernoulli*, display (4)). Both identities (4) and their
   consequence for `√n(Q̌_n − Q)` when `Q ∈ L²(0,1)` are proved. The paper's further remark,
   stated without proof, that `√n ∫₀¹ (Q̌_n − Q)` does not converge in distribution when
   `Q ∉ L²(0,1)`, is not formalized.
2. **Lemma 3.3 of the *Bernoulli* paper.** Part (i) is proved in the direction that stochastic
   boundedness of `√n ‖F_n − F‖₁` forces (1), and part (ii) as convergence of the second moment
   to a finite limit (`l1DistTightNecessity`, `l1DistSecondMoment`). The converse in (i) and the
   identification of the limit in (ii) as `E(∫ |B∘F|)²` are not formalized; Theorem 3.2 does not
   use them.

## Proofs

1. **Sufficiency and the bootstrap for the P–P process** (*Stat*, Theorem 2). The paper uses the
   bivariate Donsker theorem and three delta methods in `ℓ^∞`. The formal proof uses a linear
   representation `√n(R_n − R) = n^{−1/2} Σ ψ(X_i, Y_i) + o_P(1)`, the central limit theorem in
   `L¹` for pregaussian variables, and Slutsky's lemma; the bootstrap follows from the same
   representation and a coupling bound for the bounded-Lipschitz distance. The distributional
   identity (6) of the paper's proof is therefore not needed.
2. **Necessity for the quantile process** (*Bernoulli*, Theorem 3.2). The last step replaces the
   paper's ε-δ argument by a comparison of measures: the two sides of (48) are finite measures,
   and comparison on open intervals shows that `dQ` is absolutely continuous on `(0,1)`.
3. **Lemma 3.4 of the *Bernoulli* paper** is proved from a lower bound by a bounded Lipschitz
   functional of the empirical process in `L¹(ℝ)`, and needs neither continuity of `Q` at `a` and
   `b` nor the uniform integrability of Lemma 3.3(ii).
4. **The inverse map into `L¹(0,1)`** is centred at `F`, which replaces the paper's
   modification (5) of cdfs; both give the same differences `G − F` and `G⁻¹ − Q`.
5. **Efficiency** (integrated quantile paper, Section 7). The paper's proofs cite the conditional
   delta method (van der Vaart and Wellner 2023, Theorems 3.10.11 and 3.10.13) and the efficiency
   theory of van der Vaart (1991a). The formal proofs take neither as a hypothesis. The derivatives
   along tilts come from the exact remainder `(t²/2) ∫ H_h²` in `L¹(0,1)`
   (`wIntegral_norm_genLorenzL1_tilt_sub`) and from the Hadamard differentiability of the inverse
   map in the uniform norm (`hadamardDiffAt_inverse`), first for `t ↓ 0` and then for `t → 0` by the
   symmetry `h ↦ −h` (`tendsto_tiltPaths_of_pos`). Regularity follows from Le Cam's third lemma, and
   the convolution representation (`convolution_banach`) and efficiency are proved with no
   literature hypothesis. The statements are those of the paper, or more general ones that contain
   them.
