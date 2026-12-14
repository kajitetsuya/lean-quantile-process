# Notation

One notation serves the three papers. TeX names follow the papers; Lean names are those of this
package. Definitions are total; "junk `0`" means the value off the natural domain. Lean names
marked † are not declarations of the package: the object is expressed inline, as described in
the row.

## Laws, cdfs and quantiles

| Object | TeX | Lean | Notes |
| --- | --- | --- | --- |
| sample | $X_1, X_2, \dots$ iid with law $P$ | `X : ℕ → Ω → ℝ`, `hX : IIDSample μ P X` | law of the data `μ : Measure ℝ`; `P` is the measure on `Ω` |
| two samples | $X_i$ iid $\mu_X$, $Y_j$ iid $\mu_Y$, independent | `TwoSample μX μY P X Y` (Core) | |
| data sequence | $x = (x_1, x_2, \dots)$ | `x : ℕ → ℝ` | empirical objects read `x 0, …, x (n-1)` |
| cdf of the law | $F$ | `cdf μ` | mathlib `ProbabilityTheory.cdf μ` coerced to `ℝ → ℝ` |
| survival function | $\bar F = 1 - F$ | `survival μ` | |
| second variable | $Y$, cdf $G$ | `ν : Measure ℝ`, `cdf ν` | Stat paper (`μX`, `μY` in the P–P files) |
| cdf as a function | $G$ with (cdf axioms) | `G : ℝ → ℝ`, `IsCDF G` | analytic maps act on functions |
| cdf read in $[0,1]$ | $F(x) \in [0,1]$ | `cdfUnit F x : unitInterval` | |
| left quantile | $Q_G(u) = G^{-1}(u) = \inf \lbrace x : G(x) \ge u \rbrace$ | `quantileFn G u` | junk outside $(0,1)$ by `sInf` conventions |
| quantile of the law | $Q = Q_F$ | `quantile μ = quantileFn (cdf μ)` | |
| quantile density | $q = Q'$ | `IsQuantileDensity Q q` † | `q` is a variable with this property, not a function of `μ` |
| endpoints | $\alpha_F, \beta_F$ | `lowerEnd G`, `upperEnd G : EReal` | |
| modified cdf | $\tilde G = G - 1_{[0,\infty)}$ | `modCdf G` | $\tilde G \in L^1(\mathbb R)$ iff finite first moment |
| integrable cdf | $\tilde G \in L^1(\mathbb R)$ ; Bernoulli's $D^1(\mathbb R)$ | `IsIntegrableCDF G` | `IsCDF G` and $Q_G \in L^1(0,1)$ |
| primitives of $G$, $\tilde G$ | $JG(x) = \int_{-\infty}^x G$, $J\tilde G(x) = \int_{-\infty}^x \tilde G$ | `intCdf G x`, `prim G x` | `intCdf G x = prim G x + x₊` |
| generalized Lorenz curve | $GL(u) = \int_0^u Q$ | `intQuantileFn G u`, `genLorenz μ` | integrated quantile; in $C([0,1])$: `intQuantileFnC G`, `genLorenzC μ`; in $L^1(0,1)$: `genLorenzL1` |
| P–P curve | $R = F \circ Q_G$ | `ppCurve μX μY` | density $r = R'$: `deriv (ppCurve μX μY)` † |
| Lorenz curve | $L = GL / GL(1)$ | `lorenz μ = lorenzFn (cdf μ)` | `L = 0` when $GL(1) = 0$; in $L^1(0,1)$: `lorenzL1 μ`; in $C([0,1])$: `lorenzC μ` |
| mean | $\mu = E X$ | `∫ x, x ∂μ`; sample mean `sampleMean x n` | |
| Gini coefficient | $g = 1 - 2 \int_0^1 L$ | `gini μ`; empirical `empGini x n` | |

## Empirical and bootstrap objects

| Object | TeX | Lean |
| --- | --- | --- |
| empirical cdf | $F_n$ | `empCdf x n` |
| empirical quantile | $Q_n$ | `empQuantile x n` |
| order statistics | $X_{k+1:n}$ | `orderStat x n k` (indexed from `0`) |
| empirical generalized Lorenz curve | $GL_n$ | `empIntQuantile x n`; in $C([0,1])$: `empIntQuantileC x n` |
| empirical P–P curve | $R_n = F_n \circ Q_{G,n}$ | `ppPlot x y n` (same sample size), `ppPlot2 x y m n` (two sizes) |
| empirical Lorenz curve | $\hat L_n$ | `empLorenz x n`; in $C([0,1])$: `empLorenzC x n` |
| bootstrap resample | $X_{n,1}^{\ast}, \dots, X_{n,n}^{\ast}$ | `resample x n I`, `I : Fin n → Fin n` uniform |
| multinomial weights | $M_{n,i}$ | `bootWeight I i` (number of `j` with `I j = i`) |
| bootstrap versions | $F_n^{\ast}, Q_n^{\ast}, \dots$ | the empirical objects at `resample x n I` |
| conditional (bootstrap) law | | `bootLaw n T` (uniform law over `I`) |
| bounded-Lipschitz distance | $d_{BL}$ | `dBL` |

## Processes and limits

| Object | TeX | Lean |
| --- | --- | --- |
| empirical process | $\mathbb F_n = \sqrt n (F_n - F)$ | `empProc μ x n`; in $L^1(\mathbb R)$: `empProcL1` |
| quantile process | $\mathbb Q_n = \sqrt n (Q_n - Q)$ | `quantProc μ x n` reserved for this, junk `0` off $(0,1)$; in $L^1(0,1)$: `quantProcL1 μ x n` |
| integrated quantile process | $W_n = \sqrt n (GL_n - GL)$ | `iqProc μ x n`; in $L^1(0,1)$: `iqProcL1 μ x n`; in $C([0,1])$: `iqProcC μ x n` |
| primitive of $W_n$ | $U_n = J_0 W_n$ | `primL1 (iqProcL1 μ x n)` † |
| linear term | $\Lambda_n$, with $W_n = \Lambda_n + R_n$ | `linL1 μ x n` in $L^1(0,1)$, remainder `remainderProc μ x n` |
| index functions of the linear term | $\psi_x(u) = x \wedge Q(u) - E[X \wedge Q(u)]$ | `psiL μ x u`; in $L^1(0,1)$: `psiL1 μ x`; $x \wedge Q(u) - 0 \wedge Q(u)$: `phiL F x u` |
| P–P process | $\mathbb R_n = \sqrt n (R_n - R)$ | `ppProcN μX μY x y n` in $L^1(0,1)$; two samples `ppProc2 x y m n` |
| Lorenz process | $\mathbb L_n = \sqrt n (\hat L_n - L)$ | `lorenzProc μ x n`; in $L^1(0,1)$: `lorenzProcL1 μ x n`; in $C([0,1])$: `lorenzProcC μ x n`; bootstrap `bootLorenzProcL1 x n I` |
| Brownian bridge | $\mathbb B$ | `QuantileL1.IsBrownianBridge B P` (indexed by `ℝ`, continuous paths and tie-down for every outcome); `IntegratedQuantile.IsBrownianBridgeAE B P` (indexed by `[0,1]`, a.s. continuous paths), implied by the former (`IsBrownianBridge.isBrownianBridgeAE`) |
| tied-down Brownian sheet | $\mathbb B_C$ with marginals $\mathbb B_1, \mathbb B_2$ | `External.IsTiedDownSheet C S P`; marginal pair `PPProcess.IsLimitPair` |
| quantile limit | $\mathbb Q_n \rightsquigarrow -q \mathbb B$ | |
| P–P limit | $\mathbb R_n \rightsquigarrow \mathbb B_1 \circ R - r \mathbb B_2$ | |
| covariance kernel | $\kappa(u,v) = \min(u,v) - uv$ | `covKernel u v` (the only use of $\kappa$) |

## Maps and spaces

| Object | TeX | Lean |
| --- | --- | --- |
| inverse map | $\Upsilon : G \mapsto Q_G$ | into $L^1(0,1)$: `QuantileL1.quantMap F G` on the domain `pertDom F`, derivative `derivMap`; into $C([0,1])$ (primitives): `intQuantileFnC G`, derivative `invDeriv F` |
| composition map | $\Phi : (F, G) \mapsto F \circ Q_G$ | † (Lemma 1 of the Stat paper is stated sequentially, `PPProcess.tendsto_lintegral_comp_perturbation`) |
| primitive on $\mathbb R$ | $J$; $J\tilde G$ represents $\tilde G \in A$ | `prim G : C(EReal, ℝ)` ($= J\tilde G$, junk `0` unless `IsIntegrableCDF G`) |
| primitive on $(0,1)$ | $J_0 h(u) = \int_0^u h$ | `primL1 : L¹(0,1) →L[ℝ] C([0,1])` (values in `C0Unit`) |
| uniform law on $(0,1)$ | | `unifP = volume.restrict (Ioo 0 1)` |
| $L^1(0,1)$ | $L^1(0,1)$ | `L1Unit = Lp ℝ 1 unifP` |
| $L^1(\mathbb R)$ | $L^1(\mathbb R)$ (modified cdfs) | `L1Real = Lp ℝ 1 volume` |
| Alexiewicz space on $(0,1)$ | $A(0,1)$ | represented by `C0Unit` through $J_0$ (isometric) |
| Alexiewicz space on $\mathbb R$ | $A$ | represented by `Ce` through $J$ (isometric) |
| primitives vanishing at $-\infty$ | $C_e = \lbrace H \in C(\bar{\mathbb R}) : H(-\infty) = 0 \rbrace$ | `Ce : Submodule ℝ C(EReal, ℝ)` |
| continuous functions vanishing at 0 | $C_0[0,1]$ | `C0Unit : Submodule ℝ C(unitInterval, ℝ)` |
| bounded functions | $\ell^\infty$ | †; not used, since the Stat paper's statements are formalized in separable form in $L^1(0,1)$ |

## Conditions

| Condition | TeX | Lean |
| --- | --- | --- |
| Property Q | (Q): $Q$ locally absolutely continuous and $\int_0^1 \sqrt{u(1-u)} dQ(u) < \infty$ | `PropertyQ μ` |
| P–P condition | (P–P): $R$ absolutely continuous on $[0,1]$ | `AbsolutelyContinuousOnInterval (ppCurve μX μY) 0 1` † |
| integrated-quantile conditions | (W): $E X_- < \infty$ and $\int_0^\infty \bar F^2 < \infty$; (L): $E X_-^2 < \infty$ | `CondW μ`, `LeftSecondMoment μ` |
| right-tail conditions | (R1): $E X_+^{2/3} < \infty$; (R2): $\int_0^\infty \bar F^{3/2} < \infty$; (R3): $E K(X_+)^2 < \infty$; auxiliary (C4): $E X_+^r < \infty$ for every $r \in (0, 2/3)$ | `CondC1 μ`, `CondC2 μ`, `CondC3 μ` for (R1)–(R3); `CondC4 μ` |

## Auxiliary functions and efficiency

| Object | TeX | Lean |
| --- | --- | --- |
| integrated survival | $K(x) = \int_0^x \bar F$ | `intSurvivalFn F x` (at the law: `intSurvivalFn (cdf μ) x`) |
| parameter | $\theta$ | `θ : Measure ℝ → B` |
| estimator | $T_n$ | `T : ∀ n, (Fin n → ℝ) → B` |
| bounded scores | $\mathcal H$: bounded, measurable, $P h = 0$ | `BddScore P h`, sup norm `supNorm h` |
| bounded tilts | $P_{t,h}$, $dP_{t,h} = (1 + t h) dP$ | `tilt μ h t`; local laws $P_{n,h} = P_{n^{-1/2},h}$: `pathLaw μ h n` |
| differentiability along tilts | $(\theta(P_{t,h}) - \theta(P))/t \to \dot\theta h$ as $t \to 0$ | `DiffAlongTilts P θ θdot` |
| regularity, efficiency | $T_n$ regular with limit $\Pi$; efficient | `IsRegular P θ T Π`, `IsEfficient P θ T` (the regular limit is an argument, not a definition) |
| two-sample ratio | $\rho = \lim n/(m(n)+n)$ | `ρ` (hypotheses `hρ`, `hρ1 : ρ < 1`) |
