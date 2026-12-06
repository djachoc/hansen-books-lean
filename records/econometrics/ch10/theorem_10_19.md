[Econometrics: records](../README.md) / [`ch10`](README.md)

### Theorem 10.19

**Depends on:** Definition (10.28 trimmed bootstrap regression variance), Theorem 10.11, Theorem 10.12, Assumption 7.2, Assumption 7.3

**Regime.** i.i.d. regression and trimmed variance; inherited: Assumptions 7.2 and 7.3.

**Delivers.** Consistency of the trimmed covariance estimator for the transformed regression parameter.

**Statement.**
**Theorem 10.19** Under Assumption 7.2 and 7.3, as $n \rightarrow \infty, \widehat{𝑽} _ {\theta}^{\text {boot, } \tau} \xrightarrow[p^{\ast}]{ } 𝑽 _ {\theta}$.

**Proof.**
By an application of Theorems 10.11 and 10.12, we find that this estimator $\widehat{𝑽} _ {\theta}^{\text {boot }}$ is consistent for the asymptotic variance.

**Note (printed slip).** The sentence before the theorem prints “this estimator $\widehat{𝑽} _ {\theta}^{\text{boot}}$ is consistent”, without $\tau$. It refers to the trimmed estimator $\widehat{𝑽} _ {\theta}^{\text{boot},\tau}$ of the theorem.

**Note (addendum).** Mathematical completion (valid proof of `Theorem 10.19`): To deduce `Theorem 10.19` rigorously from `Theorem 10.11` and `Theorem 10.12`, embed OLS and $\widehat{\theta} = r(\widehat{\beta})$ into the smooth function model of `Theorem 10.7`: stack $h(Y _ i, X _ i) = (\mathop{\mathrm{vec}}\nolimits(X _ i X _ i')', (X _ i Y _ i)')' \in ℝ^{k^2 + k}$; under `Assumption 7.2` ($𝔼[Y^4] \lt \infty$, $𝔼[\Vert X\Vert^4] \lt \infty$, $𝑸 _ {XX} = 𝔼[XX'] \gt 0$), we have $𝔼[\Vert h(Y _ 1, X _ 1)\Vert^2] = 𝔼[\Vert X _ 1\Vert^4 + \Vert X _ 1\Vert^2 Y _ 1^2] \le \frac{3}{2}𝔼[\Vert X _ 1\Vert^4] + \frac{1}{2}𝔼[Y _ 1^4] \lt \infty$! On the open set $U _ Q = \lbrace(\mathop{\mathrm{vec}}\nolimits(𝑨)', 𝒃')' \in ℝ^{k^2 + k} : \frac{1}{2}(𝑨 + 𝑨') \gt 0\rbrace$ containing $\mu = (\mathop{\mathrm{vec}}\nolimits(𝑸 _ {XX})', 𝔼[XY]')'$, the map $\beta(𝑨, 𝒃) = [\frac{1}{2}(𝑨 + 𝑨')]^{-1}𝒃$ is $C^\infty$ by Cramer's rule, so assuming $r$ is $C^1$ on an open neighborhood of the true $\beta$ (`Assumption 7.3`), the composite function $g = r \circ \beta$ is $C^1$ on an open neighborhood $U \subset U _ Q$ of $\mu$ with $\widehat{\theta} = g(\bar{h} _ n)$ and $\widehat{\theta}^\ast = g(\bar{h} _ n^\ast)$ (defining $Z _ n^\ast = 0$ on $\lbrace\bar{h} _ n^\ast \notin U _ Q\rbrace$, which lies inside $\lbrace\Vert\bar{h} _ n^\ast - \bar{h} _ n\Vert \gt \eta\rbrace$ for small ${\eta \gt 0}$ on $\lbrace\lambda _ {\min}(n^{-1}𝑿'𝑿) \ge \frac{1}{2}\lambda _ {\min}(𝑸 _ {XX})\rbrace$). Provided the trimming sequence satisfies $\tau _ n \to \infty$ and $\tau _ n = O(\exp(c n^{1/2}))$ (as repaired in `Theorem 10.12`), `Theorem 10.12` yields $\mathop{\mathrm{var}}\nolimits^\ast[Z _ n^{\ast\ast}] \xrightarrow{p^\ast} 𝑽 _ \theta$ as $n \to \infty$, and for the $B$-draw estimator $\widehat{𝑽} _ \theta^{\mathrm{boot},\tau}$ in `Definition (10.28 trimmed bootstrap regression variance)` with $B = B _ n$ satisfying $\tau _ n^4 / B _ n \to 0$ (e.g. $\tau _ n = c _ 0 n^\kappa$ and $B _ n n^{-4\kappa} \to \infty$, or iterated $\lim _ {n \to \infty}\mathop{\mathrm{plim}}\nolimits _ {B \to \infty}$), conditional Chebyshev as in `Theorem 10.11` gives $\widehat{𝑽} _ \theta^{\mathrm{boot},\tau} - \mathop{\mathrm{var}}\nolimits^\ast[Z _ n^{\ast\ast}] \xrightarrow{p^\ast} 0$ and hence $\widehat{𝑽} _ \theta^{\mathrm{boot},\tau} \xrightarrow{p^\ast} 𝑽 _ \theta$.

**Note.** The argument is in the running text on working-copy line 1529. Section 10.28 Bootstrap Regression Asymptotic Theory. Source passage: Ch_10/Ch_10.md, lines 1531-1531; proof lines 1529-1529; manuscript p. 295.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/TrimmedRegressionBootstrap.lean#L84-L131). Also: [`theorem_10_19_ideal`](../../../lean/Hansen_METRICS/Ch10/TrimmedRegressionBootstrap.lean#L133-L181)
