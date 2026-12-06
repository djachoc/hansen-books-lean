[Econometrics: records](../README.md) / [`ch10`](README.md)

### Result (10.29 wild bootstrap mean and variance)

**Depends on:** Definition (10.29 wild bootstrap)

**Regime.** Fixed regressors, independent wild multipliers with mean zero and unit variance.

**Delivers.** Correct first two conditional moments and the White covariance estimator.

**Statement.**
Thus the wild bootstrap replicates the appropriate first and second moments of the distribution.

**Proof.**
This algorithm generates bootstrap errors $e _ {i}^{\ast}$ which are conditionally mean zero. Thus the bootstrap pairs $\left(Y _ {i}^{\ast}, X _ {i}\right)$ satisfy a linear regression with the "true" coefficient of $\widehat{\beta}$. The conditional variance of the wild bootstrap errors $e _ {i}^{\ast}$ are $𝔼^{\ast}\left[e _ {i}^{\ast 2} \mid X _ {i}\right]=\hat{e} _ {i}^{2}$. This means that the conditional variance of the bootstrap estimator $\widehat{\beta}^{\ast}$ is

$$
    𝔼^{\ast}\left[\left(\widehat{\beta}^{\ast}-\widehat{\beta}\right)\left(\widehat{\beta}^{\ast}-\widehat{\beta}\right)^{\prime} \mid 𝑿\right]=\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \mkern0mu \widehat{e} _ {i}^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1}
$$

which is the White estimator of the variance of $\widehat{\beta}$.

**Note (addendum).** Mathematical completion (valid proof of `Result (10.29 wild bootstrap mean and variance)`): Assuming $𝑿'𝑿 \gt 0$ on the observed sample and $\xi _ 1^\ast, \dots, \xi _ n^\ast$ conditionally independent given $𝒳 _ n$ with $𝔼^\ast[\xi _ i^\ast] = 0$ and $𝔼^\ast[\xi _ i^{\ast2}] = 1$, we have $𝔼^\ast[e _ i^\ast \mid 𝒳 _ n] = \widehat{e} _ i 𝔼^\ast[\xi _ i^\ast] = 0$, $𝔼^\ast[e _ i^{\ast2} \mid 𝒳 _ n] = \widehat{e} _ i^2 𝔼^\ast[\xi _ i^{\ast2}] = \widehat{e} _ i^2$, and $𝔼^\ast[e _ i^\ast e _ j^\ast \mid 𝒳 _ n] = \widehat{e} _ i \widehat{e} _ j 𝔼^\ast[\xi _ i^\ast]𝔼^\ast[\xi _ j^\ast] = 0$ for $i \neq j$ (noting that conditioning is on the full sample $𝒳 _ n = (𝒀, 𝑿)$, not merely $𝑿$, because $\widehat{\beta}$ and $\widehat{e} _ i$ are functions of $𝒀$ as well as $𝑿$!). Hence $\widehat{\beta}^\ast - \widehat{\beta} = (𝑿'𝑿)^{-1}\sum _ {i=1}^n X _ i \widehat{e} _ i \xi _ i^\ast$ has $𝔼^\ast[\widehat{\beta}^\ast - \widehat{\beta} \mid 𝒳 _ n] = 0$ and $𝔼^\ast[(\widehat{\beta}^\ast - \widehat{\beta})(\widehat{\beta}^\ast - \widehat{\beta})' \mid 𝒳 _ n] = (𝑿'𝑿)^{-1}\negthinspace\left(\sum _ {i=1}^n X _ i X _ i' \mkern0mu \widehat{e} _ i^2\right)\negthinspace(𝑿'𝑿)^{-1} = \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC0}}$; moreover under `Assumption 7.2` since $n^{-1/2}\max _ {i \le n}\Vert X _ i\widehat{e} _ i\Vert \xrightarrow{p} 0$ (`Theorem 6.15`) and $𝔼[\xi _ 1^{\ast2}] = 1$, Lindeberg's CLT (`Theorem 6.4`) applied conditionally along subsequences gives $\sqrt{n}(\widehat{\beta}^\ast - \widehat{\beta}) \xrightarrow{d^\ast} \mathrm{N}(0, 𝑽 _ \beta)$ and $T^\ast \xrightarrow{d^\ast} \mathrm{N}(0, 1)$ under `Assumption 7.4`.

**Note.** The argument is in the running text on working-copy lines 1552–1558. Section 10.29 Wild Bootstrap. Source passage: Ch_10/Ch_10.md, lines 1559-1559; proof lines 1552-1558; manuscript p. 296.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/BootstrapTestsAndRegression.lean#L156-L214). Also: [`result_10_29_wild_bootstrap_mean_variance_of_uncorrelated`](../../../lean/Hansen_METRICS/Ch10/BootstrapTestsAndRegression.lean#L216-L271)
