[Econometrics: records](../README.md) / [`ch07`](README.md)

### Result (7.14 pointwise regression interval)

**Depends on:** Definition (7.13 conventional asymptotic confidence interval), Definition (7.10 estimated variance of a transformation)

**Regime.** Linear regression model, fixed evaluation point x and the asymptotic confidence interval of Section 7.13.

**Delivers.** A pointwise asymptotic 95% interval for the conditional mean.

**Statement.**
Thus an asymptotic 95\% confidence interval for $m(x)$ is

$$
    \left[x^{\prime} \widehat{\beta} \pm 1.96 \sqrt{x^{\prime} \widehat{𝑽} _ {\widehat{\beta}} x}\right] .
$$

**Proof.**
In the linear regression model the conditional expectation of $Y$ given $X=x$ is

$$
    m(x)=𝔼[Y \mid X=x]=x^{\prime} \beta .
$$

In some cases we want to estimate $m(x)$ at a particular point $x$. Notice that this is a linear function of $\beta$. Letting $r(\beta)=x^{\prime} \beta$ and $\theta=r(\beta)$ we see that $\widehat{m}(x)=\widehat{\theta}=x^{\prime} \widehat{\beta}$ and $𝑹=x$ so $s(\widehat{\theta})=\sqrt{x^{\prime} \widehat{𝑽} _ {\widehat{\beta}} x}$.

**Note (addendum).** Mathematical completion: Interpreting $m(x) = x'\beta$ as $𝔼[Y \mid X = x]$ requires the correctly specified linear CEF condition $𝔼[e \mid X] = 0$ a.s. (otherwise $x'\beta$ is the linear projection value), and applying `Theorem 7.12` at a fixed deterministic evaluation vector $x \in ℝ^{k}$ requires $x \ne 0$ (so $𝑹 = x$ has rank ${1}$, `Assumption 7.3`), `Assumption 7.2`, and $x'𝑽 _ {\beta}x \gt 0$ (`Assumption 7.4`, automatic for all $x \ne 0$ when ${\Omega \gt 0}$). Crucially, $ℙ[x'\beta \in [x'\widehat{\beta} \pm z _ {1-\alpha/2}\sqrt{x'\widehat{𝑽} _ {\widehat{\beta}}x}]] \to 1 - \alpha$ holds *pointwise* at a single fixed $x$, not simultaneously across $x \in ℝ^{k}$: by Cauchy–Schwarz on the inner product $(u, v) \mapsto u'\widehat{𝑽} _ {\widehat{\beta}}^{-1}v$, $\sup _ {x \in ℝ^{k} \setminus \lbrace0\rbrace} \vert x'(\widehat{\beta} - \beta)\vert/\sqrt{x'\widehat{𝑽} _ {\widehat{\beta}}x} = \sqrt{(\widehat{\beta} - \beta)'\widehat{𝑽} _ {\widehat{\beta}}^{-1}(\widehat{\beta} - \beta)} = \sqrt{W(\beta)} \xrightarrow{d} \sqrt{\chi _ {k}^{2}}$ (`Theorem 7.13`; Working and Hotelling (1929); Scheffé (1953)), so simultaneous $1 - \alpha$ bands across all $x \in ℝ^{k}$ require replacing $z _ {1-\alpha/2}$ by $\sqrt{\chi _ {k,1-\alpha}^{2}} \gt z _ {1-\alpha/2}$ ($k \ge 2$).

**Note.** The preceding passage identifies the conditional mean as a linear parameter transformation and supplies its standard error. Section 7.14 Regression Intervals. Source passage: Ch_07/Ch_07.md, lines 1001-1005; proof lines 994-1000; manuscript p. 182.

**Note (references).** (1) Scheffé, Henry (1953): “A method for judging all contrasts in the analysis of variance,” *Biometrika*, 40, 87-110. · [DOI 10.1093/biomet/40.1-2.87](https://doi.org/10.1093/biomet/40.1-2.87) (2) Working, Holbrook and Harold Hotelling (1929): “Applications of the theory of error to the interpretation of trends,” *Journal of the American Statistical Association*, 24, 73-85. · [DOI 10.1080/01621459.1929.10506274](https://doi.org/10.1080/01621459.1929.10506274)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/DeltaWaldAndLeverage.lean#L908-L979)
