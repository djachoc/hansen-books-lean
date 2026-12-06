[Econometrics: records](../README.md) / [`ch05`](README.md)

### Result (5.4 joint normality implies a normal linear CEF)

**Depends on:** Theorem 5.2, Theorem 5.3

**Regime.** Jointly normal outcome and regressors, best linear predictor with intercept.

**Delivers.** Linear conditional mean with an independent normal error of constant variance.

**Statement.**
We have shown that when $(Y, X)$ are jointly normally distributed they satisfy a normal linear CEF

$$
    Y=X^{\prime} \beta+\alpha+e
$$

where

$$
    e \sim \mathrm{\nobreakspace N}\left(0, \sigma^{2}\right)
$$

is independent of $X$.
This result can also be deduced from Theorem 5.3.7.

**Proof.**
Suppose the variables ( $Y, X$ ) are jointly normally distributed. Consider the best linear predictor of $Y$ given $X$

$$
    Y=X^{\prime} \beta+\alpha+e .
$$

By the properties of the best linear predictor, $𝔼[X e]=0$ and $𝔼[e]=0$, so $X$ and $e$ are uncorrelated. Since $(e, X)$ is an affine transformation of the normal vector $(Y, X)$ it follows that $(e, X)$ is jointly normal (Theorem 5.2). Since $(e, X)$ is jointly normal and uncorrelated they are independent (Theorem 5.3). Independence implies that

$$
    𝔼[e \mid X]=𝔼[e]=0
$$

and

$$
    𝔼\left[e^{2} \mid X\right]=𝔼\left[e^{2}\right]=\sigma^{2}
$$

which are properties of a homoskedastic linear CEF.

**Note (printed slip).** The closing sentence prints “This result can also be deduced from Theorem 5.3.7.” Read Theorem 5.3.8: item 8 of Theorem 5.3 gives the conditional distribution of $Y$ given $X$, while item 7 is the student t ratio.

**Note (addendum).** Mathematical completion: Assume $(Y, X')' \in ℝ \times ℝ^{d}$ is jointly multivariate normal. Uniqueness of the best linear predictor slope $\beta = \Sigma _ {XX}^{-1}\Sigma _ {XY}$ (and direct application of item 8 of `Theorem 5.3`) holds when $\Sigma _ {XX} = \mathop{\mathrm{var}}\nolimits[X] \gt 0$, with $\alpha = \mu _ {Y} - \mu _ {X}'\beta$ and $\sigma^{2} = \Sigma _ {YY} - \Sigma _ {YX}\Sigma _ {XX}^{-1}\Sigma _ {XY} \ge 0$ (even if $\Sigma _ {XX} \ge 0$ is singular, setting $\beta = \Sigma _ {XX}^{-}\Sigma _ {XY}$ via the Moore–Penrose generalized inverse still satisfies $\Sigma _ {XX}\beta = \Sigma _ {XY}$ since $\Sigma _ {XY} \in \mathop{\mathrm{col}}\nolimits(\Sigma _ {XX})$, preserving $\mathop{\mathrm{cov}}\nolimits(X, e) = 0$). Explicitly, $(e, X')' = (-\alpha, 𝟎')' + \bigl[\substack{1\cr 𝟎}\mkern4mu \substack{-\beta'\cr 𝑰 _ {d}}\bigr] (Y, X')'$ is an affine transformation of $(Y, X')'$, so `Theorem 5.2` yields joint normality of $(e, X)$ with $e \sim \mathrm{N}(0, \sigma^{2})$, and item 2 of `Theorem 5.3` gives $e \perp X$. Joint normality of $(Y, X)$ cannot be relaxed to marginal normality of $X$: if $X \sim \mathrm{N}(0, 1)$ and $Y = X^{2}$, the BLP has $\beta = 0$, $\alpha = 1$, and $e = X^{2} - 1$, which is uncorrelated with $X$ yet non-normal and satisfies $𝔼[e \mid X] = X^{2} - 1 \ne 0$.

**Note.** The preceding projection argument derives independence and the two conditional moments. Section 5.4 Joint Normality and Linear Regression. Source passage: Ch_05/Ch_05.md, lines 154-167; proof lines 134-152; manuscript p. 142.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch05/NormalDistributionsAndMLE.lean#L458-L531)
