[Econometrics: records](../README.md) / [`ch10`](README.md)

### Result (10.10 conditional moments of a bootstrap draw)

**Depends on:** Definition (10.10 bootstrap probability and expectation)

**Regime.** Condition on the observed sample, one draw from its empirical distribution, scalar observations for higher moments.

**Delivers.** Conditional mean, covariance, integer moments and cumulants equal their empirical counterparts.

**Statement.**
To summarize, the conditional distribution of $Y^{\ast}$, given $F _ {n}$, is the discrete distribution on $\left\lbrace Y _ {1}, \ldots, Y _ {n}\right\rbrace$ with mean $\bar{Y}$ and covariance matrix $\widehat{\Sigma}$.

We can extend this analysis to any integer moment $r$. Assume $Y$ is scalar. The $r^{t h}$ moment of $Y^{\ast}$ is

$$
    \mu _ {r}^{\ast \prime}=𝔼^{\ast}\left[Y^{\ast r}\right]=\sum _ {i=1}^{n} Y _ {i}^{r} ℙ^{\ast}\left[Y^{\ast}=Y _ {i}\right]=\frac{1}{n} \sum _ {i=1}^{n} Y _ {i}^{r}=\widehat{\mu} _ {r}^{\prime},
$$

the $r^{t h}$ sample moment. The $r^{t h}$ central moment of $Y^{\ast}$ is

$$
    \mu _ {r}^{\ast}=𝔼^{\ast}\left[\left(Y^{\ast}-\bar{Y}\right)^{r}\right]=\frac{1}{n} \sum _ {i=1}^{n}\left(Y _ {i}-\bar{Y}\right)^{r}=\widehat{\mu} _ {r},
$$

the $r^{t h}$ central sample moment. Similarly, the $r^{t h}$ cumulant of $Y^{\ast}$ is $\kappa _ {r}^{\ast}=\widehat{\kappa} _ {r}$, the $r^{t h}$ sample cumulant.

**Proof.**
The (conditional) mean and variance of $Y^{\ast}$ are calculated from the EDF, and equal the sample mean and variance of the data. The mean is

$$
    𝔼^{\ast}\left[Y^{\ast}\right]=\sum _ {i=1}^{n} Y _ {i} ℙ^{\ast}\left[Y^{\ast}=Y _ {i}\right]=\sum _ {i=1}^{n} Y _ {i} \frac{1}{n}=\bar{Y} \qquad (10.10)
$$

and the variance is

$$
    \begin{aligned}
    \mathop{\mathrm{var}}\nolimits^{\ast}\left[Y^{\ast}\right] & =𝔼^{\ast}\left[Y^{\ast} Y^{\ast \prime}\right]-\left(𝔼^{\ast}\left[Y^{\ast}\right]\right)\left(𝔼^{\ast}\left[Y^{\ast}\right]\right)^{\prime} \cr
    & =\sum _ {i=1}^{n} Y _ {i} Y _ {i}^{\prime} ℙ^{\ast}\left[Y^{\ast}=Y _ {i}\right]-\bar{Y} \bar{Y}^{\prime} \cr
    & =\sum _ {i=1}^{n} Y _ {i} Y _ {i}^{\prime} \frac{1}{n}-\bar{Y} \bar{Y}^{\prime} \cr
    & =\widehat{\Sigma}. \qquad (10.11)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion (valid proof of `Result (10.10 conditional moments of a bootstrap draw)`): For any fixed finite sample $(Y _ 1(\omega), \dots, Y _ n(\omega)) \in (ℝ^m)^n$, $Y^\ast$ takes at most $n$ finite values, so all conditional moments $𝔼^\ast[\Vert Y^\ast\Vert^r] = \frac{1}{n}\sum _ {i=1}^n \Vert Y _ i\Vert^r \lt \infty$ ($r \gt 0$) exist deterministically on $\Omega$ without any moment assumptions on the population law $F$ of $Y _ i$! In particular, $𝔼^\ast[Y^\ast] = \frac{1}{n}\sum _ {i=1}^n Y _ i = \bar{Y}$ and $\mathop{\mathrm{var}}\nolimits^\ast[Y^\ast] = 𝔼^\ast[(Y^\ast - 𝔼^\ast[Y^\ast])(Y^\ast - 𝔼^\ast[Y^\ast])'] = \frac{1}{n}\sum _ {i=1}^n (Y _ i - \bar{Y})(Y _ i - \bar{Y})' = \widehat{\Sigma}$ (with divisor $n$, not the unbiased divisor $n - 1$, so for i.i.d. $Y _ i$ with $\mathop{\mathrm{var}}\nolimits(Y _ i) = \Sigma \lt \infty$, $𝔼[\mathop{\mathrm{var}}\nolimits^\ast[Y^\ast]] = \frac{n-1}{n}\Sigma$).

**Note.** The argument is in the running text on working-copy lines 462–477. Section 10.10 The Distribution of the Bootstrap Observations. Source passage: Ch_10/Ch_10.md, lines 479-479, 481-493; proof lines 462-477; manuscript p. 270.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/BootstrapConvergence.lean#L287-L368)
