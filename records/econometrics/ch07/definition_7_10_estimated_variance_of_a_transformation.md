[Econometrics: records](../README.md) / [`ch07`](README.md)

### Definition (7.10 estimated variance of a transformation)

**Depends on:** Definition (7.10 asymptotic covariance matrix estimator), Definition (7.8 exact and asymptotic covariance notation)

**Statement.**
Theorem 7.10 shows that $\widehat{𝑽} _ {\theta}$ is consistent for $𝑽 _ {\theta}$ and thus may be used for asymptotic inference. In practice we may set

$$
    \widehat{𝑽} _ {\widehat{\theta}}=\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\widehat{\beta}} \widehat{𝑹}=n^{-1} \widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta} \widehat{𝑹} \qquad (7.30)
$$

as an estimator of the variance of $\widehat{\theta}$.

**Note (addendum).** Mathematical completion: Under `Assumptions 7.2` and `7.3`, $n\widehat{𝑽} _ {\widehat{\theta}} = \widehat{𝑽} _ {\theta} \xrightarrow{p} 𝑽 _ {\theta}$ (`Theorem 7.10`), so $\widehat{𝑽} _ {\widehat{\theta}} = O _ {p}(n^{-1})$ estimates $n^{-1}𝑽 _ {\theta}$, the covariance of the first-order normal approximation to $\widehat{\theta}$, even when the exact finite-sample variance $\mathop{\mathrm{var}}\nolimits[\widehat{\theta}]$ does not exist (as occurs for nonlinear ratios $\widehat{\theta} = \widehat{\beta} _ {j}/\widehat{\beta} _ {\ell}$ under continuous regressors/errors where the denominator density is positive at ${0}$ so $𝔼[\widehat{\theta}^{2}] = \infty$).

**Note.** Section 7.10 Functions of Parameters. Source passage: Ch_07/Ch_07.md, lines 753-759; manuscript p. 177.
