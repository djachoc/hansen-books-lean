[Econometrics: records](../README.md) / [`exercises_ch15`](README.md)

### Exercise 15.11

**Depends on:** Definition (15.9 VAR least squares estimator), Definition (15.18 orthogonalized shocks and Cholesky recursive structure), Definition (15.20 orthogonalized impulse response estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 15.11** Let $\widehat{e} _ {t}$ be the least squares residuals from an estimated VAR, $\widehat{\Sigma}$ be the residual covariance matrix, and $\widehat{𝑩}=\mathop{\mathrm{chol}}\nolimits(\widehat{\Sigma})$. Show that $\widehat{𝑩}$ can be calculated by recursive least squares using the residuals.

**Referenced equations:**

$$
    \widehat{\Sigma}=\frac{1}{n} \sum _ {t=1}^{n} \widehat{e} _ {t} \widehat{e} _ {t}^{\prime} . \qquad (15.8)
$$

$$
    𝑩=\mathop{\mathrm{chol}}\nolimits(\Sigma) . \qquad (15.16)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\widehat{\Sigma} = \frac{1}{n}\sum _ {t=1}^n \widehat{e} _ t \widehat{e} _ t^{\prime} \gt 0$ is strictly positive definite (requiring $n \ge m(p + 1) + 1$ and linearly independent residual components) so $\widehat{𝑩} = \mathop{\mathrm{chol}}\nolimits(\widehat{\Sigma})$ is uniquely defined with strictly positive diagonal entries (`Definition (A.16 Cholesky decomposition)`), and evaluate residual variances in the recursive regressions with the ${1}/n$ divisor matching (15.8).

**Note.** Section 15.32 Exercises. Source passage: Ch_15/Ch_15.md, lines 1311-1311; manuscript p. 546.
