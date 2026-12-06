[Econometrics: records](../README.md) / [`exercises_ch12`](README.md)

### Exercise 12.17

**Depends on:** Definition (12.12 two-stage least squares estimator), Definition (12.12 projection-matrix and fitted-value representations of 2SLS)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.17** Take the model $Y=X^{\prime} \beta+e$ with $𝔼[Z e]=0$ and consider the two-stage least squares estimator. The first-stage estimate is least squares of $X$ on $Z$ with least squares fitted values $\widehat{X}$. The second-stage is least squares of $Y$ on $\widehat{X}$ with coefficient estimator $\widehat{\beta}$ and least squares residuals $\widehat{e} _ {i}=$ $Y _ {i}-\widehat{X} _ {i} \widehat{\beta}$. Consider $\widehat{\sigma}^{2}=\frac{1}{n} \sum _ {i=1}^{n} \widehat{e} _ {i}^{2}$ as an estimator for $\sigma^{2}=𝔼\left[e _ {i}^{2}\right]$. Is this appropriate? If not, propose an alternative estimator.

**Note (printed slip).** The second-stage residual definition prints $\widehat{e} _ i = Y _ i - \widehat{X} _ i \widehat{\beta}$ without a transpose prime on the vector $\widehat{X} _ i$; read $\widehat{e} _ i = Y _ i - \widehat{X} _ i' \widehat{\beta}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume an i.i.d. sample $(Y _ {i}, X _ {i}, Z _ {i}) _ {i=1}^{n}$ satisfying `Assumption 12.1` (so $𝒁^{\prime}𝒁 \gt 0$ and $𝑿^{\prime}𝑷 _ {𝒁}𝑿 \gt 0$ hold w.p.a. 1 and $\sigma^{2} = 𝔼[e _ {i}^{2}] \lt \infty$ is well-defined).

**Note.** Examines consistency of the naive second-stage OLS error-variance estimator analyzed in Result (12.18 invalidity of second-stage OLS residuals and standard errors in 2SLS). Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3594-3594; manuscript p. 410.
