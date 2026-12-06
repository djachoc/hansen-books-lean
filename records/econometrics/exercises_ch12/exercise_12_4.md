[Econometrics: records](../README.md) / [`exercises_ch12`](README.md)

### Exercise 12.4

**Depends on:** Definition (12.7 linear reduced form and least squares estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.4** The reduced form between the regressors $X$ and instruments $Z$ takes the form $X=\Gamma^{\prime} Z+u$ where $X$ is $k \times 1$, $Z$ is ${\ell \times 1}$, and $\Gamma$ is $\ell \times k$. The parameter $\Gamma$ is defined by the population moment condition $𝔼\left[Z u^{\prime}\right]=0$. Show that the method of moments estimator for $\Gamma$ is $\widehat{\Gamma}=\left(𝒁^{\prime} 𝒁\right)^{-1}\left(𝒁^{\prime} 𝑿\right)$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $𝔼\Vert Z\Vert^{2} \lt \infty$, $𝔼\Vert X\Vert^{2} \lt \infty$, and $𝔼[ZZ^{\prime}] \gt 0$ so the population parameter $\Gamma$ is uniquely defined by $𝔼[Z(X - \Gamma^{\prime}Z)^{\prime}] = 0$, and assume sample nonsingularity $𝒁^{\prime}𝒁 = \sum _ {i=1}^{n}Z _ {i}Z _ {i}^{\prime} \gt 0$ ($n \ge \ell$) so the method of moments estimator $\widehat{\Gamma}$ exists uniquely.

**Note.** Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3472-3472; manuscript p. 407.
