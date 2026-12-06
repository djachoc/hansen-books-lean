[Econometrics: records](../README.md) / [`exercises_ch17`](README.md)

### Exercise 17.7

**Depends on:** Definition (17.9 fixed effects estimator), Definition (17.12 classical and cluster-robust covariance estimators for fixed effects), Definition (17.14 between estimator and individual-effect variance estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.7** In Section 17.14 it is described how to estimate the individual-effect variance $\sigma _ {u}^{2}$ using the between residuals. Develop an alternative estimator of $\sigma _ {u}^{2}$ only using the fixed effects error variance $\widehat{\sigma} _ {\varepsilon}^{2}$ and the levels error variance $\widehat{\sigma} _ {e}^{2}=n^{-1} \sum _ {i=1}^{N} \sum _ {t \in S _ {i}} \widehat{e} _ {i t}^{2}$ where $\widehat{e} _ {i t}=Y _ {i t}-X _ {i t}^{\prime} \widehat{\beta} _ {\mathrm{fe}}$ are computed from the levels variables.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the random-effects error structure `Assumption 17.1` in a zero-intercept specification $Y _ {it} = X _ {it}^{\prime}\beta + u _ {i} + \varepsilon _ {it}$ with $𝔼[u _ {i} \mid 𝑿] = 0$ (or else include the estimated intercept $\widehat{\alpha} _ {\mathrm{fe}}$ from Section 17.16 in $\widehat{e} _ {it}$ when $Y _ {i t}$ has a nonzero grand mean), together with $T _ {i} \ge 1$, $n - N - k \gt 0$, $\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} \gt 𝟎$, cross-individual conditional independence given $𝑿$ (for an unbiased estimator) or i.i.d. individuals with finite fourth moments as $N \to \infty$ (for a consistent method-of-moments estimator), and specify whether nonnegativity $\sigma _ {u}^{2} \ge 0$ is enforced by truncation at zero.

**Note.** Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2421-2421; manuscript p. 651.
