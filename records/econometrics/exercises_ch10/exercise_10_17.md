[Econometrics: records](../README.md) / [`exercises_ch10`](README.md)

### Exercise 10.17

**Depends on:** Definition (10.27 pairs bootstrap), Definition (10.8 percentile interval), Definition (10.19 percentile-t interval)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.17** Consider the model $Y=X^{\prime} \beta+e$ with $𝔼[e \mid X]=0, Y$ scalar, and $X$ a $k$ vector. You have a random sample $\left(Y _ {i}, X _ {i}: i=1, \ldots, n\right)$. You are interested in estimating the regression function $m(x)= 𝔼[Y \mid X=x]$ at a fixed vector $x$ and constructing a 95\% confidence interval.

(a) Write down the standard estimator and asymptotic confidence interval for $m(x)$.

(b) Describe the percentile bootstrap confidence interval for $m(x)$.

(c) Describe the percentile-t bootstrap confidence interval for $m(x)$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume `Assumption 7.2` ($𝔼[Y^4] \lt \infty$, $𝔼[\Vert X\Vert^4] \lt \infty$, $𝑸 _ {XX} = 𝔼[XX'] \gt 0$) and for parts (a) and (c) assume $x \neq 0$ with $x'𝑽 _ \beta x \gt 0$ (e.g. $\boldsymbol{\Omega} = 𝔼[XX' e^2] \gt 0$) so the asymptotic variance of $x'\widehat{\beta}$ is strictly positive.

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1831-1837; manuscript p. 303.
