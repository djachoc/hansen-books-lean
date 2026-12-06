[Econometrics: records](../README.md) / [`exercises_ch23`](README.md)

### Exercise 23.7

**Depends on:** Definition (23.1 nonlinear regression model), Definition (23.3 nonlinear least squares estimator), Theorem 23.2, Definition (23.5 NLLS covariance matrix estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 23.7** Suppose that $Y=m(X, \theta)+e$ with $𝔼[e \mid X]=0, \widehat{\theta}$ is the NLLS estimator, and $\widehat{𝑽}$ the estimator of $\mathop{\mathrm{var}}\nolimits[\widehat{\theta}]$. You are interested in the CEF $𝔼[Y \mid X=x]=m(x)$ at some $x$. Find an asymptotic 95\% confidence interval for $m(x)$.

**Note (printed slip).** The problem statement calls $\widehat{𝑽}$ 'the estimator of $\mathop{\mathrm{var}}\nolimits[\widehat{\theta}]$', whereas in Section 23.5 (equation 23.6) $\widehat{𝑽}$ estimates the asymptotic variance $𝑽$ of $\sqrt{n}(\widehat{\theta}-\theta _ {0})$ and $\mathop{\mathrm{var}}\nolimits[\widehat{\theta}]$ is estimated by $n^{-1}\widehat{𝑽}$; if $\widehat{𝑽}$ denotes (23.6), scale by $n^{-1}$ inside the delta-method standard error.

**Note (addendum).** Mathematical completion (problem hypotheses): Beyond `Assumption 23.1`, `Assumption 23.2`, and consistency of the variance estimator ($n\widehat{\mathop{\mathrm{var}}\nolimits}[\widehat{\theta}] \xrightarrow{p} 𝑽$), constructing a valid non-degenerate first-order delta-method confidence interval (`Theorem 6.8`) for $m(x, \theta _ {0})$ at the fixed evaluation point $x$ requires $\theta \mapsto m(x, \theta)$ to be continuously differentiable in a neighborhood of $\theta _ {0}$ at $x$ and $m _ {\theta}(x, \theta _ {0})^{\prime}𝑽m _ {\theta}(x, \theta _ {0}) \gt 0$ (in particular $m _ {\theta}(x, \theta _ {0}) \ne 0$ and ${\Omega \gt 0}$).

**Note.** Section 23.11 Exercises. Source passage: Ch_23/Ch_23.md, lines 556-556; manuscript p. 788.
