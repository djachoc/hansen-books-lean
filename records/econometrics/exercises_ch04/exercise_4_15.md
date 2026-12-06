[Econometrics: records](../README.md) / [`exercises_ch04`](README.md)

### Exercise 4.15

**Depends on:** Theorem 4.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.15** Consider an i.i.d. sample $\left\lbrace Y _ {i}, X _ {i}\right\rbrace i=1, \ldots, n$ where $X$ is $k \times 1$. Assume the linear conditional expectation model $Y=X^{\prime} \beta+e$ with $𝔼[e \mid X]=0$. Assume that $n^{-1} 𝑿^{\prime} 𝑿=𝑰 _ {k}$ (orthonormal regressors). Consider the OLS estimator $\widehat{\beta}$.

(a) Find $𝑽 _ {\widehat{\beta}}=\mathop{\mathrm{var}}\nolimits[\widehat{\beta}]$

(b) In general, are $\widehat{\beta} _ {j}$ and $\widehat{\beta} _ {\ell}$ for $j \neq \ell$ correlated or uncorrelated?

(c) Find a sufficient condition so that $\widehat{\beta} _ {j}$ and $\widehat{\beta} _ {\ell}$ for $j \neq \ell$ are uncorrelated.

**Note (addendum).** Mathematical completion (problem hypotheses): Requires $n \ge k \ge 1$ and $𝔼[e _ {i}^{2} \mid X _ {i}] = \sigma^{2}(X _ {i}) \in (0, \infty)$ a.s.; note also that because $n^{-1}𝑿'𝑿 = 𝑰 _ {k}$ is a sample realization constraint (which cannot hold unconditionally for i.i.d. draws $X _ {i}$ when $k \ge 2$), $𝑽 _ {\widehat{\beta}} = \mathop{\mathrm{var}}\nolimits[\widehat{\beta}]$ in part (a) and correlations in parts (b)–(c) are evaluated **conditionally on $𝑿$** (`Theorem 4.2`).

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1812-1818; manuscript p. 135.
