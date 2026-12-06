[Econometrics: records](../README.md) / [`exercises_ch15`](README.md)

### Exercise 15.5

**Depends on:** Theorem 15.2, Theorem 15.5, Definition (15.6 first-order vector autoregression)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 15.5** In the VAR(1) model $Y _ {t}=𝑨 _ {1} Y _ {t-1}+e _ {t}$ find an explicit expression for the $h$-step moving average matrix $\Theta _ {h}$ from (15.3).

**Referenced equations:**

$$
    Y _ {t}=\mu+\sum _ {\ell=0}^{\infty} \Theta _ {\ell} e _ {t-\ell} \qquad (15.3)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(e _ t) _ {t \in ℤ}$ is multivariate white noise (`Definition 15.1`) with nonsingular covariance $\Sigma = 𝔼[e _ t e _ t^{\prime}] \gt 0$ and that all eigenvalues of $𝑨 _ 1$ satisfy $\vert\lambda _ i(𝑨 _ 1)\vert \lt 1$ (`Theorem 15.6`), ensuring that $Y _ t$ is covariance stationary and purely non-deterministic with unique Wold representation (15.3) driven by $e _ t$.

**Note.** Section 15.32 Exercises. Source passage: Ch_15/Ch_15.md, lines 1299-1299; manuscript p. 545.
