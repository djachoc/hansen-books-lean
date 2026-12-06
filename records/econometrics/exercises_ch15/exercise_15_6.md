[Econometrics: records](../README.md) / [`exercises_ch15`](README.md)

### Exercise 15.6

**Depends on:** Theorem 15.2, Theorem 15.5, Definition (15.7 p-th order vector autoregression and characteristic roots)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 15.6** In the VAR(2) model $Y _ {t}=𝑨 _ {1} Y _ {t-1}+𝑨 _ {2} Y _ {t-2}+e _ {t}$ find explicit expressions for the moving average matrix $\Theta _ {h}$ from (15.3) for $h=1, \ldots 4$.

**Referenced equations:**

$$
    Y _ {t}=\mu+\sum _ {\ell=0}^{\infty} \Theta _ {\ell} e _ {t-\ell} \qquad (15.3)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(e _ t) _ {t \in ℤ}$ is multivariate white noise (`Definition 15.1`) with $\Sigma = 𝔼[e _ t e _ t^{\prime}] \gt 0$ and that all roots $r \in ℂ$ of $\det(𝑰 _ m - 𝑨 _ 1 z - 𝑨 _ 2 z^2) = 0$ satisfy $\vert r\vert \gt 1$ (`Theorem 15.7`), ensuring that $Y _ t$ admits the convergent Wold representation (15.3) with innovation $e _ t$.

**Note.** Section 15.32 Exercises. Source passage: Ch_15/Ch_15.md, lines 1301-1301; manuscript p. 546.
