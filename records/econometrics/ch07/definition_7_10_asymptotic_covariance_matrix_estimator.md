[Econometrics: records](../README.md) / [`ch07`](README.md)

### Definition (7.10 asymptotic covariance matrix estimator)

**Depends on:** Definition (7.10 plug-in derivative matrix), Definition (7.7 HC0 asymptotic covariance estimator), Definition (7.6 homoskedastic plug-in covariance estimator)

**Statement.**
The estimator of $𝑽 _ {\theta}$ is

$$
    \widehat{𝑽} _ {\theta}=\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta} \widehat{𝑹} . \qquad (7.28)
$$

Alternatively, the homoskedastic covariance matrix estimator could be used leading to a homoskedastic covariance matrix estimator for $\theta$.

$$
    \widehat{𝑽} _ {\theta}^{0}=\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta}^{0} \widehat{𝑹}=\widehat{𝑹}^{\prime} \widehat{𝑸} _ {X X}^{-1} \widehat{𝑹}s^{2} . \qquad (7.29)
$$

Given (7.27), (7.28) and (7.29) are simple to calculate using matrix operations.

As the primary justification for $\widehat{𝑽} _ {\theta}$ is the asymptotic approximation (7.25), $\widehat{𝑽} _ {\theta}$ is often called an **asymptotic covariance matrix estimator**.

**Referenced equations:**

$$
    \widehat{𝑹}=\frac{\partial}{\partial \beta} r(\widehat{\beta})^{\prime} . \qquad (7.27)
$$

$$
    \sqrt{n}(\widehat{\theta}-\theta) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\theta}\right) \qquad (7.25)
$$

**Note (addendum).** Mathematical completion: On the $\text{probability-}(1 - o(1))$ event where $\det\widehat{𝑸} _ {XX} \gt 0$, $\widehat{\beta} \in U$, and $\widehat{𝑽} _ {\beta}$ (any of HC0–HC3, requiring $n \gt k$ for HC1 and $\max _ {1 \le i \le n} h _ {ii} \lt 1$ for HC2/HC3) or $\widehat{𝑽} _ {\beta}^{0}$ ($n \gt k$) is well-defined, both $\widehat{𝑽} _ {\beta} \ge 0$ and $\widehat{𝑽} _ {\beta}^{0} \ge 0$ are symmetric positive semidefinite, so congruence (`Theorem A.4`) guarantees that $\widehat{𝑽} _ {\theta} = \widehat{𝑹}'\widehat{𝑽} _ {\beta}\widehat{𝑹} \ge 0$ and $\widehat{𝑽} _ {\theta}^{0} = \widehat{𝑹}'\widehat{𝑽} _ {\beta}^{0}\widehat{𝑹} \ge 0$ are symmetric positive semidefinite $q \times q$ matrices.

**Note.** The two displayed versions use the robust and homoskedastic covariance estimates, respectively. Section 7.10 Functions of Parameters. Source passage: Ch_07/Ch_07.md, lines 727-741; manuscript p. 176.
