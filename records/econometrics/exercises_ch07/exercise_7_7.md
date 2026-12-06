[Econometrics: records](../README.md) / [`exercises_ch07`](README.md)

### Exercise 7.7

**Depends on:** Theorem 7.1, Theorem 7.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.7** Of the variables ( $Y^{\ast}, Y, X$ ) only the pair ( $Y, X$ ) are observed. In this case we say that $Y^{\ast}$ is a **latent variable**. Suppose

$$
    \begin{aligned}
    Y^{\ast} & =X^{\prime} \beta+e \cr
    𝔼[X e] & =0 \cr
    Y & =Y^{\ast}+u
    \end{aligned}
$$

where $u$ is a measurement error satisfying

$$
    \begin{aligned}
    𝔼[X u] & =0 \cr
    𝔼\left[Y^{\ast} u\right] & =0 .
    \end{aligned}
$$

Let $\widehat{\beta}$ denote the OLS coefficient from the regression of $Y$ on $X$.

(a) Is $\beta$ the coefficient from the linear projection of $Y$ on $X$ ?

(b) Is $\widehat{\beta}$ consistent for $\beta$ as $n \rightarrow \infty$ ?

(c) Find the asymptotic distribution of $\sqrt{n}(\widehat{\beta}-\beta)$ as $n \rightarrow \infty$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $𝔼[(Y^{\ast})^{2}] \lt \infty$, $𝔼[u^{2}] \lt \infty$, $𝔼\Vert X\Vert^{2} \lt \infty$, and $𝑸 _ {XX} = 𝔼[XX'] \gt 0$ for part (a); i.i.d. observations $(Y _ {i}^{\ast}, u _ {i}, X _ {i}) _ {i=1}^{n}$ for part (b); and finite composite-score second moments $𝔼[\Vert X\Vert^{2}(e + u)^{2}] \lt \infty$ (e.g., $𝔼\Vert X\Vert^{4} \lt \infty$, $𝔼[e^{4}] \lt \infty$, and $𝔼[u^{4}] \lt \infty$) for part (c).

**Note.** Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1384-1409; manuscript p. 190-191.
