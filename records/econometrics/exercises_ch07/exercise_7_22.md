[Econometrics: records](../README.md) / [`exercises_ch07`](README.md)

### Exercise 7.22

**Depends on:** Theorem 7.1, Theorem 7.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.22** Take the model

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e \cr
    𝔼[e \mid X] & =0 \cr
    Z & =X^{\prime} \beta \gamma+u \cr
    𝔼[u \mid X] & =0
    \end{aligned}
$$

where $X$ is a $k$ vector and $Z$ is scalar. Your goal is to estimate the scalar parameter $\gamma$. You use a two-step estimator:

- Estimate $\widehat{\beta}$ by least squares of $Y$ on $X$.
- Estimate $\widehat{\gamma}$ by least squares of $Z$ on $X^{\prime} \widehat{\beta}$.

(a) Show that $\widehat{\gamma}$ is consistent for $\gamma$.

(b) Find the asymptotic distribution of $\widehat{\gamma}$ when $\gamma=0$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume i.i.d. observations $(Y _ {i}, Z _ {i}, X _ {i}) _ {i=1}^{n}$ with $𝑸 _ {XX} = 𝔼[XX'] \gt 0$, the essential identification condition ${\beta \ne 0}$ (if $\beta = 0$, $X'\beta \equiv 0$ leaves $\gamma$ unidentified and $\widehat{\gamma}$ fails to be consistent in part (a)), finite second moments $𝔼\Vert X\Vert^{2} \lt \infty$, $𝔼[e^{2}] \lt \infty$, and $𝔼[u^{2}] \lt \infty$ for part (a), and $𝔼[\Vert X\Vert^{2}e^{2}] \lt \infty$ and $𝔼[\Vert X\Vert^{2}u^{2}] \lt \infty$ for part (b).

**Note.** Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1562-1580; manuscript p. 193-194.
