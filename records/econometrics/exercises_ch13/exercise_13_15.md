[Econometrics: records](../README.md) / [`exercises_ch13`](README.md)

### Exercise 13.15

**Depends on:** Theorem 13.1, Definition (13.8 efficient GMM estimator), Result (13.15 efficient linearly constrained GMM estimator), Theorem 13.10

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.15** Consider the model $Y=X^{\prime} \beta+e$ with $𝔼[Z e]=0$ and

$$
    𝑹^{\prime} \beta=0 \qquad (13.31)
$$

with $Y \in ℝ, X \in ℝ^{k}, Z \in ℝ^{\ell}, \ell\gt k$. The matrix $𝑹$ is $k \times q$ with $1 \leq q\lt k$. You have a random sample $\left(Y _ {i}, X _ {i}, Z _ {i}: i=1, \ldots, n\right)$.

For simplicity, assume the efficient weight matrix $𝑾=\left(𝔼\left[Z Z^{\prime} e^{2}\right]\right)^{-1}$ is known.

(a) Write out the GMM estimator $\widehat{\beta}$ ignoring constraint (13.31).
(b) Write out the GMM estimator $\widetilde{\beta}$ adding the constraint (13.31).
(c) Find the asymptotic distribution of $\sqrt{n}(\widetilde{\beta}-\beta)$ as $n \rightarrow \infty$ under Assumption (13.31).

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the random sample $(Y _ {i}, X _ {i}, Z _ {i}) _ {i=1}^{n}$ satisfies $𝔼\Vert X _ {i}\Vert^{2} \lt \infty$, $𝔼\Vert Z _ {i}\Vert^{2} \lt \infty$, $𝔼[\Vert Z _ {i}\Vert^{2}e _ {i}^{2}] \lt \infty$, $\Omega := 𝔼[Z _ {i}Z _ {i}^{\prime}e _ {i}^{2}] \gt 0$, $\mathop{\mathrm{rank}}\nolimits(𝔼[Z _ {i}X _ {i}^{\prime}]) = k$, and that the constraint matrix $𝑹 \in ℝ^{k \times q}$ has full column rank $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$.

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1117-1129; manuscript p. 439.
