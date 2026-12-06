[Econometrics: records](../README.md) / [`exercises_ch07`](README.md)

### Exercise 7.3

**Depends on:** Exercise 7.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.3** For the ridge regression estimator (7.43), set $\lambda=c n$ where $c\gt0$ is fixed as $n \rightarrow \infty$. Find the probability limit of $\widehat{\beta}$ as $n \rightarrow \infty$.

**Referenced equations:**

$$
    \widehat{\beta}=\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}+\lambda 𝑰 _ {k}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} Y _ {i}\right) \qquad (7.43)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume i.i.d. observations $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ satisfying `Assumption 7.1` ($𝔼[Y^{2}] \lt \infty$, $𝔼\Vert X\Vert^{2} \lt \infty$, and $𝑸 _ {XX} = 𝔼[XX'] \gt 0$ so the target projection coefficient $\beta$ and sample moment limits are well-defined).

**Note.** The estimator formula referenced here is introduced in Exercise 7.2. Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1343-1343; manuscript p. 189.
