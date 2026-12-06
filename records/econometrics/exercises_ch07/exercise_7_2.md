[Econometrics: records](../README.md) / [`exercises_ch07`](README.md)

### Exercise 7.2

**Depends on:** Definition (7.2 OLS sample moments)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.2** Take the model $Y=X^{\prime} \beta+e$ with $𝔼[X e]=0$. Define the **ridge regression** estimator

$$
    \widehat{\beta}=\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}+\lambda 𝑰 _ {k}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} Y _ {i}\right) \qquad (7.43)
$$

here ${\lambda\gt0}$ is a fixed constant. Find the probability limit of $\widehat{\beta}$ as $n \rightarrow \infty$. Is $\widehat{\beta}$ consistent for $\beta$ ?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume i.i.d. observations $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ satisfying `Assumption 7.1` ($𝔼[Y^{2}] \lt \infty$, $𝔼\Vert X\Vert^{2} \lt \infty$, and $𝑸 _ {XX} = 𝔼[XX'] \gt 0$; while $\sum _ {i=1}^{n} X _ {i}X _ {i}' + \lambda 𝑰 _ {k} \ge \lambda 𝑰 _ {k} \gt 0$ is invertible in every finite sample for ${\lambda \gt 0}$, nonsingularity of the limiting scaled denominator as $n \to \infty$ requires $𝑸 _ {XX} \gt 0$).

**Note.** Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1335-1341; manuscript p. 189.
