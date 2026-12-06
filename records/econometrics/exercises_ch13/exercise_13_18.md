[Econometrics: records](../README.md) / [`exercises_ch13`](README.md)

### Exercise 13.18

**Depends on:** Definition (13.8 efficient GMM estimator), Definition (13.10 two-step GMM and weight matrix estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.18** The observations are i.i.d., $\left(Y _ {i}, X _ {i}, Q _ {i}: i=1, \ldots, n\right)$, where $X$ is $k \times 1$ and $Q$ is $m \times 1$. The model is $Y=X^{\prime} \beta+e$ with $𝔼[X e]=0$ and $𝔼[Q e]=0$. Find the efficient GMM estimator for $\beta$.

**Note (addendum).** Mathematical completion (problem hypotheses): For a well-defined two-step or iterated efficient GMM estimator with stacked instrument vector $Z _ {i} := (X _ {i}^{\prime}, Q _ {i}^{\prime})^{\prime} \in ℝ^{k + m}$ ($m \ge 1$), assume finite fourth moments $𝔼[Y _ {i}^{4}] \lt \infty$, $𝔼\Vert X _ {i}\Vert^{4} \lt \infty$, $𝔼\Vert Q _ {i}\Vert^{4} \lt \infty$, full regressor rank $𝔼[X _ {i}X _ {i}^{\prime}] \gt 0$, and positive definite joint moment covariance $\Omega = 𝔼[Z _ {i}Z _ {i}^{\prime}e _ {i}^{2}] \gt 0$ (requiring $Q _ {i}$ to have linearly independent variation not spanned by $X _ {i}$).

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1147-1147; manuscript p. 440.
