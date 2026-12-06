[Econometrics: records](../README.md) / [`exercises_ch13`](README.md)

### Exercise 13.23

**Depends on:** Definition (13.8 efficient GMM estimator), Definition (13.10 two-step GMM and weight matrix estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.23** Take the model $Y=X^{\prime} \beta+e$ with $𝔼[X e]=0$ and $\beta=𝑸 \theta$, where $\beta$ is $k \times 1, 𝑸$ is $k \times m$ with $m\lt k, 𝑸$ is known, and $\theta$ is $m \times 1$. The observations ( $Y _ {i}, X _ {i}$ ) are i.i.d. across $i=1, \ldots, n$.

Under these assumptions what is the efficient estimator of $\theta$ ?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $1 \le m \lt k$, $\mathop{\mathrm{rank}}\nolimits(𝑸) = m$, $𝔼[Y _ {i}^{4}] \lt \infty$, $𝔼\Vert X _ {i}\Vert^{4} \lt \infty$, $𝔼[X _ {i}X _ {i}^{\prime}] \gt 0$, and $\Omega = 𝔼[X _ {i}X _ {i}^{\prime}e _ {i}^{2}] \gt 0$, interpreting "efficient estimator" within the semiparametric GMM class defined by the $k$ unconditional projection moments $𝔼[X _ {i}(Y _ {i} - X _ {i}^{\prime}𝑸\theta)] = 0$ (since $𝔼[e _ {i} \mid X _ {i}] = 0$ is not assumed).

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1176-1178; manuscript p. 440.
