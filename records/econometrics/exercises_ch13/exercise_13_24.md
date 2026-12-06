[Econometrics: records](../README.md) / [`exercises_ch13`](README.md)

### Exercise 13.24

**Depends on:** Definition (13.2 identification of moment equations), Definition (13.8 efficient GMM estimator), Definition (13.21 GMM overidentification statistic)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.24** Take the model $Y=\theta+e$ with $𝔼[X e]=0, Y \in ℝ, X \in ℝ^{k}$ and $\left(Y _ {i}, X _ {i}\right)$ a random sample.

(a) Find the efficient GMM estimator of $\theta$.
(b) Is this model over-identified or just-identified?
(c) Find the GMM test statistic for over-identification.

**Note (addendum).** Mathematical completion (problem hypotheses): Identification of the scalar intercept $\theta \in ℝ$ from $𝔼[X(Y - \theta)] = 0$ critically requires the omitted condition $𝔼[X] \ne 0$ (if $𝔼[X] = 0$, $𝔼[X(Y - \theta)] = 𝔼[Xe] = 0$ holds for *every* $\theta \in ℝ$ and $\theta$ is completely unidentified!); assume also $k \ge 1$, $𝔼[Y^{4}] \lt \infty$, $𝔼\Vert X\Vert^{4} \lt \infty$, and $\Omega = 𝔼[XX^{\prime}(Y - \theta)^{2}] \gt 0$.

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1180-1184; manuscript p. 440.
