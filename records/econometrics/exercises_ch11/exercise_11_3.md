[Econometrics: records](../README.md) / [`exercises_ch11`](README.md)

### Exercise 11.3

**Depends on:** Definition (11.2 multivariate regression with common regressors), Result (11.4 finite-sample expectation and variance of systems least squares), Definition (11.5 projection condition and asymptotic score covariance)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.3** Show (11.12) when the regressors are common across equations $X _ {j}=X$ and the errors are conditionally homoskedastic (11.8).

**Referenced equations:**

$$
    𝔼\left[e e^{\prime} \mid X\right]=\Sigma \qquad (11.8)
$$

$$
    \Omega=\Sigma \otimes 𝔼\left[X X^{\prime}\right] \qquad (11.12)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(e _ {i}, X _ {i})$ are identically distributed with common regressor vector $X _ {j} = X \in ℝ^{k}$ across $j = 1, \dots, m$, $𝔼\Vert X\Vert^{2} \lt \infty$, and $𝔼\Vert e\Vert^{2} \lt \infty$ (together with $𝔼[\Vert X\Vert^{2}\Vert e\Vert^{2}] \lt \infty$ if starting from unconditioned $\Omega = 𝔼[\bar{X} _ {i}^{\prime}e _ {i}e _ {i}^{\prime}\bar{X} _ {i}]$) so $\Sigma$, $𝔼[XX^{\prime}]$, and $\Omega$ are finite.

**Note.** Asks for a derivation of (11.12) in Result (11.5 simplifications of asymptotic score covariance). Section 11.18 Exercises. Source passage: Ch_11/Ch_11.md, lines 1168-1168; manuscript p. 330.
