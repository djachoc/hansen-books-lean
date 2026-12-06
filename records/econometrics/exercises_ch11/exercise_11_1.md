[Econometrics: records](../README.md) / [`exercises_ch11`](README.md)

### Exercise 11.1

**Depends on:** Result (11.4 finite-sample expectation and variance of systems least squares), Definition (11.5 projection condition and asymptotic score covariance)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.1** Show (11.10) when the errors are conditionally homoskedastic (11.8).

**Referenced equations:**

$$
    𝔼\left[e e^{\prime} \mid X\right]=\Sigma \qquad (11.8)
$$

$$
    \Omega=𝔼\left[\bar{X} _ {i}^{\prime} \Sigma \bar{X} _ {i}\right] \qquad (11.10)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(e _ {i}, X _ {1i}, \dots, X _ {mi})$ are identically distributed with $𝔼\Vert e _ {i}\Vert^{2} \lt \infty$ and $\max _ {1 \le j \le m}𝔼\Vert X _ {ji}\Vert^{2} \lt \infty$ (or fourth moments $\max _ {j}𝔼[e _ {ji}^{4}] \lt \infty$ and $\max _ {j}𝔼\Vert X _ {ji}\Vert^{4} \lt \infty$ so $\Omega = 𝔼[\bar{X} _ {i}^{\prime}e _ {i}e _ {i}^{\prime}\bar{X} _ {i}]$ is finite prior to simplification), and take $X$ in (11.8) to be the joint union $(X _ {1}, \dots, X _ {m})$ of all regressors across the $m$ equations so $\bar{X} _ {i}$ is $\sigma(X _ {i})$-measurable.

**Note.** Asks for a derivation of (11.10) in Result (11.5 simplifications of asymptotic score covariance). Section 11.18 Exercises. Source passage: Ch_11/Ch_11.md, lines 1164-1164; manuscript p. 330.
