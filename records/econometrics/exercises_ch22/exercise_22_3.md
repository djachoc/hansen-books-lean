[Econometrics: records](../README.md) / [`exercises_ch22`](README.md)

### Exercise 22.3

**Depends on:** Exercise 22.2, Definition (22.1 m-estimator and criterion function), Definition (22.6 score functions), Definition (22.6 score covariance matrix), Definition (22.6 expected Hessian matrix), Theorem 22.4

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 22.3** For the estimator described in Exercise 22.2 set $g(u)=\frac{1}{4} u^{4}$.

(a) Sketch $g(u)$. Is $g(u)$ continuous? Differentiable? Second differentiable?
(b) Find the functions $\rho(Y, X, \theta)$ and $\psi(Y, X, \theta)$.
(c) Calculate the asymptotic covariance matrix.

**Note (addendum).** Mathematical completion (problem hypotheses): For part (c) with $g(u) = \frac{1}{4}u^{4}$ ($g'(u) = u^{3}$, $g''(u) = 3u^{2}$) to satisfy `Theorem 22.4` at $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$, assume $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ are i.i.d. with $𝔼[X e^{3}] = 0$ (e.g. $𝔼[e^{3} \mid X] = 0$ a.s.), finite higher-order moments $𝔼[\Vert X\Vert^{2}e^{6}] \lt \infty$ (so $\Omega \lt \infty$) and $𝔼[\Vert X\Vert^{4}(1 + e^{4})] \lt \infty$ (so the local Lipschitz envelope on bounded neighborhoods of $\theta _ {0}$ is square-integrable), and strict positive definiteness $𝔼[e^{2}XX^{\prime}] \gt 0$ (which requires $𝔼[XX^{\prime}] \gt 0$ and rules out $e = 0$ a.s., where $g''(0) = 0$ would make $𝑸$ singular).

**Note.** Section 22.10 Exercises. Source passage: Ch_22/Ch_22.md, lines 412-416; manuscript p. 771.
