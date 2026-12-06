[Econometrics: records](../README.md) / [`exercises_ch22`](README.md)

### Exercise 22.4

**Depends on:** Exercise 22.2, Definition (22.1 m-estimator and criterion function), Definition (22.6 score functions), Definition (22.6 score covariance matrix), Definition (22.6 expected Hessian matrix), Theorem 22.4

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 22.4** For the estimator described in Exercise 22.2 set $g(u)=1-\cos (u)$.

(a) Sketch $g(u)$. Is $g(u)$ continuous? Differentiable? Second differentiable?
(b) Find the functions $\rho(Y, X, \theta)$ and $\psi(Y, X, \theta)$.
(c) Calculate the asymptotic covariance matrix.

**Note (addendum).** Mathematical completion (problem hypotheses): Because $g(u) = 1 - \cos(u)$ is ${2\pi}$-periodic, global identification fails if $X$ contains an intercept on an unrestricted parameter space (shifting the intercept by $2\pi m$, $m \in ℤ$, leaves $S(\theta)$ invariant); part (c) therefore requires restricting $\Theta$ to a compact set on which $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$ is the unique minimizer of $S(\theta) = 𝔼[1 - \cos(Y - X^{\prime}\theta)]$, together with i.i.d. $(Y _ {i}, X _ {i})$, $𝔼[X\sin(e)] = 0$ (e.g. $e \mid X$ symmetric about ${0}$), $𝔼[\Vert X\Vert^{4}] \lt \infty$ (ensuring both $\Omega \lt \infty$ and the local Lipschitz envelope in `Theorem 22.4` Condition 4 since $\vert\sin u\vert, \vert\cos u\vert \le 1$), and $𝑸 = 𝔼[\cos(e)XX^{\prime}] \gt 0$ (for $e \perp X$, $𝔼[\cos(e)] \gt 0$ and $𝔼[XX^{\prime}] \gt 0$).

**Note.** Section 22.10 Exercises. Source passage: Ch_22/Ch_22.md, lines 418-422; manuscript p. 771.
