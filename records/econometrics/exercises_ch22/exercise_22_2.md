[Econometrics: records](../README.md) / [`exercises_ch22`](README.md)

### Exercise 22.2

**Depends on:** Definition (22.1 m-estimator and criterion function), Definition (22.6 score functions), Definition (22.6 score covariance matrix), Definition (22.6 expected Hessian matrix), Theorem 22.4

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 22.2** Take the model $Y=X^{\prime} \theta+e$. Consider the m-estimator of $\theta$ with $\rho(Y, X, \theta)=g\left(Y-X^{\prime} \theta\right)$ where $g(u)$ is a known function.

(a) Find the functions $\rho(Y, X, \theta)$ and $\psi(Y, X, \theta)$.
(b) Calculate the asymptotic covariance matrix.

**Note (addendum).** Mathematical completion (problem hypotheses): For parts (a)–(b) to be well-posed under `Theorem 22.4`, assume $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ are i.i.d., $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$ uniquely minimizes $S(\theta) = 𝔼[g(Y - X^{\prime}\theta)]$, $g : ℝ \to ℝ$ is differentiable (or $C^{2}$) with population orthogonality $𝔼[X g'(e)] = 0$ at $e = Y - X^{\prime}\theta _ {0}$ (for example $𝔼[g'(e) \mid X] = 0$ a.s.; if $X$ includes an intercept and $𝔼[g'(e)] \ne 0$, the intercept of the pseudo-true minimizer shifts away from $\theta _ {0}$), $𝔼[\Vert X\Vert^{2}g'(e)^{2}] \lt \infty$, local Lipschitz/domination conditions justify $𝑸 = \frac{\partial^{2}}{\partial\theta\partial\theta^{\prime}}𝔼[g(Y - X^{\prime}\theta)]\big\vert _ {\theta=\theta _ {0}} = 𝔼[g''(e)XX^{\prime}]$, and $𝑸 \gt 0$.

**Note.** Section 22.10 Exercises. Source passage: Ch_22/Ch_22.md, lines 407-410; manuscript p. 771.
