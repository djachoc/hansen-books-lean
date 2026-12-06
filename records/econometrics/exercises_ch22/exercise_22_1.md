[Econometrics: records](../README.md) / [`exercises_ch22`](README.md)

### Exercise 22.1

**Depends on:** Definition (22.1 m-estimator and criterion function), Example (Section 22.2 Examples), Definition (22.6 score functions), Definition (22.6 score covariance matrix), Definition (22.6 expected Hessian matrix), Theorem 22.4

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 22.1** Take the model $Y=X^{\prime} \theta+e$ where $e$ is independent of $X$ and has known density function $f(e)$ which is continuously differentiable.

(a) Show that the conditional density of $Y$ given $X=x$ is $f\left(y-x^{\prime} \theta\right)$.
(b) Find the functions $\rho(Y, X, \theta)$ and $\psi(Y, X, \theta)$.
(c) Calculate the asymptotic covariance matrix.

**Note (addendum).** Mathematical completion (problem hypotheses): For the conditional MLE in parts (a)–(c) to be well-posed and satisfy `Theorem 22.4`, assume $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ are i.i.d. on a compact interior-containing parameter space $\Theta \subset ℝ^{k}$ ($\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta){}$), $f(e) \gt 0$ for all $e \in ℝ$ (so $\log f(Y - X^{\prime}\theta)$ is finite everywhere), $𝔼[XX^{\prime}] \gt 0$ is finite, the location-scale Fisher information $I _ {f} := \int _ {-\infty}^{\infty} (f'(e)^{2}/f(e))\thinspace de$ satisfies $0 \lt I _ {f} \lt \infty$ with $\int _ {-\infty}^{\infty} f'(e)\thinspace de = 0$, and $u \mapsto -\log f(u)$ satisfies local domination/Lipschitz score bounds so differentiation and expectation commute ($𝑸 = I _ {f}𝔼[XX^{\prime}] \gt 0$) and $\theta _ {0}$ is uniquely identified.

**Note.** Section 22.10 Exercises. Source passage: Ch_22/Ch_22.md, lines 401-405; manuscript p. 771.
