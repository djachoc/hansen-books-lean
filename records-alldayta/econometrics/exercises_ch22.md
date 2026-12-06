# Econometrics: M-Estimators, exercises

Records of *Econometrics* by Bruce E. Hansen (Princeton University Press, 2022). They follow the manuscript that the author made public, dated 7 September 2021: theorem, equation, exercise and page numbers are the manuscript's and can differ from the printed book.

### Exercise 22.1

**Depends on:** Definition (22.1 m-estimator and criterion function), Example (Section 22.2 Examples), Definition (22.6 score functions), Definition (22.6 score covariance matrix), Definition (22.6 expected Hessian matrix), Theorem 22.4

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 22.1** Take the model $Y=X^{\prime} \theta+e$ where $e$ is independent of $X$ and has known density function $f(e)$ which is continuously differentiable.

(a) Show that the conditional density of $Y$ given $X=x$ is $f\left(y-x^{\prime} \theta\right)$.
(b) Find the functions $\rho(Y, X, \theta)$ and $\psi(Y, X, \theta)$.
(c) Calculate the asymptotic covariance matrix.

**Note (addendum).** Mathematical completion (problem hypotheses): For the conditional MLE in parts (a)–(c) to be well-posed and satisfy `Theorem 22.4`, assume $(Y_{i}, X_{i})_{i=1}^{n}$ are i.i.d. on a compact interior-containing parameter space $\Theta \subset \mathbb{R}^{k}$ ($\theta_{0} \in \operatorname{int}(\Theta)$), $f(e) > 0$ for all $e \in \mathbb{R}$ (so $\log f(Y - X^{\prime}\theta)$ is finite everywhere), $\mathbb{E}[XX^{\prime}] > 0$ is finite, the location-scale Fisher information $I_{f} := \int_{-\infty}^{\infty} (f'(e)^{2}/f(e))\,de$ satisfies $0 < I_{f} < \infty$ with $\int_{-\infty}^{\infty} f'(e)\,de = 0$, and $u \mapsto -\log f(u)$ satisfies local domination/Lipschitz score bounds so differentiation and expectation commute ($\boldsymbol{Q} = I_{f}\mathbb{E}[XX^{\prime}] > 0$) and $\theta_{0}$ is uniquely identified.

**Note.** Section 22.10 Exercises. Source passage: Ch_22/Ch_22.md, lines 401-405; manuscript p. 771.

---

### Exercise 22.2

**Depends on:** Definition (22.1 m-estimator and criterion function), Definition (22.6 score functions), Definition (22.6 score covariance matrix), Definition (22.6 expected Hessian matrix), Theorem 22.4

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 22.2** Take the model $Y=X^{\prime} \theta+e$. Consider the m-estimator of $\theta$ with $\rho(Y, X, \theta)=g\left(Y-X^{\prime} \theta\right)$ where $g(u)$ is a known function.

(a) Find the functions $\rho(Y, X, \theta)$ and $\psi(Y, X, \theta)$.
(b) Calculate the asymptotic covariance matrix.

**Note (addendum).** Mathematical completion (problem hypotheses): For parts (a)–(b) to be well-posed under `Theorem 22.4`, assume $(Y_{i}, X_{i})_{i=1}^{n}$ are i.i.d., $\theta_{0} \in \operatorname{int}(\Theta)$ uniquely minimizes $S(\theta) = \mathbb{E}[g(Y - X^{\prime}\theta)]$, $g : \mathbb{R} \to \mathbb{R}$ is differentiable (or $C^{2}$) with population orthogonality $\mathbb{E}[Xg'(e)] = 0$ at $e = Y - X^{\prime}\theta_{0}$ (for example $\mathbb{E}[g'(e) \mid X] = 0$ a.s.; if $X$ includes an intercept and $\mathbb{E}[g'(e)] \ne 0$, the intercept of the pseudo-true minimizer shifts away from $\theta_{0}$), $\mathbb{E}[\Vert X\Vert^{2}g'(e)^{2}] < \infty$, local Lipschitz/domination conditions justify $\boldsymbol{Q} = \frac{\partial^{2}}{\partial\theta\partial\theta^{\prime}}\mathbb{E}[g(Y - X^{\prime}\theta)]\big\vert_{\theta=\theta_{0}} = \mathbb{E}[g''(e)XX^{\prime}]$, and $\boldsymbol{Q} > 0$.

**Note.** Section 22.10 Exercises. Source passage: Ch_22/Ch_22.md, lines 407-410; manuscript p. 771.

---

### Exercise 22.3

**Depends on:** Exercise 22.2, Definition (22.1 m-estimator and criterion function), Definition (22.6 score functions), Definition (22.6 score covariance matrix), Definition (22.6 expected Hessian matrix), Theorem 22.4

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 22.3** For the estimator described in Exercise 22.2 set $g(u)=\frac{1}{4} u^{4}$.

(a) Sketch $g(u)$. Is $g(u)$ continuous? Differentiable? Second differentiable?
(b) Find the functions $\rho(Y, X, \theta)$ and $\psi(Y, X, \theta)$.
(c) Calculate the asymptotic covariance matrix.

**Note (addendum).** Mathematical completion (problem hypotheses): For part (c) with $g(u) = \frac{1}{4}u^{4}$ ($g'(u) = u^{3}$, $g''(u) = 3u^{2}$) to satisfy `Theorem 22.4` at $\theta_{0} \in \operatorname{int}(\Theta)$, assume $(Y_{i}, X_{i})_{i=1}^{n}$ are i.i.d. with $\mathbb{E}[Xe^{3}] = 0$ (e.g. $\mathbb{E}[e^{3} \mid X] = 0$ a.s.), finite higher-order moments $\mathbb{E}[\Vert X\Vert^{2}e^{6}] < \infty$ (so $\Omega < \infty$) and $\mathbb{E}[\Vert X\Vert^{4}(1 + e^{4})] < \infty$ (so the local Lipschitz envelope on bounded neighborhoods of $\theta_{0}$ is square-integrable), and strict positive definiteness $\mathbb{E}[e^{2}XX^{\prime}] > 0$ (which requires $\mathbb{E}[XX^{\prime}] > 0$ and rules out $e = 0$ a.s., where $g''(0) = 0$ would make $\boldsymbol{Q}$ singular).

**Note.** Section 22.10 Exercises. Source passage: Ch_22/Ch_22.md, lines 412-416; manuscript p. 771.

---

### Exercise 22.4

**Depends on:** Exercise 22.2, Definition (22.1 m-estimator and criterion function), Definition (22.6 score functions), Definition (22.6 score covariance matrix), Definition (22.6 expected Hessian matrix), Theorem 22.4

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 22.4** For the estimator described in Exercise 22.2 set $g(u)=1-\cos (u)$.

(a) Sketch $g(u)$. Is $g(u)$ continuous? Differentiable? Second differentiable?
(b) Find the functions $\rho(Y, X, \theta)$ and $\psi(Y, X, \theta)$.
(c) Calculate the asymptotic covariance matrix.

**Note (addendum).** Mathematical completion (problem hypotheses): Because $g(u) = 1 - \cos(u)$ is ${2\pi}$-periodic, global identification fails if $X$ contains an intercept on an unrestricted parameter space (shifting the intercept by $2\pi m$, $m \in \mathbb{Z}$, leaves $S(\theta)$ invariant); part (c) therefore requires restricting $\Theta$ to a compact set on which $\theta_{0} \in \operatorname{int}(\Theta)$ is the unique minimizer of $S(\theta) = \mathbb{E}[1 - \cos(Y - X^{\prime}\theta)]$, together with i.i.d. $(Y_{i}, X_{i})$, $\mathbb{E}[X\sin(e)] = 0$ (e.g. $e \mid X$ symmetric about ${0}$), $\mathbb{E}[\Vert X\Vert^{4}] < \infty$ (ensuring both $\Omega < \infty$ and the local Lipschitz envelope in `Theorem 22.4` Condition 4 since $\vert\sin u\vert, \vert\cos u\vert \le 1$), and $\boldsymbol{Q} = \mathbb{E}[\cos(e)XX^{\prime}] > 0$ (for $e \perp X$, $\mathbb{E}[\cos(e)] > 0$ and $\mathbb{E}[XX^{\prime}] > 0$).

**Note.** Section 22.10 Exercises. Source passage: Ch_22/Ch_22.md, lines 418-422; manuscript p. 771.
