<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — exercises_ch22.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 4 entries (4 Exercise); 4 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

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

---

### Exercise 22.2

**Depends on:** Definition (22.1 m-estimator and criterion function), Definition (22.6 score functions), Definition (22.6 score covariance matrix), Definition (22.6 expected Hessian matrix), Theorem 22.4

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 22.2** Take the model $Y=X^{\prime} \theta+e$. Consider the m-estimator of $\theta$ with $\rho(Y, X, \theta)=g\left(Y-X^{\prime} \theta\right)$ where $g(u)$ is a known function.

(a) Find the functions $\rho(Y, X, \theta)$ and $\psi(Y, X, \theta)$.
(b) Calculate the asymptotic covariance matrix.

**Note (addendum).** Mathematical completion (problem hypotheses): For parts (a)–(b) to be well-posed under `Theorem 22.4`, assume $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ are i.i.d., $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$ uniquely minimizes $S(\theta) = 𝔼[g(Y - X^{\prime}\theta)]$, $g : ℝ \to ℝ$ is differentiable (or $C^{2}$) with population orthogonality $𝔼[X g'(e)] = 0$ at $e = Y - X^{\prime}\theta _ {0}$ (for example $𝔼[g'(e) \mid X] = 0$ a.s.; if $X$ includes an intercept and $𝔼[g'(e)] \ne 0$, the intercept of the pseudo-true minimizer shifts away from $\theta _ {0}$), $𝔼[\Vert X\Vert^{2}g'(e)^{2}] \lt \infty$, local Lipschitz/domination conditions justify $𝑸 = \frac{\partial^{2}}{\partial\theta\partial\theta^{\prime}}𝔼[g(Y - X^{\prime}\theta)]\big\vert _ {\theta=\theta _ {0}} = 𝔼[g''(e)XX^{\prime}]$, and $𝑸 \gt 0$.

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

**Note (addendum).** Mathematical completion (problem hypotheses): For part (c) with $g(u) = \frac{1}{4}u^{4}$ ($g'(u) = u^{3}$, $g''(u) = 3u^{2}$) to satisfy `Theorem 22.4` at $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$, assume $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ are i.i.d. with $𝔼[X e^{3}] = 0$ (e.g. $𝔼[e^{3} \mid X] = 0$ a.s.), finite higher-order moments $𝔼[\Vert X\Vert^{2}e^{6}] \lt \infty$ (so $\Omega \lt \infty$) and $𝔼[\Vert X\Vert^{4}(1 + e^{4})] \lt \infty$ (so the local Lipschitz envelope on bounded neighborhoods of $\theta _ {0}$ is square-integrable), and strict positive definiteness $𝔼[e^{2}XX^{\prime}] \gt 0$ (which requires $𝔼[XX^{\prime}] \gt 0$ and rules out $e = 0$ a.s., where $g''(0) = 0$ would make $𝑸$ singular).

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

**Note (addendum).** Mathematical completion (problem hypotheses): Because $g(u) = 1 - \cos(u)$ is ${2\pi}$-periodic, global identification fails if $X$ contains an intercept on an unrestricted parameter space (shifting the intercept by $2\pi m$, $m \in ℤ$, leaves $S(\theta)$ invariant); part (c) therefore requires restricting $\Theta$ to a compact set on which $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$ is the unique minimizer of $S(\theta) = 𝔼[1 - \cos(Y - X^{\prime}\theta)]$, together with i.i.d. $(Y _ {i}, X _ {i})$, $𝔼[X\sin(e)] = 0$ (e.g. $e \mid X$ symmetric about ${0}$), $𝔼[\Vert X\Vert^{4}] \lt \infty$ (ensuring both $\Omega \lt \infty$ and the local Lipschitz envelope in `Theorem 22.4` Condition 4 since $\vert\sin u\vert, \vert\cos u\vert \le 1$), and $𝑸 = 𝔼[\cos(e)XX^{\prime}] \gt 0$ (for $e \perp X$, $𝔼[\cos(e)] \gt 0$ and $𝔼[XX^{\prime}] \gt 0$).

**Note.** Section 22.10 Exercises. Source passage: Ch_22/Ch_22.md, lines 418-422; manuscript p. 771.
