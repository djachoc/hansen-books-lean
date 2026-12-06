[Econometrics: records](../README.md) / [`ch23`](README.md)

### Definition (23.2 expected squared error)

**Depends on:** Definition (23.1 nonlinear regression model), Definition (23.2 correct specification and point identification)

**Statement.**
Assume $𝔼\left[Y^{2}\right]\lt\infty$. Since the conditional expectation is the best mean-squared predictor it follows that the true parameter $\theta _ {0}$ satisfies the optimization expression

$$
    \theta _ {0}=\underset{\theta \in \Theta}{\mathop{\mathrm{argmin}}\nolimits} S(\theta) \qquad (23.5)
$$

where

$$
    S(\theta)=𝔼\left[(Y-m(X, \theta))^{2}\right]
$$

is the expected squared error. This expresses the parameter as a function of the distribution of $(Y, X)$.

**Note (addendum).** Mathematical completion: For arbitrary $\theta \in \Theta$, $S(\theta) = 𝔼[(Y - m(X, \theta))^{2}]$ is always well-defined in $[0, +\infty]$ when $x \mapsto m(x, \theta)$ is Borel measurable, and is finite if and only if $𝔼[m(X, \theta)^{2}] \lt \infty$ (under $𝔼[Y^{2}] \lt \infty$ and correct specification $m(X, \theta _ {0}) = 𝔼[Y \mid X]$ a.s., `Theorem 2.5` and `Theorem 2.6` ensure $𝔼[e^{2}] \lt \infty$ and $𝔼[m(X, \theta _ {0})^{2}] \le 𝔼[Y^{2}] \lt \infty$, while if $𝔼[m(X, \theta)^{2}] = +\infty$ Minkowski's inequality forces $S(\theta) = +\infty \gt S(\theta _ {0}){}$). For any $\theta \in \Theta$ with $𝔼[m(X, \theta)^{2}] \lt \infty$, set $\Delta(X, \theta) := m(X, \theta _ {0}) - m(X, \theta) \in L^{2}(P)$; then $e\Delta(X, \theta) \in L^{1}(P)$ by `Result (Cauchy-Schwarz Inequality B.32)`, and `Theorem 2.2` plus `Theorem 2.3` give $𝔼[e\Delta(X, \theta)] = 𝔼[𝔼[e \mid X]\Delta(X, \theta)] = 0$. Expanding $(Y - m(X, \theta))^{2} = (e + \Delta(X, \theta))^{2}$ yields the exact $L^{2}$-orthogonal decomposition $S(\theta) = 𝔼[e^{2}] + 𝔼[(m(X, \theta _ {0}) - m(X, \theta))^{2}] \ge S(\theta _ {0})$ (matching `Theorem 2.7`), with strict inequality $S(\theta) \gt S(\theta _ {0})$ for all $\theta \ne \theta _ {0}$ if and only if $ℙ[m(X, \theta) \ne m(X, \theta _ {0})] \gt 0$ for all $\theta \ne \theta _ {0}$.

**Note.** Under correct specification and $𝔼[Y^{2}] \lt \infty$, the best mean-squared predictor property of the conditional expectation implies that the true parameter $\theta _ {0}$ minimizes $S(\theta)$ over $\Theta$ as in (23.5). Section 23.2 Identification. Source passage: Ch_23/Ch_23.md, lines 77-89; manuscript p. 773-774.
