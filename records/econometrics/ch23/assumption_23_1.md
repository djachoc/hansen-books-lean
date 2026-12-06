[Econometrics: records](../README.md) / [`ch23`](README.md)

### Assumption 23.1

**Depends on:** Definition (23.1 nonlinear regression model), Definition (23.2 expected squared error)

**Regime.** i.i.d. sample $(Y _ {i}, X _ {i})$; $m(X, \theta)$ a.s. continuous on compact $\Theta$; $𝔼[Y^{2}] \lt \infty$; envelope $\vert m(X, \theta)\vert \leq m(X)$ with $𝔼[m(X)^{2}] \lt \infty$; unique minimizer $S(\theta) \gt S(\theta _ {0})$ for $\theta \neq \theta _ {0}$.

**Statement.**
**Assumption 23.1**

1. $\left(Y _ {i}, X _ {i}\right)$ are i.i.d.
2. $m(X, \theta)$ is continuous in $\theta \in \Theta$ with probability one.
3. $𝔼\left[Y^{2}\right]\lt\infty$.
4. $\vert m(X, \theta)\vert \leq m(X)$ with $𝔼\left[m(X)^{2}\right]\lt\infty$.
5. $\Theta$ is compact.
6. For all $\theta \neq \theta _ {0}, S(\theta)\gt S\left(\theta _ {0}\right)$.

**Note (addendum).** Mathematical completion: In `Mathlib`-ready form, `Assumption 23.1` additionally requires $\Theta \subset ℝ^{k}$ to be nonempty compact with $\theta _ {0} \in \Theta$, $x \mapsto m(x, \theta)$ to be Borel measurable for each $\theta \in \Theta$, the dominating function $m(X) \ge 0$ in Part 4 to be measurable with $\sup _ {\theta \in \Theta}\vert m(X, \theta)\vert \le m(X)$ a.s., and Part 2 to hold as *sample-path* continuity $ℙ[\theta \mapsto m(X, \theta) \text{ is continuous on } \Theta] = 1$ (stronger than pointwise continuity at each fixed $\theta$, which holds for $\mathbb{1}\lbrace X \ge \theta\rbrace$ when $X$ is continuous even though every sample path jumps at $\theta = X$). Note that `Assumption 23.1` does *not* assume correct specification $𝔼[e \mid X] = 0$, so `Theorem 23.1` also establishes consistency of $\widehat{\theta} _ {\text{nlls}}$ for the pseudo-true minimizer $\theta _ {0}$ under misspecification whenever Part 6 holds; under correct specification $m(X, \theta _ {0}) = 𝔼[Y \mid X]$ a.s., Part 6 is equivalent to $ℙ[m(X, \theta) \ne m(X, \theta _ {0})] \gt 0$ for all $\theta \in \Theta \setminus \lbrace\theta _ {0}\rbrace$.

**Note.** Part 5 (compactness of $\Theta$) simplifies the consistency proof; Part 6 requires $\theta _ {0}$ to uniquely minimize $S(\theta)$. Section 23.4 Asymptotic Distribution. Source passage: Ch_23/Ch_23.md, lines 156-163; manuscript p. 777.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch23/NonlinearLeastSquares.lean#L22-L40)
