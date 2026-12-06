[Econometrics: records](../README.md) / [`ch23`](README.md)

### Assumption 23.2

**Depends on:** Definition (23.1 nonlinear regression model), Definition (23.4 linearized regressor and asymptotic variance matrices)

**Regime.** Correct specification $𝔼[e \mid X] = 0$; $𝔼[Y^{4}] \lt \infty$; twice differentiability and fourth-moment bounds on $m$, $m _ {\theta}$, $m _ {\theta \theta}$ in a neighborhood $𝒩$ of interior point $\theta _ {0} \in \Theta$; positive definite design matrix $𝑸 = 𝔼[m _ {\theta i} m _ {\theta i}^{\prime}] \gt 0$.

**Statement.**
**Assumption 23.2** For some neighborhood $𝒩$ of $\theta _ {0}$,

1. $𝔼[e \mid X]=0$.
2. $𝔼\left[Y^{4}\right]\lt\infty$.
3. $m(x, \theta)$ and $m _ {\theta}(X, \theta)$ are differentiable in $\theta \in 𝒩$.
4. $𝔼\vert m(X, \theta)\vert^{4}\lt\infty, 𝔼\left\Vert m _ {\theta}(X, \theta)\right\Vert^{4}\lt\infty$, and $𝔼\left\Vert m _ {\theta \theta}(X, \theta)\right\Vert^{4}\lt\infty$ for $\theta \in 𝒩$.
5. $𝑸=𝔼\left[m _ {\theta i} m _ {\theta i}^{\prime}\right]\gt0$.
6. $\theta _ {0}$ is in the interior of $\Theta$.

**Note (addendum).** Mathematical completion: Pointwise fourth-moment finiteness *for each fixed* $\theta \in 𝒩$ as literally printed in Part 4 is insufficient to justify dominated differentiation under $𝔼[\cdot]$ in (23.10), continuity of $𝑸(\theta)$, or the uniform local $L^{2}$-Lipschitz score envelope $B(Y, X)$ required by `Theorem 22.4` Condition 4 (for $X \sim \mathrm{Uniform}(0, 1)$, $𝒩 = (-1, 1)$, $\theta _ {0} = 0$, and smooth bump $m(x, \theta) = x^{9}\phi((\theta - x)/x^{5})$ with $\phi \in C _ {c}^{\infty}((-1, 1))$ and $\phi''(0) \ne 0$, every fixed $\theta \in 𝒩$ yields bounded derivatives with finite fourth moments, yet $\sup _ {\vert\theta\vert \lt \delta}\vert m _ {\theta\theta}(X, \theta)\vert \ge X^{-1}\vert\phi''(0)\vert \notin L^{1}$ for every ${\delta \gt 0}$). For Lean-4 formalization, strengthen Parts 3–4 on an open ball $B(\theta _ {0}, r _ {0})$ with compact closure $\overline{B}(\theta _ {0}, r _ {0}) \subset 𝒩 \cap \mathop{\mathrm{int}}\nolimits(\Theta)$ so that $\theta \mapsto m(X, \theta)$ is $C^{2}(\overline{B}(\theta _ {0}, r _ {0}))$ a.s. and the local supremum envelopes $M _ {0}(X) := \sup _ {\theta \in \overline{B}(\theta _ {0}, r _ {0})}\vert m(X, \theta)\vert$, $M _ {1}(X) := \sup _ {\theta \in \overline{B}(\theta _ {0}, r _ {0})}\Vert m _ {\theta}(X, \theta)\Vert$, and $M _ {2}(X) := \sup _ {\theta \in \overline{B}(\theta _ {0}, r _ {0})}\Vert m _ {\theta\theta}(X, \theta)\Vert$ satisfy $𝔼[M _ {0}(X)^{4} + M _ {1}(X)^{4} + M _ {2}(X)^{4}] \lt \infty$. Also note that dropping Part 5 ($𝑸 \gt 0$) breaks $\sqrt{n}$-normality even under global identification ($Y _ {i} = \theta^{3} + e _ {i}$, $e _ {i} \stackrel{\text{i.i.d.}}{\sim} \mathrm{N}(0, 1)$ at $\theta _ {0} = 0$ has $𝑸 = 0$ and $n^{1/6}\widehat{\theta} \xrightarrow{d} \mathrm{N}(0, 1)^{1/3}$), while dropping Part 6 ($\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta){}$) produces non-normal boundary projections ($Y _ {i} = \theta + e _ {i}$ on $\Theta = [0, 1]$ at $\theta _ {0} = 0$ gives $\sqrt{n}\widehat{\theta} \xrightarrow{d} \max(\mathrm{N}(0, 1), 0){}$).

**Note.** Part 1 imposes correct specification; Part 5 requires the linearized regressor $m _ {\theta i}$ to have a positive definite second-moment matrix $𝑸$; Part 6 requires $\theta _ {0}$ to lie in the interior of $\Theta$. Section 23.4 Asymptotic Distribution. Source passage: Ch_23/Ch_23.md, lines 173-180; manuscript p. 777.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch23/NonlinearLeastSquares.lean#L82-L100)
