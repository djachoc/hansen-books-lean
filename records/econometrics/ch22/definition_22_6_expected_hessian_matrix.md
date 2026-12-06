[Econometrics: records](../README.md) / [`ch22`](README.md)

### Definition (22.6 expected Hessian matrix)

**Depends on:** Definition (22.3 population criterion and identification)

**Statement.**
Set

$$
    \begin{aligned}
    𝑸(\theta) & =\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} S(\theta) \cr
    𝑸 & =𝑸\left(\theta _ {0}\right) .
    \end{aligned}
$$

Let $𝒩$ be some neighborhood of $\theta _ {0}$.

**Note (addendum).** Mathematical completion: Defining $𝑸(\theta) = \frac{\partial^{2}}{\partial\theta\partial\theta^{\prime}}S(\theta)$ on an open neighborhood $𝒩$ of $\theta _ {0}$ as the Hessian of the smoothed population criterion $S(\theta) = 𝔼[\rho(Y, X, \theta)]$—rather than $𝔼[\frac{\partial^{2}}{\partial\theta\partial\theta^{\prime}}\rho(Y, X, \theta)]$—is essential for nonsmooth m-estimators (`Theorem 22.5` and `Theorem 22.6`): for least absolute deviations $\rho(Y, X, \theta) = \vert Y - X^{\prime}\theta\vert$ when $e = Y - X^{\prime}\theta _ {0}$ has continuous conditional density $f _ {e \mid X}(\cdot \mid X)$, the sample second derivative vanishes wherever $Y _ {i} \ne X _ {i}^{\prime}\theta$ and fails to exist at ${0}$, yet expectation smooths the kink to yield $𝑸 = 2𝔼[f _ {e \mid X}(0 \mid X)XX^{\prime}] \ne 0$. When $\rho(Y, X, \cdot) \in C^{2}(𝒩)$ a.s. with $\sup _ {\theta \in 𝒩}\Vert\nabla _ {\theta}^{2}\rho(Y, X, \theta)\Vert \le H(Y, X)$ and $𝔼[H(Y, X)] \lt \infty$, the Dominated Convergence Theorem gives $𝑸(\theta) = 𝔼[\nabla _ {\theta}^{2}\rho(Y, X, \theta)]$ and symmetry $𝑸(\theta)^{\prime} = 𝑸(\theta)$.

**Note.** When differentiation and expectation can be interchanged as in the preceding heuristic derivation, $𝑸$ also equals $𝔼[\frac{\partial^2}{\partial\theta\partial\theta'}\rho(Y, X, \theta _ 0)]$ (printed in that display with an extra subscript $i$ as $\rho _ i(Y, X, \theta _ 0){}$). Section 22.6 Asymptotic Distribution. Source passage: Ch_22/Ch_22.md, lines 198-207; manuscript p. 766.
