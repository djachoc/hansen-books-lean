[Econometrics: records](../README.md) / [`ch22`](README.md)

### Definition (22.6 score functions)

**Depends on:** Definition (22.1 m-estimator and criterion function), Definition (22.3 population criterion and identification)

**Statement.**
Define

$$
    \begin{aligned}
    \psi(Y, X, \theta) & =\frac{\partial}{\partial \theta} \rho(Y, X, \theta) \cr
    \bar{\psi} _ {n}(\theta) & =\frac{\partial}{\partial \theta} S _ {n}(\theta) \cr
    \psi(\theta) & =\frac{\partial}{\partial \theta} S(\theta) .
    \end{aligned}
$$

Also define $\psi _ {i}(\theta)=\psi\left(Y _ {i}, X _ {i}, \theta\right)$ and $\psi _ {i}=\psi _ {i}\left(\theta _ {0}\right)$.

**Note (addendum).** Mathematical completion: For $\theta \in ℝ^{k}$, $\psi(Y, X, \theta)$, $\bar{\psi} _ {n}(\theta)$, and $\psi(\theta)$ are $k \times 1$ column gradient vectors defined on an open neighborhood $𝒩 \subset \Theta$ of $\theta _ {0}$. While $\bar{\psi} _ {n}(\theta) = n^{-1}\sum _ {i=1}^{n}\psi _ {i}(\theta)$ holds by linearity whenever each $\rho _ {i}$ is differentiable at $\theta$, the interchange $\psi(\theta) = \frac{\partial}{\partial\theta}𝔼[\rho(Y, X, \theta)] = 𝔼[\psi(Y, X, \theta)]$ (used in (22.3) and in centering $v _ {n}(\theta) = \sqrt{n}(\bar{\psi} _ {n}(\theta) - \psi(\theta))$ in `Theorem 22.4`) requires dominated differentiability: if $\theta \mapsto \rho(Y, X, \theta)$ is locally Lipschitz on $𝒩$ with $\vert\rho(Y, X, \theta _ {1}) - \rho(Y, X, \theta _ {2})\vert \le M(Y, X)\Vert\theta _ {1} - \theta _ {2}\Vert$ ($𝔼[M(Y, X)] \lt \infty$) and is differentiable at $\theta$ with probability one, the Mean Value Theorem and Dominated Convergence Theorem yield $\psi(\theta) = 𝔼[\psi(Y, X, \theta)]$.

**Note.** Section 22.6 Asymptotic Distribution. Source passage: Ch_22/Ch_22.md, lines 147-157; manuscript p. 765.
