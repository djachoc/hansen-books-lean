[Econometrics: records](../README.md) / [`ch16`](README.md)

### Definition 16.1

**Depends on:** none

**Statement.**
**Definition 16.1** A vector **Brownian motion** $B(r)$ for $r \geq 0$ is defined by the properties:

1. $B(0)=0$.
2. For any $r, B(r) \sim \mathrm{N}(0, r \Sigma)$.
3. For any $r _ {1} \leq r _ {2}, B\left(r _ {1}\right)$ and $B\left(r _ {2}\right)-B\left(r _ {1}\right)$ are independent.

We call $\Sigma$ the covariance matrix of $B(r)$. If $\Sigma=𝑰 _ {m}$ we say that $B(r)$ is a **standard Brownian motion** and denote it as $W(r)$. It satisfies $B(r)=\Sigma^{1 / 2} W(r)$.

**Note (addendum).** Mathematical completion: Well-posedness requires $\Sigma \in ℝ^{m \times m}$ to be symmetric positive semidefinite ($\Sigma^{\prime} = \Sigma \ge 0$), with $\Sigma^{1/2}$ denoting its unique symmetric positive-semidefinite square root (`Theorem A.4`). Note that Properties 1–3 alone fix only the finite-dimensional Gaussian distributions ($\mathop{\mathrm{cov}}\nolimits(B(r _ {1}), B(r _ {2})) = \min(r _ {1}, r _ {2})\Sigma$); modifying a continuous Brownian motion $B$ at a single independent $\mathrm{Uniform}[0, 1]$ random time $U$ to $B(U) + 1$ preserves Properties 1–3 for every fixed grid $(r _ {1}, \dots, r _ {k})$ while destroying path continuity! A bona fide Brownian motion (Wiener process) additionally requires almost surely continuous sample paths $r \mapsto B(r)$. Existence of a continuous modification follows from Kolmogorov's continuity criterion because for $W(r) \sim \mathrm{N}(0, r𝑰 _ {m})$ and any $r _ {1}, r _ {2} \ge 0$, $𝔼\Vert W(r _ {2}) - W(r _ {1})\Vert^{4} = m(m + 2)\vert r _ {2} - r _ {1}\vert^{2}$, where the exponent ${2 \gt 1}$ guarantees a modification with locally $\gamma$-Hölder continuous paths for every $\gamma \in (0, 1/2)$, and setting $B(r) := \Sigma^{1/2}W(r)$ preserves continuity and Properties 1–3.

**Note.** Defines vector Brownian motion $B(r)$ with covariance matrix $\Sigma$ and standard Brownian motion $W(r)$ with $\Sigma = 𝑰 _ m$ satisfying $B(r) = \Sigma^{1/2} W(r)$. The following paragraph notes that $B(r)$ is almost surely continuous, nowhere differentiable, and also called a Wiener process. Section 16.2 Partial Sum Process and Functional Convergence. Source passage: Ch_16/Ch_16.md, lines 66-72; manuscript p. 551.
