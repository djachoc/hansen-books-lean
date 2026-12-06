[Probability and Statistics: records](../README.md) / [`ch07`](README.md)

### Procedure (7.2 showing convergence to zero)

**Depends on:** Definition 7.1

**Statement.**
In general, to show that a sequence $a _ {n}$ converges to 0, the proof technique is as follows: Fix ${\delta\gt0}$. Find $n _ {\delta}$ such that $\left\vert a _ {n}\right\vert \leq \delta$ for $n \geq n _ {\delta}$. If this can be done for any $\delta$ then $a _ {n}$ converges to 0 . Often the solution for $n _ {\delta}$ is found by setting $\left\vert a _ {n}\right\vert=\delta$ and solving for $n$.

**Note (addendum).** Mathematical completion: Solving $\vert a _ {n}\vert = \delta$ directly for $n$ produces a valid threshold $n _ {\delta}$ only when $\vert a _ {n}\vert$ is monotonically non-increasing; for oscillating sequences (such as `Example (7.2 Example 3)`), one first bounds $\vert a _ {n}\vert \le g(n)$ for $n \ge N _ {0}$ by a continuous strictly decreasing upper envelope $g : [N _ {0}, \infty) \to (0, \infty)$ satisfying $\lim _ {x \to \infty} g(x) = 0$, and then sets $n _ {\delta} = g^{-1}(\delta)$ when $0 \lt \delta \lt g(N _ {0})$ and $n _ {\delta} = N _ {0}$ when $\delta \ge g(N _ {0})$ (where $g(x) = \delta$ has no root on $[N _ {0}, \infty)$ but $\vert a _ {n}\vert \le g(N _ {0}) \le \delta$ already holds for all $n \ge N _ {0}$).

**Note.** Section 7.2 Asymptotic Limits. Source passage: Ch_07/Ch_07.md, lines 37-37; manuscript p. 150.
