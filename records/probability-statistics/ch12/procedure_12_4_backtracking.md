[Probability and Statistics: records](../README.md) / [`ch12`](README.md)

### Procedure (12.4 backtracking)

**Depends on:** Procedure (12.4 scalar Newton minimization)

**Statement.**
**Backtracking Algorithm**. If the function $f(x)$ has a sharp minimum a Newton iteration can overshoot the minimum. If this leads to an increase in the criterion it may not converge. The backtracking algorithm is a simple adjustment which ensures each iteration reduces the criterion.

The iteration sequence is

$$
    \begin{aligned}
    x _ {i+1} & =x _ {i}-\alpha _ {i} \frac{f^{\prime}\left(x _ {i}\right)}{f^{\prime \prime}\left(x _ {i}\right)} \cr
    \alpha _ {i} & =\frac{1}{2^{j}}
    \end{aligned}
$$

where $j$ is the smallest non-negative integer satisfying

$$
    f\left(x _ {i}-\frac{1}{2^{j}} \frac{f^{\prime}\left(x _ {i}\right)}{f^{\prime \prime}\left(x _ {i}\right)}\right)\lt f\left(x _ {i}\right) .
$$

The scalar $\alpha$ is called a **step-length**. Essentially, try $\alpha=1$; if the criterion is not reduced, sequentially cut $\alpha$ in half until the criterion is reduced.

**Note (addendum).** Mathematical completion: Let $p _ {i} := -f^{\prime}(x _ {i})/f^{\prime\prime}(x _ {i})$ on an open domain where $f$ is differentiable at $x _ {i}$. Existence of a finite non-negative integer $j$ satisfying $f(x _ {i} + 2^{-j}p _ {i}) \lt f(x _ {i})$ (within the domain of $f$) requires both $f^{\prime}(x _ {i}) \ne 0$ (halting first at stationarity; if $f^{\prime}(x _ {i}) = 0$, $f(x _ {i} + 2^{-j}p _ {i}) = f(x _ {i})$ for all $j \ge 0$) and $f^{\prime\prime}(x _ {i}) \gt 0$ (or replacing $f^{\prime\prime}(x _ {i})$ by $\max(\vert f^{\prime\prime}(x _ {i})\vert, \delta) \gt 0$), so that $f^{\prime}(x _ {i})p _ {i} = -(f^{\prime}(x _ {i}))^{2}/f^{\prime\prime}(x _ {i}) \lt 0$ and $f(x _ {i} + 2^{-j}p _ {i}) = f(x _ {i}) + 2^{-j}f^{\prime}(x _ {i})p _ {i} + o(2^{-j}) \lt f(x _ {i})$ for all sufficiently large $j$ (whereas if $f^{\prime\prime}(x _ {i}) \lt 0$ and $f^{\prime}(x _ {i}) \ne 0$, $p _ {i}$ is an ascent direction). Furthermore, mere strict decrease $f(x _ {i+1}) \lt f(x _ {i})$ allows infinitely many exponentially tiny decreases to stall away from a stationary point (Nocedal and Wright (2006, Section 3.1)); global convergence replaces strict decrease by the Armijo sufficient-decrease condition $f(x _ {i} + 2^{-j}p _ {i}) \le f(x _ {i}) + c _ {1}2^{-j}f^{\prime}(x _ {i})p _ {i}$ for a fixed $c _ {1} \in (0, 1)$ (Armijo (1966)), which likewise terminates in finitely many halvings whenever $f^{\prime}(x _ {i})p _ {i} \lt 0$.

**Note.** Section 12.4 Minimization in One Dimension. Source passage: Ch_12/Ch_12.md, lines 289-306; manuscript p. 256.

**Note (references).** (1) Armijo, Larry (1966): “Minimization of functions having Lipschitz continuous first partial derivatives,” *Pacific Journal of Mathematics*, 16, 1-3. · [DOI 10.2140/pjm.1966.16.1](https://doi.org/10.2140/pjm.1966.16.1) (2) Nocedal, Jorge and Stephen J. Wright (2006): *Numerical Optimization*, Second Edition, Springer. · [DOI 10.1007/978-0-387-40065-5](https://doi.org/10.1007/978-0-387-40065-5)
