[Probability and Statistics: records](../README.md) / [`ch12`](README.md)

### Procedure (12.6 trust-region minimization)

**Depends on:** Procedure (12.6 multivariate Newton minimization), Procedure (12.6 BFGS)

**Statement.**
**Trust-region method**. This is a a modern modification of Newton and quasi-Newton search. The primary modification is that it uses a local (rather than global) quadratic approximation.

Recall that the Newton rule minimizes the Taylor series approximation

$$
    f(x) \simeq f\left(x _ {i}\right)+g _ {i}^{\prime}\left(x-x _ {i}\right)+\frac{1}{2}\left(x-x _ {i}\right)^{\prime} 𝑯 _ {i}\left(x-x _ {i}\right) . \qquad (12.4)
$$

The BFGS algorithm is the same with $𝑩 _ {i}$ replacing $𝑯 _ {i}$. While the Taylor series approximation (12.4) only has local validity, Newton and BFGS iteration effectively treat (12.4) as a global approximation.

The trust-region method acknowledges that (12.4) is a local approximation. Assume that (12.4) using either $𝑯 _ {i}$ or $𝑩 _ {i}$ is a trustworthy approximation in a neighborhood of $x _ {i}$

$$
    \left(x-x _ {i}\right)^{\prime} 𝑫\left(x-x _ {i}\right) \leq \Delta \qquad (12.5)
$$

where $𝑫$ is a diagonal scaling matrix and $\Delta$ a trust region constant. The subsequent iteration is the value of $x$ which minimizes (12.4) subject to the constraint (12.5) (implementation is discussed below). Imposing the constraint (12.5) is similar in concept to a step-length calculation for the Newton method but is quite different in practice.

Implementation of the minimization step (12.4)-(12.5) can be achieved as follows. First, solve for the standard Newton step $x _ {\ast}=x _ {i}-𝑯 _ {i}^{-1} g _ {i}$. If $x _ {\ast}$ satisfies (12.5) then $x _ {i+1}=x _ {\ast}$. If not, write the minimization problem using the Lagrangian

$$
    ℒ(x, \alpha)=f\left(x _ {i}\right)+g _ {i}^{\prime}\left(x-x _ {i}\right)+\frac{1}{2}\left(x-x _ {i}\right)^{\prime} 𝑯 _ {i}\left(x-x _ {i}\right)+\frac{\alpha}{2}\left(\left(x-x _ {i}\right)^{\prime} 𝑫\left(x-x _ {i}\right)-\Delta\right) .
$$

Given $\alpha$ the first order condition for $x$ is

$$
    x(\alpha)=x _ {i}-\left(𝑯 _ {i}+\alpha 𝑫\right)^{-1} g _ {i} .
$$

The Lagrange multiplier $\alpha$ is selected so that the constraint is exactly satisified, hence

$$
    \Delta=\left(x(\alpha)-x _ {i}\right)^{\prime} 𝑫\left(x(\alpha)-x _ {i}\right)=g _ {i}^{\prime}\left(𝑯 _ {i}+\alpha 𝑫\right)^{-1} 𝑫\left(𝑯 _ {i}+\alpha 𝑫\right)^{-1} g _ {i} .
$$

The solution $\alpha$ can be found by one-dimensional root finding. An approximate solution can also be substituted.

The scaling matrix $𝑫$ should be selected so that the parameters are treated symmetrically by the constraint (12.5). A reasonable choice is to set the diagonal elements to be proportional to the inverse of the square of the range of each parameter.

The trust-region method is a major improvement over previous-generation Newton methods. It is a standard implementation choice in contemporary optimization software.

**Proof.**
The idea is that we "trust" the quadratic aproximation only in a neighborhood of where it is calculated. Imposing a trust region constraint also prevents the algorithm from moving too quickly across iterations. This can be especially valuable when minimizing erratic functions.

The choice of $\Delta$ affects the speed of convergence. A small $\Delta$ leads to better quadratic approximations but small step sizes and consequently a large number of iterations. A large $\Delta$ can lead to larger steps and thus fewer iterations, but also can lead to poorer quadratic approximations and consequently erratic iterations. Standard implementations of trust-region iteration modify $\Delta$ across iterations by increasing $\Delta$ if the decrease in $f(x)$ between two iterations is close to that predicted by the quadratic approximation (12.4), and decreasing $\Delta$ if the decrease in $f(x)$ between two iterations is small relative to that predicted by the quadratic approximation. We discuss this below.

**Note (addendum).** Mathematical completion: Well-posedness of the ellipsoidal trust region (12.5) requires ${\Delta \gt 0}$ and $𝑫$ diagonal with strictly positive entries ($𝑫 \gt 0$). Critically, the printed implementation — accepting the unconstrained Newton step $x _ {\ast} = x _ {i} - 𝑯 _ {i}^{-1}g _ {i}$ whenever it satisfies (12.5) and otherwise solving the boundary equation for $\alpha$ — is valid *only when* $𝑯 _ {i} \gt 0$: if $𝑯 _ {i}$ is negative definite or indefinite (e.g., $m = 1$, $H _ {i} = -2$, $D = 1$, $\Delta = 1$, $g _ {i} = 1$), $x _ {\ast} = x _ {i} + 0.5$ satisfies $(x _ {\ast} - x _ {i})^{2} = 0.25 \le \Delta$ yet *maximizes* (12.4), and the secular equation has multiple roots. By the exact trust-region optimality theorem (Moré and Sorensen (1983, Theorem 2.1); Nocedal and Wright (2006, Theorem 4.1); cf. quadratic-constraint ridge duality in `hansen_2022_econometrics :: Result (29.5 dual constrained ridge minimization)`), $x _ {i+1} = x _ {i} + p^{\ast}$ globally minimizes (12.4) subject to (12.5) if and only if $p^{\ast\prime}𝑫p^{\ast} \le \Delta$ and there exists ${\alpha \ge 0}$ such that $(𝑯 _ {i} + \alpha 𝑫)p^{\ast} = -g _ {i}$, $\alpha(p^{\ast\prime}𝑫p^{\ast} - \Delta) = 0$, *and* $𝑯 _ {i} + \alpha 𝑫 \ge 0$. Diagonalizing $\widetilde{𝑯} _ {i} := 𝑫^{-1/2}𝑯 _ {i}𝑫^{-1/2} = \sum _ {k=1}^{m}\tilde{\lambda} _ {k}\tilde{q} _ {k}\tilde{q} _ {k}^{\prime}$ (Horn and Johnson (2012, Theorem 4.1.5)) shows $\phi(\alpha) := g _ {i}^{\prime}(𝑯 _ {i} + \alpha 𝑫)^{-1}𝑫(𝑯 _ {i} + \alpha 𝑫)^{-1}g _ {i} = \sum _ {k=1}^{m}\frac{(\tilde{q} _ {k}^{\prime}𝑫^{-1/2}g _ {i})^{2}}{(\tilde{\lambda} _ {k} + \alpha)^{2}}$ is strictly decreasing on $(\max(0, -\tilde{\lambda} _ {\min}), \infty)$, yielding a unique root $\alpha$ except in the degenerate \"hard case\" where $𝑫^{-1/2}g _ {i} \perp \ker(\widetilde{𝑯} _ {i} - \tilde{\lambda} _ {\min}𝑰 _ {m})$ and $\lim _ {\alpha \downarrow -\tilde{\lambda} _ {\min}}\phi(\alpha) \lt \Delta$ (resolved by adding a $\tilde{\lambda} _ {\min}$-null vector to reach the boundary).

**Note.** The two intervening paragraphs explain the use of a local quadratic model and the effect of the trust-region size. Section 12.6 Minimization in Multiple Dimensions. Source passage: Ch_12/Ch_12.md, lines 531-547, 553-573, 589-589; proof lines 549-551; manuscript p. 263-264.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (3) Moré, Jorge J. and Danny C. Sorensen (1983): “Computing a trust region step,” *SIAM Journal on Scientific and Statistical Computing*, 4, 553-572. · [DOI 10.1137/0904038](https://doi.org/10.1137/0904038) (4) Nocedal, Jorge and Stephen J. Wright (2006): *Numerical Optimization*, Second Edition, Springer. · [DOI 10.1007/978-0-387-40065-5](https://doi.org/10.1007/978-0-387-40065-5)
