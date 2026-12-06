[Probability and Statistics: records](../README.md) / [`ch12`](README.md)

### Procedure (12.6 conjugate gradient)

**Depends on:** Definition (12.2 gradient), Definition (12.4 line search)

**Statement.**
**Conjugate Gradient**. A modification of gradient descent, this method is appropriate for differentiable functions and designed for convex functions. The iteration sequence is

$$
    \begin{aligned}
    g _ {i} & =\frac{\partial}{\partial x} f\left(x _ {i}\right) \cr
    \beta _ {i} & =\frac{\left(g _ {i}-g _ {i-1}\right)^{\prime} g _ {i}}{g _ {i-1}^{\prime} g _ {i-1}} \cr
    d _ {i} & =-g _ {i}+\beta _ {i} d _ {i-1} \cr
    \alpha _ {i} & =\underset{\alpha}{\mathop{\mathrm{argmin}}\nolimits} f\left(x _ {i}+\alpha d _ {i}\right) \cr
    x _ {i+1} & =x _ {i}+\alpha _ {i} d _ {i}
    \end{aligned}
$$

with $\beta _ {1}=0$. The sequence $\beta _ {i}$ introduces an acceleration. The algorithm requires first derivatives and a starting value.

It can converge with fewer iterations than steepest descent, but can fail when $f(x)$ is not convex.

**Note (addendum).** Mathematical completion: The displayed formula $\beta _ {i} = (g _ {i} - g _ {i-1})^{\prime}g _ {i}/(g _ {i-1}^{\prime}g _ {i-1})$ is the Polak–Ribière nonlinear conjugate-gradient update, which requires halting whenever $g _ {i-1} = 0$ to avoid division by zero (and restricting the line search to ${\alpha \ge 0}$ when $d _ {i}$ is a descent direction). On a strictly convex quadratic $f(x) = \frac{1}{2}x^{\prime}𝑨x - b^{\prime}x + c$ ($𝑨 \gt 0$) with exact line search ($g _ {i}^{\prime}d _ {i-1} = 0$ and $g _ {i}^{\prime}g _ {i-1} = 0$, so Polak–Ribière coincides with Fletcher–Reeves $\beta _ {i}^{\mathrm{FR}} = \Vert g _ {i}\Vert _ {2}^{2}/\Vert g _ {i-1}\Vert _ {2}^{2}$), the directions are mutually $𝑨$-conjugate ($d _ {i}^{\prime}𝑨d _ {j} = 0$ for $i \ne j$) and find the exact minimizer in at most $m$ iterations (Nocedal and Wright (2006, Theorem 5.2)). On general smooth non-quadratic functions, however, inexact line search can yield $g _ {i}^{\prime}d _ {i} \gt 0$ (not a descent direction), and Powell (1984) proved that unmodified Polak–Ribière can cycle indefinitely without converging even under exact line search; global convergence $\liminf _ {i \to \infty}\Vert g _ {i}\Vert _ {2} = 0$ is restored by truncating $\beta _ {i}^{+} = \max(\beta _ {i}, 0)$ (resetting to steepest descent when $\beta _ {i} \lt 0$) and enforcing strong Wolfe line-search conditions (Gilbert and Nocedal (1992, Theorem 4.3)).

**Note.** Section 12.6 Minimization in Multiple Dimensions. Source passage: Ch_12/Ch_12.md, lines 416-430; manuscript p. 260.

**Note (references).** (1) Gilbert, Jean Charles and Jorge Nocedal (1992): “Global convergence properties of conjugate gradient methods for optimization,” *SIAM Journal on Optimization*, 2, 21-42. · [DOI 10.1137/0802003](https://doi.org/10.1137/0802003) (2) Nocedal, Jorge and Stephen J. Wright (2006): *Numerical Optimization*, Second Edition, Springer. · [DOI 10.1007/978-0-387-40065-5](https://doi.org/10.1007/978-0-387-40065-5) (3) Powell, M. J. D. (1984): “Nonconvex minimization calculations and the conjugate gradient method,” in D. F. Griffiths (editor) *Numerical Analysis*, Lecture Notes in Mathematics 1066, 122-141, Springer. · [DOI 10.1007/bfb0099521](https://doi.org/10.1007/bfb0099521)
