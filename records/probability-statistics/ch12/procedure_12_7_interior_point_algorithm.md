[Probability and Statistics: records](../README.md) / [`ch12`](README.md)

### Procedure (12.7 interior point algorithm)

**Depends on:** Definition (12.7 inequality-constrained minimum), Procedure (12.7 Lagrange multiplier method)

**Statement.**
The modern solution is the **interior point algorithm**. This works by first introducing slack coefficients $w _ {j}$ which satisfy

$$
    \begin{aligned}
    g _ {j}(x) & =w _ {j} \cr
    w _ {j} & \geq 0 .
    \end{aligned}
$$

The second step is to enforce the nonnegative constraints by a logarithmic barrier with a Lagrange multiplier constraint. For some small ${\mu\gt0}$ the consider the penalized criterion

$$
    f(x, w)=f(x)-\mu \sum _ {j=1}^{J} \log w _ {j} .
$$

subject to the constraint $g(x)=w$. This problem in turn can be written using the Lagrangian

$$
    ℒ(x, w, \lambda)=f(x)-\mu \sum _ {j=1}^{J} \log w _ {j}-\lambda^{\prime}(g(x)-w) .
$$

The solution $\left(x _ {0}, w _ {0}, \lambda _ {0}\right)$ are the stationary points of $ℒ(x, w, \lambda)$. This problem is sollved using the methods for equality constraints.

**Note (addendum).** Mathematical completion: The logarithmic barrier $-\mu\sum _ {j=1}^{J}\log w _ {j}$ is finite only on the strict interior $w _ {j} \gt 0$ (not $w _ {j} \ge 0$), requiring a strictly feasible region $\lbrace x : g _ {j}(x) \gt 0\nobreakspace\forall j = 1, \dots, J\rbrace \ne \emptyset$. Moreover, for a *fixed* ${\mu \gt 0}$, a stationary point $(x _ {\mu}, w _ {\mu}, \lambda _ {\mu})$ of $ℒ(x, w, \lambda)$ solves the perturbed KKT (*central-path*) system $\nabla f(x) - 𝑱 _ {g}(x)^{\prime}\lambda = 0$, $g(x) - w = 0$, and $-\mu w _ {j}^{-1} + \lambda _ {j} = 0 \iff w _ {j}\lambda _ {j} = \mu$ with $w _ {j} \gt 0$ and $\lambda _ {j} \gt 0$ ($j = 1, \dots, J$), rather than the exact constrained minimum $(x _ {0}, w _ {0}, \lambda _ {0})$ where active constraints satisfy $w _ {0,j} = 0$. A complete primal-dual interior-point method (Nocedal and Wright (2006, Chapter 19)) solves these equations along a decreasing sequence of barrier parameters $\mu _ {k} \downarrow 0$ while keeping $(w, \lambda) \gt 0$ via damped Newton steps; when $f$ is convex, $g _ {1}, \dots, g _ {J}$ are concave, and Slater's condition holds, each central-path point satisfies Lagrangian duality gap $\sum _ {j=1}^{J}\lambda _ {\mu,j}w _ {\mu,j} = J\mu$, yielding the explicit suboptimality bound $0 \le f(x _ {\mu}) - f(x _ {0}) \le J\mu \to 0$ as ${\mu \downarrow 0}$ (Boyd and Vandenberghe (2004, Section 11.2); linear-programming interior-point methods are the standard large-sample solver for quantile regression, `hansen_2022_econometrics :: Definition (24.6 quantile regression estimator)`).

**Note.** Section 12.7 Constrained Optimization. Source passage: Ch_12/Ch_12.md, lines 664-685; manuscript p. 267.

**Note (references).** (1) Boyd, Stephen and Lieven Vandenberghe (2004): *Convex Optimization*, Cambridge University Press. · [DOI 10.1017/cbo9780511804441](https://doi.org/10.1017/cbo9780511804441) · [ISBN 0-521-83378-7](https://openlibrary.org/books/OL7765726M) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Nocedal, Jorge and Stephen J. Wright (2006): *Numerical Optimization*, Second Edition, Springer. · [DOI 10.1007/978-0-387-40065-5](https://doi.org/10.1007/978-0-387-40065-5)
