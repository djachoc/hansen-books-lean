[Probability and Statistics: records](../README.md) / [`ch12`](README.md)

### Procedure (12.2 numerical Hessian)

**Depends on:** Definition (12.2 Hessian), Definition (12.2 gradient), Definition (12.2 numerical derivative)

**Statement.**
The Hessian can be written as the first derivative of $g(x)$. Thus

$$
    𝑯(x)=\frac{\partial}{\partial x^{\prime}} g(x)=\left(\begin{array}{cc}
    \frac{\partial}{\partial x _ {1}} g(x) & \frac{\partial}{\partial x _ {2}} g(x)
    \end{array}\right) .
$$

If the gradient can be calculated algebraically then each derivative vector $\frac{\partial}{\partial 𝒙^{\prime}} g _ {j}(x)$ can be calculated by applying numerical derivatives to the gradient. Doing so, $𝑯(x)$ can be calculated using $m(m+1)$ function evaluations.

If the gradient is not calculated algebraically then the Hessian can be calculated numerically. When $m=2$ a numerical approximation to the Hessian is obtain by taking a numerical derivative of the numerical gradient approximation:

$$
    𝑯(x, \epsilon)=\left(\begin{array}{cc}
    \frac{g _ {1}\left(x _ {1}+\epsilon, x _ {2}, \epsilon\right)-g _ {1}\left(x _ {1}, x _ {2}, \epsilon\right)}{\epsilon} & \frac{g _ {2}\left(x _ {1}+\epsilon, x _ {2}, \epsilon\right)-g _ {2}\left(x _ {1}, x _ {2}, \epsilon\right)}{\epsilon} \cr
    \frac{g _ {1}\left(x _ {1}, x _ {2}+\epsilon, \epsilon\right)-g _ {1}\left(x _ {1}, x _ {2}, \epsilon\right)}{\epsilon} & \frac{g _ {2}\left(x _ {1}, x _ {2}+\epsilon, \epsilon\right)-g _ {2}\left(x _ {1}, x _ {2}, \epsilon\right)}{\epsilon}
    \end{array}\right)
$$

To numerically evaluate an $m \times m$ Hessian requires ${2} m(m+1)$ function evaluations. If $m$ is large and $f(x)$ slow to compute then this can be computationally costly.

**Note (addendum).** Mathematical completion: Under the column-vector convention $g(x) \in ℝ^{m}$, the first display specializes to $m = 2$ on its right-hand side; for general $m$, $[\frac{\partial}{\partial x^{\prime}}g(x)] _ {kj} = \frac{\partial g _ {k}}{\partial x _ {j}}(x)$ (`hansen_2022_econometrics :: Definition (A.20 vector derivative)`). When an algebraic gradient $g$ is available, forward-differencing $g$ at $x$ and $x + \epsilon e _ {1}, \dots, x + \epsilon e _ {m}$ requires $m + 1$ gradient calls, and because $[𝑯^{\mathrm{fd}}(x, \epsilon)] _ {kj} = \epsilon^{-1}(g _ {k}(x + \epsilon e _ {j}) - g _ {k}(x))$ is asymmetric by $O(\epsilon)$, standard implementations symmetrize via $\frac{1}{2}(𝑯^{\mathrm{fd}} + (𝑯^{\mathrm{fd}})^{\prime})$. When computed purely from $f$, expanding the second display gives $[𝑯(x, \epsilon)] _ {jk} = \epsilon^{-2}(f(x + \epsilon e _ {j} + \epsilon e _ {k}) - f(x + \epsilon e _ {j}) - f(x + \epsilon e _ {k}) + f(x))$; the stated ${2}m(m + 1)$ count comes from invoking the $(m + 1)$-point routine $g(\cdot, \epsilon)$ twice per coordinate without caching, whereas reusing $f(x)$, $\lbrace f(x + \epsilon e _ {j})\rbrace _ {j=1}^{m}$, and $\lbrace f(x + \epsilon e _ {j} + \epsilon e _ {k})\rbrace _ {1 \le j \le k \le m}$ requires only $\frac{1}{2}(m + 1)(m + 2)$ evaluations and enforces exact symmetry with error $O(\vert\epsilon\vert + u/\epsilon^{2})$ for $f \in C^{3}$ (optimal $\vert\epsilon\vert \asymp u^{1/3}$; Nocedal and Wright (2006, Section 8.1)). For nonsmooth econometric extremum criteria $\widehat{Q} _ {n}(\theta)$ (`hansen_2022_econometrics :: Definition (22.1 m-estimator and criterion function)`), the symmetric four-point difference $(4\varepsilon _ {n}^{2})^{-1}[\widehat{Q} _ {n}(\widehat{\theta} + \varepsilon _ {n}e _ {j} + \varepsilon _ {n}e _ {k}) - \widehat{Q} _ {n}(\widehat{\theta} - \varepsilon _ {n}e _ {j} + \varepsilon _ {n}e _ {k}) - \widehat{Q} _ {n}(\widehat{\theta} + \varepsilon _ {n}e _ {j} - \varepsilon _ {n}e _ {k}) + \widehat{Q} _ {n}(\widehat{\theta} - \varepsilon _ {n}e _ {j} - \varepsilon _ {n}e _ {k})]$ consistently estimates the population Hessian $H$ whenever $\varepsilon _ {n} \to 0$ and $\varepsilon _ {n}\sqrt{n} \to \infty$ (Newey and McFadden (1994, Theorem 7.4)).

**Note.** Section 12.2 Numerical Function Evaluation and Differentiation. Source passage: Ch_12/Ch_12.md, lines 129-148; manuscript p. 252.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (3) Nocedal, Jorge and Stephen J. Wright (2006): *Numerical Optimization*, Second Edition, Springer. · [DOI 10.1007/978-0-387-40065-5](https://doi.org/10.1007/978-0-387-40065-5)
