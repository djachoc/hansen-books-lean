[Probability and Statistics: records](../README.md) / [`ch12`](README.md)

### Procedure (12.6 multivariate Newton minimization)

**Depends on:** Definition (12.2 gradient), Definition (12.2 Hessian), Definition (12.4 line search), Procedure (12.4 backtracking)

**Statement.**
**Newton's Method**. This method is appropriate for smooth (second order differentiable) convex functions with a single local minimum.

This suggests the iteration rule

$$
    x _ {i+1}  =x _ {i}-\alpha _ {i} d _ {i}
$$

$$
    \alpha _ {i}  =\underset{\alpha}{\mathop{\mathrm{argmin}}\nolimits} f\left(x _ {i}+\alpha d _ {i}\right) . \qquad (12.3)
$$

The vector $d$ is called the **direction** and the scalar $\alpha$ is called the **step-length**. The Newton method iterates this equation until convergence. A simple (classic) Newton rule sets the step-length as $\alpha _ {i}=1$ but this is generally not recommended. The optimal step-length (12.3) can be replaced by the backtracking algorithm to produce an approximation which reduces (but only approximately minimizes) the criterion at each iteration.

The method requires a starting value $x _ {1}$ and algorithms to calculate the first and second derivatives.

The Newton rule is sensitive to non-convex functions $f(x)$. If the Hessian $𝑯$ is not positive definite the updating rule will push the iteration in the wrong direction and can cause convergence failure. Nonconvexity can easily arise when $f(x)$ is complicated and multi-dimensional. Newton's method can be modified to eliminate this situation by forcing $𝑯$ to be positive semi-definite.

The advantage of Newton's method is that it can converge in a small number of iterations when $f(x)$ is convex. However, when $f(x)$ is not convex the method can fail to converge. Computation cost can be high when numerical second derivatives are used and $m$ is large. Consequently, the Newton method is not typically used in large dimensional problems.

**Proof.**
Let $x _ {i}$ be the current iteration. By a Taylor approximation of $f(x)$ about $x _ {i}$

$$
    f(x)  \simeq f\left(x _ {i}\right)+g _ {i}^{\prime}\left(x-x _ {i}\right)+\frac{1}{2}\left(x-x _ {i}\right)^{\prime} 𝑯 _ {i}\left(x-x _ {i}\right)  \qquad (12.2)
$$

$$
    \begin{aligned}
    g _ {i} & =\frac{\partial}{\partial x} f\left(x _ {i}\right) \cr
    𝑯 _ {i} & =\frac{\partial^{2}}{\partial x \partial x^{\prime}} f\left(x _ {i}\right) .
    \end{aligned}
$$

The right side of (12.2) is a quadratic in the vector $x$. The quadratic is minimized (when $𝑯 _ {i}\gt0$ ) at the unique solution

$$
    \begin{aligned}
    x & =x _ {i}-d _ {i} \cr
    d _ {i} & =𝑯 _ {i}^{-1} g _ {i} .
    \end{aligned}
$$

**Note (printed slip).** Equation (12.3) chooses the step using xᵢ + αdᵢ where the update directly above it requires xᵢ − αdᵢ.

**Note (addendum).** Mathematical completion: For $f$ twice Fréchet differentiable at $x _ {i} \in \mathop{\mathrm{int}}\nolimits(\Theta)$ with symmetric positive definite Hessian $𝑯 _ {i} \gt 0$ (`Definition (A.11 positive definite matrix and matrix ordering)`), completing the square in (12.2) gives $q _ {i}(x) = f(x _ {i}) - \frac{1}{2}g _ {i}^{\prime}𝑯 _ {i}^{-1}g _ {i} + \frac{1}{2}(x - (x _ {i} - 𝑯 _ {i}^{-1}g _ {i}))^{\prime}𝑯 _ {i}(x - (x _ {i} - 𝑯 _ {i}^{-1}g _ {i}))$, confirming $x = x _ {i} - d _ {i}$ ($d _ {i} = 𝑯 _ {i}^{-1}g _ {i}$, computed in practice by solving $𝑯 _ {i}d _ {i} = g _ {i}$ via Cholesky factorization rather than explicit matrix inversion, `hansen_2022_econometrics :: Procedure (A.18 Cholesky solution method for positive definite linear systems)`) as the unique global minimizer of $q _ {i}$; whenever $g _ {i} \ne 0$ and $𝑯 _ {i} \gt 0$, Rayleigh's bound (Horn and Johnson (2012, Theorem 4.2.2)) gives $g _ {i}^{\prime}(-d _ {i}) = -g _ {i}^{\prime}𝑯 _ {i}^{-1}g _ {i} \le -\lambda _ {\max}(𝑯 _ {i})^{-1}\Vert g _ {i}\Vert _ {2}^{2} \lt 0$ (strict descent, with ${\alpha \ge 0}$ in $\mathop{\mathrm{argmin}}\nolimits _ {\alpha \ge 0}f(x _ {i} - \alpha d _ {i}){}$). Contrary to the remark about forcing $𝑯$ to be positive *semi*-definite, positive semidefiniteness alone is insufficient (a singular matrix is non-invertible, and a generalized inverse $𝑴 _ {i} \ge 0$ stalls whenever $0 \ne g _ {i} \in \ker 𝑴 _ {i}$); strict positive definiteness $𝑴 _ {i} \ge \delta 𝑰 _ {m} \gt 0$ is required. With unit step $\alpha _ {i} = 1$ (or Armijo backtracking trying $\alpha = 1$ first), if $f \in C^{2}(U)$ near $x _ {0}$ with $g(x _ {0}) = 0$, $\mu _ {0} := \lambda _ {\min}(𝑯(x _ {0})) \gt 0$, and $\Vert 𝑯(x) - 𝑯(y)\Vert _ {\mathrm{op}} \le L\Vert x - y\Vert _ {2}$ on $B(x _ {0}, r _ {0}) \subseteq U$, then for $\Vert x _ {i} - x _ {0}\Vert _ {2} \lt \min(r _ {0}, \mu _ {0}/L)$ Weyl's inequality gives $\lambda _ {\min}(𝑯 _ {i}) \ge \mu _ {0} - L\Vert x _ {i} - x _ {0}\Vert _ {2} \gt 0$, and expanding $g _ {i} - g(x _ {0}) = \int _ {0}^{1}𝑯(x _ {0} + t(x _ {i} - x _ {0}))(x _ {i} - x _ {0})\thinspace dt$ yields $x _ {i+1} - x _ {0} = 𝑯 _ {i}^{-1}\int _ {0}^{1}(𝑯 _ {i} - 𝑯(x _ {0} + t(x _ {i} - x _ {0})))(x _ {i} - x _ {0})\thinspace dt$, hence $\Vert x _ {i+1} - x _ {0}\Vert _ {2} \le \frac{L}{2\lambda _ {\min}(𝑯 _ {i})}\Vert x _ {i} - x _ {0}\Vert _ {2}^{2} \le \frac{L}{2(\lambda _ {\min}(𝑯(x _ {0})) - L\Vert x _ {i} - x _ {0}\Vert _ {2})}\Vert x _ {i} - x _ {0}\Vert _ {2}^{2}$ (so $\Vert x _ {i+1} - x _ {0}\Vert _ {2} \le \frac{L}{\lambda _ {\min}(𝑯(x _ {0}))}\Vert x _ {i} - x _ {0}\Vert _ {2}^{2}$ on $B(x _ {0}, \min(r _ {0}, \frac{\mu _ {0}}{2L}))$ and $\limsup _ {i \to \infty}\frac{\Vert x _ {i+1} - x _ {0}\Vert _ {2}}{\Vert x _ {i} - x _ {0}\Vert _ {2}^{2}} \le \frac{L}{2\lambda _ {\min}(𝑯(x _ {0}))}$, Kantorovich (1948); Nocedal and Wright (2006, Theorem 3.5)). In econometrics, replacing second-order residual terms in nonlinear least squares yields the Gauss–Newton method (`hansen_2022_econometrics :: Definition (23.3 nonlinear least squares estimator)`), and starting from *any* $\sqrt{n}$-consistent initializer $\sqrt{n}(\bar{\theta} - \theta _ {0}) = O _ {p}(1)$, a single Newton–Raphson step $\tilde{\theta} = \bar{\theta} - [\nabla _ {\theta\theta}\widehat{Q} _ {n}(\bar{\theta})]^{-1}\nabla _ {\theta}\widehat{Q} _ {n}(\bar{\theta})$ already attains the exact limiting normal distribution and asymptotic efficiency of the full extremum estimator (Newey and McFadden (1994, Theorem 3.5); cf. `hansen_2022_econometrics :: Theorem 22.4`).

**Note.** The text obtains the direction by minimizing the preceding multivariate Taylor approximation. This passage also defines the gradient and Hessian at the iterate. The section’s following passage gives the eigenvalue modification for an indefinite Hessian. Section 12.6 Minimization in Multiple Dimensions. Source passage: Ch_12/Ch_12.md, lines 432-432, 456-470, 494-494; proof lines 434-454; manuscript p. 260-262.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (3) Kantorovich, Leonid V. (1948): “Functional analysis and applied mathematics,” *Uspekhi Matematicheskikh Nauk*, 3(6), 89-185. · No DOI, ISBN or JSTOR identifier found. (4) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (5) Nocedal, Jorge and Stephen J. Wright (2006): *Numerical Optimization*, Second Edition, Springer. · [DOI 10.1007/978-0-387-40065-5](https://doi.org/10.1007/978-0-387-40065-5)
