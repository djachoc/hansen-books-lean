[Probability and Statistics: records](../README.md) / [`ch12`](README.md)

### Definition (12.8 concentrated criterion)

**Depends on:** Definition (12.4 minimizer)

**Statement.**
To see how this works, take the criterion $f(x, y)$ and imagine holding $x$ fixed and minimizing over $y$. The solution is

$$
    y _ {0}(x)=\underset{y}{\mathop{\mathrm{argmin}}\nolimits} f(x, y) .
$$

Define the concentrated criterion

$$
    f^{\ast}(x)=\min _ {y} f(x, y)=f\left(x, y _ {0}(x)\right) .
$$

**Note (addendum).** Mathematical completion: Defining $f^{\ast}(x) := \inf _ {y \in 𝒴(x)}f(x, y)$ yields a well-defined single-valued function even when $\mathop{\mathrm{argmin}}\nolimits _ {y \in 𝒴(x)}f(x, y)$ contains multiple minimizers $y _ {0}(x)$ (all attaining $f^{\ast}(x){}$). If $\Omega \subseteq ℝ^{m _ {1}} \times ℝ^{m _ {2}}$ is convex and $f(x, y)$ is jointly convex on $\Omega$, then $f^{\ast}(x)$ is convex on $𝒳 _ {\Omega}$ (Boyd and Vandenberghe (2004, Section 3.2.5)). Moreover, if $f \in C^{2}(U)$ on open $U \subseteq ℝ^{m _ {1}} \times ℝ^{m _ {2}}$ and $y _ {0}(x)$ is an interior minimizer ($\nabla _ {y}f(x, y _ {0}(x)) = 0$) with $\nabla _ {yy}^{2}f(x, y _ {0}(x)) \gt 0$, where $y _ {0}(x^{\prime})$ is the unique global inner minimizer for $x^{\prime}$ near $x$ and $x^{\prime} \mapsto y _ {0}(x^{\prime})$ is continuous at $x$ (e.g., $f(x^{\prime}, \cdot)$ strictly convex for $x^{\prime}$ near $x$), applying the Implicit Function Theorem (Magnus and Neudecker (2019, Theorem 7.15)) to $\nabla _ {y}f(x, y) = 0$ gives $y _ {0} \in C^{1}$ locally with $\frac{\partial y _ {0}}{\partial x^{\prime}}(x) = -[\nabla _ {yy}^{2}f(x, y _ {0}(x))]^{-1}\nabla _ {yx}^{2}f(x, y _ {0}(x))$. The chain rule (Magnus and Neudecker (2019, Theorem 5.8)) then yields the envelope identity $\nabla f^{\ast}(x) = \nabla _ {x}f(x, y _ {0}(x)) + (\frac{\partial y _ {0}}{\partial x^{\prime}}(x))^{\prime}\nabla _ {y}f(x, y _ {0}(x)) = \nabla _ {x}f(x, y _ {0}(x))$ and the Schur-complement concentrated Hessian $\nabla^{2}f^{\ast}(x) = \nabla _ {xx}^{2}f(x, y _ {0}(x)) - \nabla _ {xy}^{2}f(x, y _ {0}(x))[\nabla _ {yy}^{2}f(x, y _ {0}(x))]^{-1}\nabla _ {yx}^{2}f(x, y _ {0}(x))$, whose inverse equals the upper-left $(x, x)$ block $[(\nabla^{2}f(x, y _ {0}(x)))^{-1}] _ {xx}$ of the joint inverse Hessian by the partitioned matrix inverse formula (Horn and Johnson (2012, Section 0.7.3); `hansen_2022_econometrics :: Result (A.6 partitioned matrix inverse)`).

**Note.** Section 12.8 Nested Minimization. Source passage: Ch_12/Ch_12.md, lines 710-720; manuscript p. 267-268.

**Note (references).** (1) Boyd, Stephen and Lieven Vandenberghe (2004): *Convex Optimization*, Cambridge University Press. · [DOI 10.1017/cbo9780511804441](https://doi.org/10.1017/cbo9780511804441) · [ISBN 0-521-83378-7](https://openlibrary.org/books/OL7765726M) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (4) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)
