[Probability and Statistics: records](../README.md) / [`ch12`](README.md)

### Procedure (12.6 BFGS)

**Depends on:** Procedure (12.6 multivariate Newton minimization)

**Statement.**
**BFGS (Broyden-Fletcher-Goldfarb-Shanno)**. This method is appropriate for differentiable functions with a single local minimum. It is a common default method for differentiable functions.

BFGS is a popular member of the class of "Quasi-Newton" algorithms which replace the computationally costly second derivative matrix $𝑯 _ {i}$ in the Newton method with an approximation $𝑩 _ {i}$. Additionally, BFGS is reasonably robust to non-convex functions $f(x)$. Let $x _ {1}$ and $𝑩 _ {1}$ be starting values. The iteration sequence is defined as follows

$$
    \begin{aligned}
    g _ {i} & =\frac{\partial}{\partial x} f\left(x _ {i}\right) \cr
    d _ {i} & =𝑩 _ {i}^{-1} g _ {i} \cr
    \alpha _ {i} & =\underset{\alpha}{\mathop{\mathrm{argmin}}\nolimits} f\left(x _ {i}-\alpha d _ {i}\right) \cr
    x _ {i+1} & =x _ {i}-\alpha _ {i} d _ {i} .
    \end{aligned}
$$

These steps are identical to Newton iteration when $𝑩 _ {i}$ is the matrix of second derivatives. The difference with the BFGS algorithm is how $𝑩 _ {i}$ is defined. It uses the iterative updating rule

$$
    \begin{aligned}
    h _ {i+1} & =g _ {i+1}-g _ {i} \cr
    \Delta x _ {i+1} & =x _ {i+1}-x _ {i} \cr
    𝑩 _ {i+1} & =𝑩 _ {i}+\frac{h _ {i+1} h _ {i+1}^{\prime}}{h _ {i+1}^{\prime} \Delta x _ {i+1}}-𝑩 _ {i} \frac{\Delta x _ {i+1} \Delta x _ {i+1}^{\prime}}{\Delta x _ {i+1}^{\prime} 𝑩 _ {i} \Delta x _ {i+1}} 𝑩 _ {i} .
    \end{aligned}
$$

The method requires starting values $x _ {1}$ and $𝑩 _ {1}$ and an algorithm to calculate the first derivative. One choice for $𝑩 _ {1}$ is the matrix of second derivatives (modified to be positive definite if necessary). Another choice sets $𝑩 _ {1}=𝑰 _ {m}$.

The advantages of the BFGS method over the Newton method is that BFGS is less sensitive to nonconvex $f(x)$, does not require $f(x)$ to be second differentiable, and each iteration is comptuationally less expensive. Disadvantages are that the initial iterations can be senstitive to the initial $𝑩 _ {1}$, and the method may fail to converge when $f(x)$ is not convex.

**Note (addendum).** Mathematical completion: Let $s _ {i+1} := \Delta x _ {i+1} = x _ {i+1} - x _ {i}$, $y _ {i+1} := h _ {i+1} = g _ {i+1} - g _ {i}$, and $\rho _ {i+1} := (y _ {i+1}^{\prime}s _ {i+1})^{-1}$. Direct multiplication gives $𝑩 _ {i+1}s _ {i+1} = 𝑩 _ {i}s _ {i+1} - 𝑩 _ {i}s _ {i+1} + y _ {i+1} = y _ {i+1}$ (the secant equation). Writing the rank-two update as $𝑩 _ {i+1} = 𝑩 _ {i} + 𝑼𝑪𝑼^{\prime}$ with $𝑼 = [y _ {i+1},\thinspace 𝑩 _ {i}s _ {i+1}] \in ℝ^{m \times 2}$ and $𝑪 = \mathop{\mathrm{diag}}\nolimits(\rho _ {i+1},\thinspace -(s _ {i+1}^{\prime}𝑩 _ {i}s _ {i+1})^{-1})$, and applying the Sherman–Morrison–Woodbury identity $(𝑩 _ {i} + 𝑼𝑪𝑼^{\prime})^{-1} = 𝑾 _ {i} - 𝑾 _ {i}𝑼(𝑪^{-1} + 𝑼^{\prime}𝑾 _ {i}𝑼)^{-1}𝑼^{\prime}𝑾 _ {i}$ (Horn and Johnson (2012, Section 0.7.4); `hansen_2022_econometrics :: Result (A.6 Woodbury matrix identity)`) to $𝑾 _ {i} := 𝑩 _ {i}^{-1}$ — where $𝑾 _ {i}𝑼 = [𝑾 _ {i}y _ {i+1},\thinspace s _ {i+1}]$ and the ${2 \times 2}$ capacitance matrix $𝑪^{-1} + 𝑼^{\prime}𝑾 _ {i}𝑼$ has rows $(\rho _ {i+1}^{-1} + y _ {i+1}^{\prime}𝑾 _ {i}y _ {i+1},\thinspace \rho _ {i+1}^{-1})$ and $(\rho _ {i+1}^{-1},\thinspace 0)$ with exact ${2 \times 2}$ inverse having rows $(0,\thinspace \rho _ {i+1})$ and $(\rho _ {i+1},\thinspace -\rho _ {i+1} - \rho _ {i+1}^{2}y _ {i+1}^{\prime}𝑾 _ {i}y _ {i+1})$ — yields the $O(m^{2})$ inverse-Hessian BFGS recursion $𝑾 _ {i+1} = 𝑩 _ {i+1}^{-1} = (𝑰 _ {m} - \rho _ {i+1}s _ {i+1}y _ {i+1}^{\prime})𝑾 _ {i}(𝑰 _ {m} - \rho _ {i+1}y _ {i+1}s _ {i+1}^{\prime}) + \rho _ {i+1}s _ {i+1}s _ {i+1}^{\prime}$ (dual under $𝑩 _ {i} \leftrightarrow 𝑾 _ {i}, s _ {i+1} \leftrightarrow y _ {i+1}$ to the Davidon–Fletcher–Powell (DFP) update $𝑾 _ {i+1}^{\mathrm{DFP}} = 𝑾 _ {i} - \frac{𝑾 _ {i}y _ {i+1}y _ {i+1}^{\prime}𝑾 _ {i}}{y _ {i+1}^{\prime}𝑾 _ {i}y _ {i+1}} + \rho _ {i+1}s _ {i+1}s _ {i+1}^{\prime}$). From $𝑾 _ {i} \gt 0$, $𝑩 _ {i+1} \gt 0 \iff 𝑾 _ {i+1} \gt 0$ holds *if and only if* $s _ {i+1} \ne 0$ and the *curvature condition* $y _ {i+1}^{\prime}s _ {i+1} \gt 0$ holds: necessity is $y _ {i+1}^{\prime}s _ {i+1} = s _ {i+1}^{\prime}𝑩 _ {i+1}s _ {i+1} \gt 0$, while if $y _ {i+1}^{\prime}s _ {i+1} \gt 0$ then for any $z \ne 0$, setting $w := (𝑰 _ {m} - \rho _ {i+1}y _ {i+1}s _ {i+1}^{\prime})z$ gives $z^{\prime}𝑾 _ {i+1}z = w^{\prime}𝑾 _ {i}w + \rho _ {i+1}(s _ {i+1}^{\prime}z)^{2} \gt 0$ (Horn and Johnson (2012, Observation 7.1.8)) because vanishing of both non-negative terms forces $s _ {i+1}^{\prime}z = 0$ and $0 = w = z - \rho _ {i+1}(s _ {i+1}^{\prime}z)y _ {i+1} = z$ (contradiction). Exact or Wolfe line search ($g _ {i+1}^{\prime}(-d _ {i}) \ge c _ {2}g _ {i}^{\prime}(-d _ {i})$, $0 \lt c _ {1} \lt c _ {2} \lt 1$) automatically enforces $y _ {i+1}^{\prime}s _ {i+1} \ge (1 - c _ {2})\alpha _ {i}g _ {i}^{\prime}𝑾 _ {i}g _ {i} \gt 0$ (Nocedal and Wright (2006, Section 6.1)) and yields Dennis–Moré local superlinear convergence (Nocedal and Wright (2006, Theorem 6.6)); in maximum likelihood, an alternative SPD Hessian substitute is the BHHH score outer product $\sum _ {t=1}^{n}s _ {t}(x _ {i})s _ {t}(x _ {i})^{\prime}$ (Berndt et al. (1974); `Definition (10.15 outer product estimator)`).

**Note.** Section 12.6 Minimization in Multiple Dimensions. Source passage: Ch_12/Ch_12.md, lines 504-529; manuscript p. 262-263.

**Note (references).** (1) Berndt, Ernst R., Bronwyn H. Hall, Robert E. Hall, and Jerry A. Hausman (1974): “Estimation and inference in nonlinear structural models,” *Annals of Economic and Social Measurement*, 3, 653-665. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (4) Nocedal, Jorge and Stephen J. Wright (2006): *Numerical Optimization*, Second Edition, Springer. · [DOI 10.1007/978-0-387-40065-5](https://doi.org/10.1007/978-0-387-40065-5)
