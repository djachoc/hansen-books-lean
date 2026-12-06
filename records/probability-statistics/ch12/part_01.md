[Probability and Statistics: records](../README.md) / [`ch12`](../ch12.md) / part 1 of 3

### Definition (12.2 gradient)

**Depends on:** none

**Statement.**
Some numerical optimization methods require calculation of derivatives of $f(x)$. The vector of first derivatives

$$
    g(x)=\frac{\partial}{\partial x} f(x)
$$

is called the **gradient**.

**Note (addendum).** Mathematical completion: For $f : U \to ℝ$ defined on an open neighborhood $U \subseteq ℝ^{m}$ ($m \ge 1$) of $x$, Hansen writes the gradient as the $m \times 1$ column vector $g(x) = (\frac{\partial f}{\partial x _ {1}}(x), \dots, \frac{\partial f}{\partial x _ {m}}(x))^{\prime}$ (matching `hansen_2022_econometrics :: Definition (A.20 vector derivative)` and `Definition (10.7 likelihood score)`, whereas Magnus and Neudecker (2019, Section 5.8) defines the Jacobian $\mathrm{D}f(x) = g(x)^{\prime}$ as a $1 \times m$ row vector). Mere existence of coordinate partial derivatives at $x$ does not suffice for continuity, the linear Taylor approximation $f(x + h) = f(x) + g(x)^{\prime}h + o(\Vert h\Vert _ {2})$, or the directional-derivative identity $\lim _ {\alpha \to 0}\alpha^{-1}(f(x + \alpha d) - f(x)) = g(x)^{\prime}d$ used in gradient-based optimization — for example, $f(x _ {1}, x _ {2}) = x _ {1}x _ {2}/(x _ {1}^{2} + x _ {2}^{2})$ for $x \ne 0$ with $f(0) = 0$ has $g(0) = 0$ yet is discontinuous at ${0}$. Those properties hold when $f$ is Fréchet differentiable at $x \in U$ (Magnus and Neudecker (2019, Definition 5.2) and Magnus and Neudecker (2019, Theorem 5.6)), which is guaranteed whenever $f \in C^{1}(U)$ (Magnus and Neudecker (2019, Theorem 5.7)).

**Note.** Section 12.2 Numerical Function Evaluation and Differentiation. Source passage: Ch_12/Ch_12.md, lines 25-31; manuscript p. 250.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

---

### Definition (12.2 Hessian)

**Depends on:** none

**Statement.**
The matrix of second derivatives

$$
    𝑯(x)=\frac{\partial^{2}}{\partial x \partial x^{\prime}} f(x)
$$

is called the **Hessian**.

**Note (addendum).** Mathematical completion: For $f : U \to ℝ$ on an open set $U \subseteq ℝ^{m}$, the Hessian is the $m \times m$ matrix with $(j, k)$ entry $[𝑯(x)] _ {jk} = \frac{\partial^{2}f}{\partial x _ {j}\partial x _ {k}}(x)$ (Magnus and Neudecker (2019, Definition 6.1); cf. `Definition (10.7 likelihood Hessian)` for minus the log-likelihood Hessian). Symmetry $𝑯(x)^{\prime} = 𝑯(x)$ (Magnus and Neudecker (2019, Theorem 6.4), invoked implicitly when taking real spectral decompositions in Section 12.6) and the Peano second-order Taylor expansion $f(x + h) = f(x) + g(x)^{\prime}h + \frac{1}{2}h^{\prime}𝑯(x)h + o(\Vert h\Vert _ {2}^{2})$ (Magnus and Neudecker (2019, Theorem 6.7)) hold when $f$ is twice Fréchet differentiable at $x \in U$ (Magnus and Neudecker (2019, Definition 6.2)) — in particular when $f \in C^{2}(U)$ by Schwarz's theorem (Magnus and Neudecker (2019, Theorem 6.3)) — whereas existence of all second partial derivatives without continuity need not imply symmetry (Peano's counterexample $f(x _ {1}, x _ {2}) = x _ {1}x _ {2}(x _ {1}^{2} - x _ {2}^{2})/(x _ {1}^{2} + x _ {2}^{2})$ for $x \ne 0$ and $f(0) = 0$ satisfies $\frac{\partial^{2}f}{\partial x _ {1}\partial x _ {2}}(0) = -1 \ne 1 = \frac{\partial^{2}f}{\partial x _ {2}\partial x _ {1}}(0){}$).

**Note.** Section 12.2 Numerical Function Evaluation and Differentiation. Source passage: Ch_12/Ch_12.md, lines 32-38; manuscript p. 250.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

---

### Definition (12.2 numerical derivative)

**Depends on:** Definition (12.2 gradient)

**Statement.**
When explicit algebraic evalulation of derivatives are not available we turn to numerical methods. To understand how this is done it is useful to recall the definition.

$$
    g(x)=\lim _ {\epsilon \rightarrow 0} \frac{f(x+\epsilon)-f(x)}{\epsilon} .
$$

A **numerical derivative** exploits this formula. A small value of $\epsilon$ is selected. The function $f$ is evaluated at $x$ and at $x+\epsilon$. We then have the numerical approximation

$$
    g(x) \simeq \frac{f(x+\epsilon)-f(x)}{\epsilon} .
$$

This approximation will be good if $f(x)$ is smooth at $x$ and $\epsilon$ is suitably small. The approximation will fail if $f(x)$ is discontinuous at $x$ (in which case the derivative is not defined) or if $f(x)$ is discontinuous near $x$ and $\epsilon$ is too large. This calculation is also called a **discrete derivative**.

When $x$ is a vector, numerical derivatives are a vector. In the two dimensional case the gradient equals

$$
    g(x)=\binom{\lim _ {\epsilon \rightarrow 0} \frac{f\left(x _ {1}+\epsilon, x _ {2}\right)-f\left(x _ {1}, x _ {2}\right)}{\epsilon}}{\lim _ {\epsilon \rightarrow 0} \frac{f\left(x _ {1}, x _ {2}+\epsilon\right)-f\left(x _ {1}, x _ {2}\right)}{\epsilon}} .
$$

A numerical approximation is

$$
    g(x, \epsilon)=\binom{\frac{f\left(x _ {1}+\epsilon, x _ {2}\right)-f\left(x _ {1}, x _ {2}\right)}{\epsilon}}{\frac{f\left(x _ {1}, x _ {2}+\epsilon\right)-f\left(x _ {1}, x _ {2}\right)}{\epsilon}} .
$$

In general, numerical computation of an $m$-dimensional gradient requires $m+1$ function evalutions.

Standard packages have functions to implement numerical (discrete) differentiation. In MATLAB use `gradient`; in R use `Deriv`.

An important practical challenge is selection of the step size $\epsilon$. It may be tempting to set $\epsilon$ extremely small (e.g. near machine precision) but this can be unwise because numerical evaluation of $f(x)$ may not be sufficiently accurate. Implementations in standard packages select $\epsilon$ automatically based on scaling.

**Note (addendum).** Mathematical completion: Well-posedness requires ${\epsilon \ne 0}$ with $x \pm \epsilon e _ {j}$ in the open domain of $f$ for each coordinate unit vector $e _ {j}$ ($j = 1, \dots, m$). By `Theorem A.16`, if $f \in C^{2}$ near $x$, the forward-difference truncation error is $\epsilon^{-1}(f(x + \epsilon e _ {j}) - f(x)) - \frac{\partial f}{\partial x _ {j}}(x) = \frac{\epsilon}{2}\frac{\partial^{2}f}{\partial x _ {j}^{2}}(\xi _ {j}) = O(\epsilon)$, whereas the centered difference $(2\epsilon)^{-1}(f(x + \epsilon e _ {j}) - f(x - \epsilon e _ {j}))$ (costing ${2}m$ evaluations) cancels the quadratic term when $f \in C^{3}$ to give $\frac{\epsilon^{2}}{6}\frac{\partial^{3}f}{\partial x _ {j}^{3}}(\tilde{\xi} _ {j}) = O(\epsilon^{2})$ (Nocedal and Wright (2006, Section 8.1); cf. `hansen_2022_econometrics :: Definition (23.5 estimated linearized regressor)`). In floating-point arithmetic with unit roundoff $u$ ($u \approx 2.2 \times 10^{-16}$ in IEEE double precision), subtractive cancellation adds roundoff error $O(u\vert f(x)\vert/\vert\epsilon\vert)$, yielding total error $O(\vert\epsilon\vert + u/\vert\epsilon\vert)$ for forward differences (optimal $\vert\epsilon\vert \asymp u^{1/2} \approx 10^{-8}$) and $O(\epsilon^{2} + u/\vert\epsilon\vert)$ for centered differences (optimal $\vert\epsilon\vert \asymp u^{1/3} \approx 6 \times 10^{-6}$). By contrast, when numerically differentiating a *nonsmooth* stochastic sample moment function $\widehat{g} _ {n}(\widehat{\theta})$ to estimate the population Jacobian $G = \frac{\partial}{\partial\theta^{\prime}}g _ {0}(\theta _ {0})$, consistency requires a sample-size-dependent step $\varepsilon _ {n} \to 0$ with $\varepsilon _ {n}\sqrt{n} \to \infty$ (Newey and McFadden (1994, Theorem 7.4)).

**Note.** Section 12.2 Numerical Function Evaluation and Differentiation. Source passage: Ch_12/Ch_12.md, lines 97-127; manuscript p. 251-252.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (3) Nocedal, Jorge and Stephen J. Wright (2006): *Numerical Optimization*, Second Edition, Springer. · [DOI 10.1007/978-0-387-40065-5](https://doi.org/10.1007/978-0-387-40065-5)

---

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

---

### Definition (12.3 root)

**Depends on:** none

**Statement.**
A **root** of a function $f(x)$ is a number $x _ {0}$ such that $f\left(x _ {0}\right)=0$. The method of moments estimator, for example, is the root of a set of nonlinear equations.

**Note (addendum).** Mathematical completion: Section 12.3 analyzes scalar equations $f : U \to ℝ$ on $U \subseteq ℝ$ where a root $x _ {0} \in U$ satisfies $f(x _ {0}) = 0 \in ℝ$, whereas the second sentence refers to a multivariate nonlinear system $f : \Theta \to ℝ^{m}$ on $\Theta \subseteq ℝ^{m}$ ($m \ge 1$) with $f(x _ {0}) = 0 \in ℝ^{m}$, as in just-identified method-of-moments estimation (`Procedure (11.7 parametric method of moments)` and `Definition (11.9 moment equation estimator)`) or likelihood score equations (`Result (10.7 score at an interior maximum)`). For $f \in C^{1}(U, ℝ^{m})$ on open $U \subseteq ℝ^{m}$, `Procedure (12.3 Newton root finding)` extends to multivariate Newton–Raphson $x _ {i+1} = x _ {i} - [\frac{\partial}{\partial x^{\prime}}f(x _ {i})]^{-1}f(x _ {i})$ whenever the $m \times m$ Jacobian $\frac{\partial}{\partial x^{\prime}}f(x _ {i})$ is nonsingular (Nocedal and Wright (2006, Theorem 11.1)).

**Note.** Section 12.3 Root Finding. Source passage: Ch_12/Ch_12.md, lines 156-156; manuscript p. 252.

**Note (references).** (1) Nocedal, Jorge and Stephen J. Wright (2006): *Numerical Optimization*, Second Edition, Springer. · [DOI 10.1007/978-0-387-40065-5](https://doi.org/10.1007/978-0-387-40065-5)

---

### Procedure (12.3 grid search for a root)

**Depends on:** Definition (12.3 root)

**Statement.**
**Grid Search**. Grid search is a general-purpose but computationally inefficient method for finding a root.

Let $[a, b]$ be an interval which includes $x _ {0}$. (If an appropriate choice is unknown, try an increasing sequence such as $\left[-2^{i}, 2^{i}\right]$ until the function endpoints have opposite signs.) Call $[a, b]$ a **bracket** of $x _ {0}$.

For some integer $N$ set $x _ {i}=a+(b-a) i / N$ for $i=0, \ldots, N$. This produces $N+1$ evenly spaced points on $[a, b]$. The set of points is called a **grid**. Calculate $f\left(x _ {i}\right)$ at each point. Find the point $x _ {i}$ which minimizes $\left\vert f\left(x _ {i}\right)\right\vert$. This point is the numerical approximation to $x _ {0}$. Precision is $(b-a) / N$.

The primary advantage of grid search is that it is robust to functional form and precision can be accurately stated. The primary disadvantage is computational cost; it is considerably most costly than other methods.

**Note (addendum).** Mathematical completion: Opposite endpoint signs $f(a)f(b) \lt 0$ guarantee existence of a root $x _ {0} \in (a, b)$ only when $f$ is continuous on $[a, b]$ by Bolzano's Intermediate Value Theorem (Apostol (1974, Theorem 4.30)), and sign-change bracketing on $[-2^{i}, 2^{i}]$ cannot detect roots of even multiplicity where $f$ touches zero without changing sign (such as $f(x) = x^{2}$). Furthermore, while some grid point always lies within $\frac{b - a}{2N}$ of $x _ {0}$, the selected grid minimizer $\widehat{x} _ {N} \in \mathop{\mathrm{argmin}}\nolimits _ {0 \le i \le N}\vert f(x _ {i})\vert$ is guaranteed to satisfy the root-location bound $\vert\widehat{x} _ {N} - x _ {0}\vert \le (b - a)/N$ when $f$ is strictly monotonic on $[a, b]$ with $x _ {0} \in [a, b]$ (since $x _ {0} \in [x _ {k}, x _ {k+1}]$ then implies $\vert f(x _ {j})\vert \gt \min(\vert f(x _ {k})\vert, \vert f(x _ {k+1})\vert)$ for all $j \notin \lbrace k, k + 1\rbrace$, forcing $\widehat{x} _ {N} \in \lbrace x _ {k}, x _ {k+1}\rbrace$); without monotonicity (or an inverse-stability bound $\vert f(x)\vert \ge c\vert x - x _ {0}\vert$ with $c \gt 0$), a continuous function can dip closer to zero near a distant grid point than near $x _ {0}$, making $\vert\widehat{x} _ {N} - x _ {0}\vert$ exceed $(b - a)/N$.

**Note.** The interval containing the root is the bracket. This passage also defines the equally spaced grid. Section 12.3 Root Finding. Source passage: Ch_12/Ch_12.md, lines 160-164, 172-172; manuscript p. 252-253.

**Note (references).** (1) Apostol, Tom M. (1974): *Mathematical Analysis*, Second Edition, Addison-Wesley. · [ISBN 0-201-00288-4](https://openlibrary.org/books/OL5291289M)

---

### Procedure (12.3 Newton root finding)

**Depends on:** Definition (12.3 root)

**Statement.**
**Newton's Method**. Newton's method (or rule) is appropriate for monotonic differentiable functions $f(x)$. It makes a sequence of linear approximations to $f(x)$ to produce an iterative sequence $x _ {i}, i=1,2, \ldots$ which converges to $x _ {0}$.

$$
    x _ {i+1}=x _ {i}-\frac{f\left(x _ {i}\right)}{f^{\prime}\left(x _ {i}\right)} .
$$

Newton's method repeats this rule until convergence is obtained. Convergence occurs when $\left\vert f\left(x _ {i+1}\right)\right\vert$ falls below a pre-determined threshold. The method requires a starting value $x _ {1}$ and either algebraic or numerical calculation of the derivative $f^{\prime}(x)$.

The advantage of Newton's method is that convergence can be obtained in a small number of iterations when the function $f(x)$ is approximately linear. It has several disadvantages: (1) If $f(x)$ is nonmonotonic the iterations may not converge. (2) The method can be sensitive to starting value. (3) It requires that $f(x)$ is differentiable, and may require numerical calculation of the derivative.

**Proof.**
Let $x _ {1}$ be an initial guess for $x _ {0}$. By a Taylor approximation of $f(x)$ about $x _ {1}$

$$
    f(x) \simeq f\left(x _ {1}\right)+f^{\prime}\left(x _ {1}\right)\left(x-x _ {1}\right) .
$$

Evaluated at $x=x _ {0}$ and using the knowledge that $f\left(x _ {0}\right)=0$ we find that

$$
    x _ {0} \simeq x _ {1}-\frac{f\left(x _ {1}\right)}{f^{\prime}\left(x _ {1}\right)} .
$$

This suggests using the right-hand-side as an updated guess for $x _ {0}$. Write this as

$$
    x _ {2}=x _ {1}-\frac{f\left(x _ {1}\right)}{f^{\prime}\left(x _ {1}\right)} .
$$

In other words, given an initial guess $x _ {1}$ we calculate an updated guess $x _ {2}$. Repeating this argument we obtain the sequence of approximations

$$
    f(x) \simeq f\left(x _ {i}\right)+f^{\prime}\left(x _ {i}\right)\left(x-x _ {i}\right)
$$

and iteration rule

$$
    x _ {i+1}=x _ {i}-\frac{f\left(x _ {i}\right)}{f^{\prime}\left(x _ {i}\right)} .
$$

**Note (addendum).** Mathematical completion: Each step requires $f^{\prime}(x _ {i}) \ne 0$, and monotonicity plus $C^{\infty}$ smoothness alone do not ensure global convergence: for $f(x) = \arctan(x)$, $f^{\prime}(x) = (1 + x^{2})^{-1} \gt 0$ everywhere with unique root $x _ {0} = 0$, yet $\vert x _ {i+1}\vert \gt \vert x _ {i}\vert \to \infty$ whenever $\vert x _ {1}\vert \gt x^{\ast} \approx 1.3917$ (where $2x^{\ast} = (1 + x^{\ast2})\arctan x^{\ast}$), while $f(x) = x^{3} - 1$ is strictly increasing on $ℝ$ with $f^{\prime}(0) = 0$. Rigorous convergence holds in two standard regimes: (1) *Local quadratic convergence* (Kantorovich (1948); Nocedal and Wright (2006, Theorem 11.1)): if $f \in C^{1}(U)$ near a simple root $x _ {0}$ ($f(x _ {0}) = 0$, $\mu _ {0} := \vert f^{\prime}(x _ {0})\vert \gt 0$) with $\vert f^{\prime}(x) - f^{\prime}(y)\vert \le L\vert x - y\vert$ on $B(x _ {0}, r _ {0}) \subseteq U$, then $0 = f(x _ {0}) = f(x _ {i}) + \int _ {0}^{1}f^{\prime}(x _ {i} + t(x _ {0} - x _ {i}))(x _ {0} - x _ {i})\thinspace dt$ gives $x _ {i+1} - x _ {0} = f^{\prime}(x _ {i})^{-1}\int _ {0}^{1}(f^{\prime}(x _ {i}) - f^{\prime}(x _ {i} + t(x _ {0} - x _ {i})))(x _ {i} - x _ {0})\thinspace dt$, hence $\vert x _ {i+1} - x _ {0}\vert \le \frac{L}{2\vert f^{\prime}(x _ {i})\vert}\vert x _ {i} - x _ {0}\vert^{2} \le \frac{L}{2(\mu _ {0} - L\vert x _ {i} - x _ {0}\vert)}\vert x _ {i} - x _ {0}\vert^{2}$ for $\vert x _ {i} - x _ {0}\vert \lt \min(r _ {0}, \frac{\mu _ {0}}{2L})$ (and $\lim _ {i \to \infty}\frac{\vert x _ {i+1} - x _ {0}\vert}{(x _ {i} - x _ {0})^{2}} = \frac{\vert f^{\prime\prime}(x _ {0})\vert}{2\vert f^{\prime}(x _ {0})\vert}$ when $f \in C^{2}$ by `Theorem A.16`); (2) *Global monotonic convergence (Fourier–Darboux)*: if $f \in C^{2}([a, b])$ has $f(x _ {0}) = 0$ ($x _ {0} \in [a, b]$), $f^{\prime} \ne 0$ and constant-sign $f^{\prime\prime} \ne 0$ on $[a, b]$, and $f(x _ {1})f^{\prime\prime}(x _ {1}) \gt 0$, then `Theorem A.16` keeps $x _ {i}$ strictly between $x _ {0}$ and $x _ {i-1}$ with $f(x _ {i})f^{\prime\prime}(x _ {i}) \gt 0$, so $x _ {i} \to x _ {0}$ monotonically. Also, $\vert f(x _ {i+1})\vert \le \tau$ bounds root error only via $\vert x _ {i+1} - x _ {0}\vert \approx \vert f(x _ {i+1})\vert/\vert f^{\prime}(x _ {0})\vert$.

**Note.** The argument linearizes the function at each iterate and sets the approximation to zero. Its last display is the update in the statement. Section 12.3 Root Finding. Source passage: Ch_12/Ch_12.md, lines 174-174, 202-208; proof lines 176-204; manuscript p. 253-254.

**Note (references).** (1) Kantorovich, Leonid V. (1948): “Functional analysis and applied mathematics,” *Uspekhi Matematicheskikh Nauk*, 3(6), 89-185. · No DOI, ISBN or JSTOR identifier found. (2) Nocedal, Jorge and Stephen J. Wright (2006): *Numerical Optimization*, Second Edition, Springer. · [DOI 10.1007/978-0-387-40065-5](https://doi.org/10.1007/978-0-387-40065-5)

---

### Procedure (12.3 bisection)

**Depends on:** Definition (12.3 root)

**Statement.**
**Bisection**. This method is appropriate for a function with a single root, and does not require $f(x)$ to be differentiable.

Let $[a, b]$ be an interval which includes $x _ {0}$ so that $f(a)$ and $f(b)$ have opposite signs. Let $c=(a+b) / 2$ be the midpoint of the bracket. Calculate $f(c)$. If $f(c)$ has the same sign as $f(a)$ then reset the bracket as $[c, b]$, otherwise reset the bracket as $[a, c]$. The reset bracket has one-half its former length. By iteration the bracket length is sequentially reduced until the desired precision is obtained. Precision is $(b-a) / 2^{N}$ where $N$ is the number of iterations.

The advantages of the bisection method is that it converges in a known number of steps, does not rely on a single starting value, does not use derivatives, and is robust to non-differentiable and nonmonotonic $f(x)$. A disadvantage is that it can take many iterations to converge.

**Note (addendum).** Mathematical completion: Continuity of $f$ on $[a, b]$ is an essential omitted hypothesis: without continuity, opposite endpoint signs $f(a)f(b) \lt 0$ need not imply a root, and even if a unique root exists in $[a, b]$ bisection can converge to a sign-changing jump discontinuity instead (for example, on $[-1, 2]$ let $f(x) = -1$ for $x \lt 0$, $f(x) = 1$ for $x \in [0, 1) \cup (1, 2]$, and $f(1) = 0$; then $f(-1)f(2) = -1 \lt 0$ and $x _ {0} = 1$ is the unique root, yet bisection converges to ${0 \ne 1}$). Conversely, when $f : [a, b] \to ℝ$ is continuous and $f(a)f(b) \lt 0$ (even if $f$ has multiple roots on $[a, b]$), induction preserves $f(a _ {n})f(b _ {n}) \le 0$ with $b _ {n} - a _ {n} = (b - a)/2^{n}$ (if $f(c _ {n}) = 0$, either halting immediately at $c _ {n}$ or applying the stated rule, which resets to $[a _ {n}, c _ {n}]$, retains $c _ {n}$), so $\bigcap _ {n=0}^{\infty}[a _ {n}, b _ {n}] = \lbrace x _ {\ast}\rbrace$ satisfies $f(x _ {\ast}) = 0$ by continuity (Apostol (1974, Theorem 4.30)) and the midpoint $(a _ {N} + b _ {N})/2$ approximates $x _ {\ast}$ within $(b - a)/2^{N+1}$.

**Note.** Section 12.3 Root Finding. Source passage: Ch_12/Ch_12.md, lines 212-216; manuscript p. 254.

**Note (references).** (1) Apostol, Tom M. (1974): *Mathematical Analysis*, Second Edition, Addison-Wesley. · [ISBN 0-201-00288-4](https://openlibrary.org/books/OL5291289M)

---

### Definition (12.4 minimizer)

**Depends on:** none

**Statement.**
The **minimizer** of a function $f(x)$ is

$$
    x _ {0}=\underset{x}{\mathop{\mathrm{argmin}}\nolimits} f(x) .
$$

The maximum likelihood estimator, for example, is the $\text{minimizer}{ }^{1}$ of the negative log-likelihood function.

${ }^{1}$ Most optimization software is written to minimize rather than maximize a function. We will follow this convention. There is no loss of generality since the maximizer of $f(x)$ is the minimizer of $-f(x)$.

**Note (addendum).** Mathematical completion: For $f : \Theta \to ℝ$ on $\Theta \subseteq ℝ$, $\mathop{\mathrm{argmin}}\nolimits _ {x \in \Theta}f(x) := \lbrace x _ {0} \in \Theta : \forall x \in \Theta,\thinspace f(x _ {0}) \le f(x)\rbrace$ is in general a set that may be empty (e.g., $f(x) = e^{-x}$ on $ℝ$ or $f(x) = x$ on $(0, 1){}$) or contain multiple points (e.g., $f(x) = \cos x$ on $ℝ$); writing $x _ {0} = \mathop{\mathrm{argmin}}\nolimits _ {x \in \Theta}f(x)$ (as in `Procedure (10.6 maximum likelihood estimation)` and `hansen_2022_econometrics :: Definition (22.1 m-estimator and criterion function)`) presupposes existence — guaranteed when $\Theta$ is nonempty compact and $f$ is continuous (or lower semicontinuous) by Weierstrass's theorem (Magnus and Neudecker (2019, Theorem 7.1)) — and uniqueness, guaranteed if $f$ is strictly convex or strictly quasiconvex (i.e., $f(\lambda x + (1 - \lambda)y) \lt \max(f(x), f(y))$ for $x \ne y$ and $\lambda \in (0, 1){}$) on convex $\Theta$, since two minimizers $x \ne y$ would give $f(\frac{x + y}{2}) \lt f(x)$. For calculus-based methods at an interior local minimizer $x _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$, differentiability implies $f^{\prime}(x _ {0}) = 0$ (Magnus and Neudecker (2019, Theorem 7.2); interiority is essential, as $f(x) = x$ on $[0, 1]$ is minimized at ${0}$ with $f^{\prime}(0) = 1 \ne 0$); if $f \in C^{2}$ near $x _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$, then $f^{\prime\prime}(x _ {0}) \ge 0$ is necessary while $f^{\prime}(x _ {0}) = 0$ and $f^{\prime\prime}(x _ {0}) \gt 0$ are sufficient for a strict local minimum (Magnus and Neudecker (2019, Theorem 7.4); $f(x) = x^{4}$ and $f(x) = \pm x^{3}, -x^{4}$ show neither condition is reversible when $f^{\prime\prime}(0) = 0$).

**Note.** Section 12.4 Minimization in One Dimension. Source passage: Ch_12/Ch_12.md, lines 222-228, 821-821; manuscript p. 254.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

---

### Definition (12.4 line search)

**Depends on:** Definition (12.4 minimizer)

**Statement.**
Some vector-valued minimization algorithms use one-dimensional minimization as a sub-component of their algorithms (often referred to as a **line search**). One-dimensional minimization is also widely used in applied econometrics for other purposes such as the cross-validation selection of bandwidths.

**Note.** Section 12.4 Minimization in One Dimension. Source passage: Ch_12/Ch_12.md, lines 229-229; manuscript p. 254.

---

### Procedure (12.4 grid search for a minimizer)

**Depends on:** Definition (12.4 minimizer)

**Statement.**
**Grid Search**. Grid search is a general-purpose but computationally inefficient method for finding a minimizer.

Let $[a, b]$ be an interval which includes $x _ {0}$. For some integer $N$ create a grid of values $x _ {i}$ on the interval. Evaluate $f\left(x _ {i}\right)$ at each point. Find the point $x _ {i}$ at which $f\left(x _ {i}\right)$ is minimized. Precision is $(b-a) / N$.

Grid search has similar advantages and disadvantages as for root finding.

**Note (addendum).** Mathematical completion: Partitioning $[a, b]$ into $N$ subintervals of width $h = (b - a)/N$ uses $N + 1$ equally spaced points $x _ {i} = a + i h$ ($i = 0, \dots, N$; $N$ points have spacing $(b - a)/(N - 1){}$). If $f$ is strictly unimodal on $[a, b]$ with minimizer $x _ {0} \in [x _ {k}, x _ {k+1}]$, then $f(x _ {j}) \gt \min(f(x _ {k}), f(x _ {k+1}))$ for all $j \notin \lbrace k, k + 1\rbrace$, so the grid minimizer $\widehat{x} _ {N} \in \mathop{\mathrm{argmin}}\nolimits _ {0 \le i \le N}f(x _ {i})$ lies in $\lbrace x _ {k}, x _ {k+1}\rbrace$ and satisfies $\vert\widehat{x} _ {N} - x _ {0}\vert \le (b - a)/N$. Without unimodality (as can occur in cross-validation objective surfaces, cf. `hansen_2022_econometrics :: Definition (29.5 cross-validation ridge estimator)`), $\vert\widehat{x} _ {N} - x _ {0}\vert$ can approach $b - a$ if a narrow global minimum lies between adjacent grid points; in general, if $f$ is $L$-Lipschitz on $[a, b]$ with $x _ {0} \in [a, b]$, choosing $x _ {i^{\ast}}$ closest to $x _ {0}$ ($\vert x _ {i^{\ast}} - x _ {0}\vert \le \frac{b - a}{2N}$) guarantees only the objective-value bound $0 \le f(\widehat{x} _ {N}) - f(x _ {0}) \le \frac{L(b - a)}{2N}$.

**Note.** Section 12.4 Minimization in One Dimension. Source passage: Ch_12/Ch_12.md, lines 239-243; manuscript p. 255.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Procedure (12.4 scalar Newton minimization)

**Depends on:** Definition (12.4 minimizer)

**Statement.**
**Newton's Method**. Newton's rule is appropriate for smooth (second order differentiable) convex functions with a single local minimum. It makes a sequence of quadratic approximations to $f(x)$ to produce an iterative sequence $x _ {i}, i=1,2,\ldots$ which converges to $x _ {0}$.

$$
    x _ {i+1}=x _ {i}-\frac{f^{\prime}\left(x _ {i}\right)}{f^{\prime \prime}\left(x _ {i}\right)} .
$$

Newton's method iterates this rule until convergence. Convergence occurs when $\left\vert f^{\prime}\left(x _ {i+1}\right)\right\vert,\left\vert x _ {i+1}-x _ {i}\right\vert$ and/or $\left\vert f\left(x _ {i+1}\right)-f\left(x _ {i}\right)\right\vert$ falls below a pre-determined threshold. The method requires a starting value $x _ {1}$ and algorithms to calculate the first and second derivatives.

If $f(x)$ is locally concave (if $f^{\prime \prime}(x)\lt0$ ) a Newton iteration will effectively try to maximize $f(x)$ rather than minimize $f(x)$, and thus send the iterations in the wrong direction. A simple and useful modification is to constrain the estimated second derivative. One such modification is the iteration rule

$$
    x _ {i+1}=x _ {i}-\frac{f^{\prime}\left(x _ {i}\right)}{\left\vert f^{\prime \prime}\left(x _ {i}\right)\right\vert} .
$$

The primary advantage of Newton's method is that when the function $f(x)$ is close to quadratic it will converge in a small number of iterations. It can be a good choice when $f(x)$ is globally convex and $f^{\prime \prime}(x)$ is available algebraically. It's disadvantages are: (1) it relies on first and second derivatives - which may require numerical evaluation; (2) it is sensitive to departures from convexity; (3) it is sensitive to departures from a quadratic; (4) it is sensitive to the starting value.

**Proof.**
Let $x _ {1}$ be an initial guess. By a Taylor approximation of $f(x)$ about $x _ {1}$

$$
    f(x) \simeq f\left(x _ {1}\right)+f^{\prime}\left(x _ {1}\right)\left(x-x _ {1}\right)+\frac{1}{2} f^{\prime \prime}\left(x _ {1}\right)\left(x-x _ {1}\right)^{2} .
$$

The right side is a quadratic function of $x$. It is minimized at

$$
    x=x _ {1}-\frac{f^{\prime}\left(x _ {1}\right)}{f^{\prime \prime}\left(x _ {1}\right)} .
$$

This suggests the sequence of approximations

$$
    f(x) \simeq f\left(x _ {i}\right)+f^{\prime}\left(x _ {i}\right)\left(x-x _ {i}\right)+\frac{1}{2} f^{\prime \prime}\left(x _ {i}\right)\left(x-x _ {i}\right)^{2}
$$

and iteration rule

$$
    x _ {i+1}=x _ {i}-\frac{f^{\prime}\left(x _ {i}\right)}{f^{\prime \prime}\left(x _ {i}\right)} .
$$

**Note (addendum).** Mathematical completion: In the proof, the quadratic Taylor model $q _ {i}(x) = f(x _ {i}) + f^{\prime}(x _ {i})(x - x _ {i}) + \frac{1}{2}f^{\prime\prime}(x _ {i})(x - x _ {i})^{2}$ has a unique global minimizer at $x _ {i} - f^{\prime}(x _ {i})/f^{\prime\prime}(x _ {i})$ if and only if $f^{\prime\prime}(x _ {i}) \gt 0$ (if $f^{\prime\prime}(x _ {i}) = 0$ the update is undefined, and if $f^{\prime\prime}(x _ {i}) \lt 0$ that stationary point *maximizes* $q _ {i}$). Moreover, global strict convexity ($f^{\prime\prime}(x) \gt 0$ everywhere) with a unique minimum does not ensure global convergence of undamped Newton: for $f(x) = \sqrt{1 + x^{2}} \in C^{\infty}(ℝ)$, $f^{\prime\prime}(x) = (1 + x^{2})^{-3/2} \gt 0$ everywhere with unique minimizer $x _ {0} = 0$, yet $x _ {i+1} = x _ {i} - f^{\prime}(x _ {i})/f^{\prime\prime}(x _ {i}) = -x _ {i}^{3}$, which diverges for $\vert x _ {1}\vert \gt 1$ and cycles between ${\pm 1}$ for $\vert x _ {1}\vert = 1$. Locally, if $f \in C^{2}(U)$ near $x _ {0}$ with $f^{\prime}(x _ {0}) = 0$, $\mu _ {0} := f^{\prime\prime}(x _ {0}) \gt 0$, and $\vert f^{\prime\prime}(x) - f^{\prime\prime}(y)\vert \le L\vert x - y\vert$ on $B(x _ {0}, r _ {0}) \subseteq U$, expanding $0 = f^{\prime}(x _ {0}) = f^{\prime}(x _ {i}) + \int _ {0}^{1}f^{\prime\prime}(x _ {0} + t(x _ {i} - x _ {0}))(x _ {0} - x _ {i})\thinspace dt$ yields $\vert x _ {i+1} - x _ {0}\vert \le \frac{L}{2f^{\prime\prime}(x _ {i})}\vert x _ {i} - x _ {0}\vert^{2} \le \frac{L}{2(\mu _ {0} - L\vert x _ {i} - x _ {0}\vert)}\vert x _ {i} - x _ {0}\vert^{2}$ for $\vert x _ {i} - x _ {0}\vert \lt \min(r _ {0}, \frac{\mu _ {0}}{2L})$, giving quadratic convergence with asymptotic constant $\frac{L}{2f^{\prime\prime}(x _ {0})}$ (Kantorovich (1948); Nocedal and Wright (2006, Theorem 3.5); at a flat minimum like $f(x) = x^{4}$ this degrades to linear convergence $x _ {i+1} = \frac{2}{3}x _ {i}$). Finally, the modified rule $x _ {i+1} = x _ {i} - f^{\prime}(x _ {i})/\vert f^{\prime\prime}(x _ {i})\vert$ still requires flooring $\max(\vert f^{\prime\prime}(x _ {i})\vert, \delta) \gt 0$ and step-size damping (`Procedure (12.4 backtracking)`).

**Note.** The text minimizes the quadratic Taylor approximation. The derivation ends with the scalar update in the statement. Section 12.4 Minimization in One Dimension. Source passage: Ch_12/Ch_12.md, lines 245-245, 267-279; proof lines 247-269; manuscript p. 255-256.

**Note (references).** (1) Kantorovich, Leonid V. (1948): “Functional analysis and applied mathematics,” *Uspekhi Matematicheskikh Nauk*, 3(6), 89-185. · No DOI, ISBN or JSTOR identifier found. (2) Nocedal, Jorge and Stephen J. Wright (2006): *Numerical Optimization*, Second Edition, Springer. · [DOI 10.1007/978-0-387-40065-5](https://doi.org/10.1007/978-0-387-40065-5)

---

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

---

[Next part](part_02.md)
