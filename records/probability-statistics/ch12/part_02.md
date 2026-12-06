[Probability and Statistics: records](../README.md) / [`ch12`](../ch12.md) / part 2 of 3

### Procedure (12.4 golden-section search)

**Depends on:** Definition (12.4 minimizer)

**Statement.**
**Golden-Section Search**. Golden-section search is designed for unimodal functions $f(x)$.

Section search is a generalization of the bisection rule. The idea is to bracket the minimum, evaluate the function at two intermediate points, and move the bracket so that it brackets the lowest intermediate points. Golden-section search makes clever use of the "golden ratio" $\varphi=(1+\sqrt{5}) / 2 \simeq 1.62$ to select the intermediate points so that the relative spacing between the brackets and intermediate points are preserved across iterations, thus reducing the number of function evaluations.

1. Start with a bracket $[a, b]$ which contains $x _ {0}$.

    (a) Compute $c=b-(b-a) / \varphi$.

    (b) Compute $d=a+(b-a) / \varphi$.

    (c) Compute $f(c)$ and $f(d)$.

    (d) These points (by construction) satisfy $a\lt c\lt d\lt b$.
2. Check if $f(a)\gt f(c)$ and $f(d)\lt f(b)$. These inequalities should hold if $[a, b]$ brackets $x _ {0}$ and $f(x)$ is unimodal.

    (a) If these inequalities do not hold, increase the bracket $[a, b]$. If the bracket cannot be further increased, either try a different (reduced) bracket or switch to an alternative method. Return to step 1.
3. Check whether $f(c)\lt f(d)$ or $f(c)\gt f(d)$. If $f(c)\lt f(d)$ :

    (a) Reset the bracket as $[a, d]$.

    (b) Rename $d$ as $b$ and drop the old $b$.

    (c) Rename $c$ as $d$.

    (d) Compute a new $c=b-(b-a) / \varphi$.

    (e) Compute $f(c)$.
4. Otherwise, if $f(c)\gt f(d)$ :

    (a) Reset the bracket as $[c, b]$.

    (b) Rename $c$ as $a$ and drop the old $a$.

    (c) Rename $d$ as $c$.

    (d) Compute a new $d=a+(b-a) / \varphi$.

    (e) Compute $f(d)$.
5. Iterate 3\&4 until convergence. Convergence obtains when $\vert b-a\vert$ is smaller than a pre-determined threshold.

The advantages of golden-section search are that it does not require derivatives and is relatively robust to the shape of $f(x)$. The main disadvantage is that it will take many iterations to converge if the initial bracket is large.

**Note (addendum).** Step 2 says unimodality and a bracket containing the minimizer should give both endpoint inequalities. A unimodal quadratic with its minimum sufficiently near the left endpoint can have a smaller value there than at c, even with an interior minimum.

**Note (addendum).** Mathematical completion: Since $\varphi = (1 + \sqrt{5})/2 \in (1, 2)$, we have $1 - \varphi^{-1} = (3 - \sqrt{5})/2 \lt (\sqrt{5} - 1)/2 = \varphi^{-1}$, verifying $a \lt c \lt d \lt b$ in step 1(d) whenever $a \lt b$. Preservation of the global minimizer $x _ {0} \in [a, b]$ across steps 3–4 requires $f$ to be *strictly unimodal* (strictly quasiconvex with unique minimizer $x _ {0}$, meaning strictly decreasing on $[a, x _ {0}]$ and strictly increasing on $[x _ {0}, b]$): if $f(c) \lt f(d)$, then $x _ {0} \lt d$ (since $x _ {0} \ge d$ would imply $f(c) \gt f(d)$ by strict decrease on $[a, x _ {0}]$), so $x _ {0} \in [a, d]$; symmetrically $f(c) \gt f(d)$ implies $x _ {0} \in [c, b]$. Steps 3–4 also omit the tie case $f(c) = f(d)$ (which occurs on step 1 for $f(x) = (x - \frac{a + b}{2})^{2}$): under strict unimodality, $f(c) = f(d)$ forces $x _ {0} \in (c, d) \subset [a, d] \cap [c, b]$, so breaking ties toward either $[a, d]$ or $[c, b]$ validly retains $x _ {0}$, whereas on functions with flat plateaus a tie can discard a narrow minimum. Among all sequential derivative-free algorithms for unimodal minimization (used in econometrics for scalar bandwidth or penalty selection, cf. `hansen_2022_econometrics :: Definition (29.5 cross-validation ridge estimator)`), golden-section search is the stationary limit of Kiefer (1953) minimax-optimal Fibonacci search.

**Note.** Section 12.4 Minimization in One Dimension. Source passage: Ch_12/Ch_12.md, lines 308-346, 350-350; manuscript p. 256-257.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Kiefer, Jack (1953): “Sequential minimax search for a maximum,” *Proceedings of the American Mathematical Society*, 4, 502-506. · [DOI 10.1090/s0002-9939-1953-0055639-3](https://doi.org/10.1090/s0002-9939-1953-0055639-3)

---

### Result (12.4 golden-section bracket length)

**Depends on:** Procedure (12.4 golden-section search)

**Regime.** Deterministic one-dimensional golden-section search on an initial bracket [a,b] for a unimodal function, with N bracket reductions.

**Delivers.** Bracket length after N iterations and the percentage reduction per iteration.

**Statement.**
At each iteration the bracket length is reduced by $100(1-1 / \phi) \simeq 38 {\char"25}$. Precision is $(b-a) \varphi^{-N}$ where $N$ is the number of iterations.

**Proof.**
Section search is a generalization of the bisection rule. The idea is to bracket the minimum, evaluate the function at two intermediate points, and move the bracket so that it brackets the lowest intermediate points. Golden-section search makes clever use of the "golden ratio" $\varphi=(1+\sqrt{5}) / 2 \simeq 1.62$ to select the intermediate points so that the relative spacing between the brackets and intermediate points are preserved across iterations, thus reducing the number of function evaluations.

1. Start with a bracket $[a, b]$ which contains $x _ {0}$.

    (a) Compute $c=b-(b-a) / \varphi$.

    (b) Compute $d=a+(b-a) / \varphi$.

    (c) Compute $f(c)$ and $f(d)$.

    (d) These points (by construction) satisfy $a\lt c\lt d\lt b$.
2. Check if $f(a)\gt f(c)$ and $f(d)\lt f(b)$. These inequalities should hold if $[a, b]$ brackets $x _ {0}$ and $f(x)$ is unimodal.

    (a) If these inequalities do not hold, increase the bracket $[a, b]$. If the bracket cannot be further increased, either try a different (reduced) bracket or switch to an alternative method. Return to step 1.
3. Check whether $f(c)\lt f(d)$ or $f(c)\gt f(d)$. If $f(c)\lt f(d)$ :

    (a) Reset the bracket as $[a, d]$.

    (b) Rename $d$ as $b$ and drop the old $b$.

    (c) Rename $c$ as $d$.

    (d) Compute a new $c=b-(b-a) / \varphi$.

    (e) Compute $f(c)$.
4. Otherwise, if $f(c)\gt f(d)$ :

    (a) Reset the bracket as $[c, b]$.

    (b) Rename $c$ as $a$ and drop the old $a$.

    (c) Rename $d$ as $c$.

    (d) Compute a new $d=a+(b-a) / \varphi$.

    (e) Compute $f(d)$.
5. Iterate 3\&4 until convergence. Convergence obtains when $\vert b-a\vert$ is smaller than a pre-determined threshold.

**Note (printed slip).** The percentage-reduction formula prints straight ϕ in 1 − 1/ϕ for the golden ratio, which the algorithm and the precision formula denote by cursive φ.

**Note (addendum).** Mathematical completion (omitted proof of golden-ratio optimality, point reuse, and bracket length): To see why the contraction ratio $\tau := \varphi^{-1} = (\sqrt{5} - 1)/2 \approx 0.61803$ (where $\varphi = (1 + \sqrt{5})/2 \approx 1.61803$) is *uniquely* determined by symmetric single-evaluation reuse, place symmetric interior testpoints $c _ {k} = b _ {k} - \tau L _ {k}$ and $d _ {k} = a _ {k} + \tau L _ {k}$ with $\tau \in (1/2, 1)$ on $[a _ {k}, b _ {k}]$ of length $L _ {k} = b _ {k} - a _ {k} \gt 0$, so both candidate sub-brackets $[a _ {k}, d _ {k}]$ and $[c _ {k}, b _ {k}]$ have length $L _ {k+1} = \tau L _ {k}$. If $[a _ {k+1}, b _ {k+1}] = [a _ {k}, d _ {k}]$, the surviving interior point $c _ {k}$ sits at relative offset $(c _ {k} - a _ {k+1})/L _ {k+1} = (1 - \tau)/\tau \in (0, 1)$; reusing $c _ {k}$ as one of $\lbrace c _ {k+1}, d _ {k+1}\rbrace = \lbrace a _ {k+1} + (1 - \tau)L _ {k+1},\thinspace a _ {k+1} + \tau L _ {k+1}\rbrace$ requires either $(1 - \tau)/\tau = 1 - \tau$ (giving $\tau = 1$, no reduction) or $(1 - \tau)/\tau = \tau \iff \tau^{2} + \tau - 1 = 0$, whose unique positive root is $\tau = (\sqrt{5} - 1)/2 = \varphi^{-1}$ (Kiefer (1953)), with per-step reduction $1 - \tau = \tau^{2} = \varphi^{-2} \approx 0.38197$ ($38.20{\char"25}$). Indeed, with $\tau = \varphi^{-1}$ and $1 - \tau = \varphi^{-2}$, on $[a _ {k+1}, b _ {k+1}] = [a _ {k}, d _ {k}]$ we have $c _ {k} - a _ {k+1} = \varphi^{-2}L _ {k} = \varphi^{-1}L _ {k+1}$, so $c _ {k} = d _ {k+1}$; symmetrically on $[a _ {k+1}, b _ {k+1}] = [c _ {k}, b _ {k}]$ we have $b _ {k+1} - d _ {k} = \varphi^{-2}L _ {k} = \varphi^{-1}L _ {k+1}$, so $d _ {k} = c _ {k+1}$. By induction over $N \ge 0$ reductions ($N + 2$ interior evaluations), $b _ {N} - a _ {N} = (b - a)\varphi^{-N}$, and for strictly unimodal $f$ on $[a, b]$, $x _ {0} \in [a _ {N}, b _ {N}]$ gives $\max(\vert a _ {N} - x _ {0}\vert, \vert b _ {N} - x _ {0}\vert) \le (b - a)\varphi^{-N}$ and $\vert(a _ {N} + b _ {N})/2 - x _ {0}\vert \le \frac{1}{2}(b - a)\varphi^{-N}$.

**Note.** The preceding passage explains the preserved relative spacing and specifies the two possible bracket updates. It gives the geometric rationale for the factor without a separate algebraic derivation. Section 12.4 Minimization in One Dimension. Source passage: Ch_12/Ch_12.md, lines 348-348; proof lines 310-346; manuscript p. 257.

**Note (references).** (1) Kiefer, Jack (1953): “Sequential minimax search for a maximum,” *Proceedings of the American Mathematical Society*, 4, 502-506. · [DOI 10.1090/s0002-9939-1953-0055639-3](https://doi.org/10.1090/s0002-9939-1953-0055639-3)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch12.lean#L107-L139)

---

### Procedure (12.5 combining minimization methods)

**Depends on:** Procedure (12.4 grid search for a minimizer), Procedure (12.4 golden-section search), Procedure (12.4 scalar Newton minimization)

**Statement.**
Minimization methods can be combined. A coarse grid search can be used to test out a criterion to get an initial sense of its shape. Golden search is useful to start iteration as it avoids shape assumptions. Iteration can switch to the Newton method when the bracket has been reduced to a region where the function is convex.

**Note (addendum).** Mathematical completion: Note two qualifications when hybridizing these methods: first, `Procedure (12.4 golden-section search)` still relies on unimodality on the active bracket to avoid discarding the global minimizer (so an initial coarse grid search must be fine enough to isolate a unimodal bracket around the global valley); second, as `Example (12.4 Newton minimization iterations)` shows at $x _ {1} = 4$ on the globally strictly convex function $f(x) = -\log(x) + x/2$, switching to undamped Newton on a convex bracket $[a _ {k}, b _ {k}]$ can still jump outside $[a _ {k}, b _ {k}]$ unless safeguarded (accepting the Newton or parabolic step only when it falls strictly inside $(a _ {k}, b _ {k})$ and reduces $f$, otherwise falling back to a golden-section or bisection step, as in Brent (1973)).

**Note.** Section 12.5 Failures of Minimization. Source passage: Ch_12/Ch_12.md, lines 370-370; manuscript p. 259.

**Note (references).** (1) Brent, Richard P. (1973): *Algorithms for Minimization without Derivatives*, Prentice-Hall. · [ISBN 0-13-022335-2](https://openlibrary.org/books/OL4739237M)

---

### Definition (12.6 vector minimizer)

**Depends on:** Definition (12.4 minimizer)

**Statement.**
The goal is to find the $m \times 1$ minimizer

$$
    x _ {0}=\underset{x}{\mathop{\mathrm{argmin}}\nolimits} f(x) .
$$

**Note (addendum).** Mathematical completion: For $f : \Theta \to ℝ$ on $\Theta \subseteq ℝ^{m}$ ($m \ge 1$), $\mathop{\mathrm{argmin}}\nolimits _ {x \in \Theta}f(x) := \lbrace x _ {0} \in \Theta : \forall x \in \Theta,\thinspace f(x _ {0}) \le f(x)\rbrace$ is nonempty if $\Theta$ is nonempty compact and $f$ is continuous (Magnus and Neudecker (2019, Theorem 7.1), or if $\Theta$ is nonempty closed and $f$ is lower semicontinuous and coercive, $\lim _ {\Vert x\Vert _ {2} \to \infty, x \in \Theta}f(x) = +\infty$), and is a singleton if $f$ is strictly convex on convex $\Theta$. For interior local optimality at $x _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$: (1) *First- and second-order necessary conditions* (Magnus and Neudecker (2019, Theorem 7.2)): if $f$ is Fréchet differentiable at $x _ {0}$, then $g(x _ {0}) = 0$ (interiority is essential, as $f(x) = a^{\prime}x$ on $\lbrace\Vert x\Vert _ {2} \le 1\rbrace$ shows), and if $f$ is twice Fréchet differentiable at $x _ {0}$, then $𝑯(x _ {0}) \ge 0$ (`Definition (A.11 positive semi-definite matrix)`); (2) *Second-order sufficient condition* (Magnus and Neudecker (2019, Theorem 7.4)): if $f$ is twice Fréchet differentiable at $x _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$ with $g(x _ {0}) = 0$ and $𝑯(x _ {0}) \gt 0$ (`Definition (A.11 positive definite matrix and matrix ordering)`), Rayleigh's bound $u^{\prime}𝑯(x _ {0})u \ge \lambda _ {\min}(𝑯(x _ {0}))\Vert u\Vert _ {2}^{2}$ (Horn and Johnson (2012, Theorem 4.2.2)) gives $f(x) \ge f(x _ {0}) + \frac{1}{4}\lambda _ {\min}(𝑯(x _ {0}))\Vert x - x _ {0}\Vert _ {2}^{2}$ near $x _ {0}$, ensuring a strict local minimum (and the global minimum if $f$ is convex on convex $\Theta$, Magnus and Neudecker (2019, Theorem 7.8); neither condition is reversible when $\det 𝑯(x _ {0}) = 0$, as $x _ {1}^{2} - x _ {2}^{4}$ and $\Vert x\Vert _ {2}^{4}$ show). In econometric M-estimation (`hansen_2022_econometrics :: Definition (22.1 m-estimator and criterion function)` and `hansen_2022_econometrics :: Theorem 22.1`), approximate numerical minimization within $o _ {p}(1)$ suffices for consistency (Newey and McFadden (1994, Theorem 2.1)) and within $o _ {p}(n^{-1})$ suffices for $\sqrt{n}$-asymptotic normality (Newey and McFadden (1994, Theorem 7.1)).

**Note.** Section 12.6 Minimization in Multiple Dimensions. Source passage: Ch_12/Ch_12.md, lines 376-380; manuscript p. 259.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (3) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219) (4) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

---

### Procedure (12.6 multidimensional grid search)

**Depends on:** Definition (12.6 vector minimizer)

**Statement.**
**Grid Search**. Let [ $a, b$ ] be an $m$-dimensional bracket for $x _ {0}$ in the sense that $a \leq x _ {0} \leq b$. For some integer $G$ create a grid of values on each axis. Taking all combinations we obtain $G^{m}$ gridpoints $x _ {i}$. The function $f\left(x _ {i}\right)$ is evaluated at each gridpoint and the point selected which minimizes $f\left(x _ {i}\right)$. The computational cost of grid search increases exponentially with $m$. It has the advantage of providing a full characterization of the function $f(x)$. The disadvantages are high computation cost if $G$ is moderately large, and imprecision if the number of gridpoints $G$ is small.

**Note (addendum).** Mathematical completion: Here $a \le x _ {0} \le b$ denotes the componentwise hyperrectangle $\prod _ {j=1}^{m}[a _ {j}, b _ {j}] \subset ℝ^{m}$. Using $G \ge 2$ equally spaced points per coordinate gives step sizes $h _ {j} = (b _ {j} - a _ {j})/(G - 1)$, so every $x \in \prod _ {j=1}^{m}[a _ {j}, b _ {j}]$ lies within Euclidean distance $\frac{1}{2}(\sum _ {j=1}^{m}h _ {j}^{2})^{1/2}$ of a grid point. If $f$ is $L$-Lipschitz with respect to $\Vert\cdot\Vert _ {2}$ on the box and $x _ {0}$ lies in the box, the grid minimizer $\widehat{x} _ {G}$ satisfies $0 \le f(\widehat{x} _ {G}) - f(x _ {0}) \le \frac{L}{2}(\sum _ {j=1}^{m}h _ {j}^{2})^{1/2}$ (so achieving worst-case objective accuracy ${\varepsilon \gt 0}$ over $L$-Lipschitz functions requires $G^{m} = \Omega((\sqrt{m}/\varepsilon)^{m})$ evaluations — the curse of dimensionality), whereas bounding $\Vert\widehat{x} _ {G} - x _ {0}\Vert _ {2}$ additionally requires a quantitative quadratic growth or strong convexity bound $f(x) - f(x _ {0}) \ge \frac{\mu}{2}\Vert x - x _ {0}\Vert _ {2}^{2}$ (${\mu \gt 0}$).

**Note.** Section 12.6 Minimization in Multiple Dimensions. Source passage: Ch_12/Ch_12.md, lines 382-382; manuscript p. 259.

---

### Procedure (12.6 steepest descent)

**Depends on:** Definition (12.2 gradient), Definition (12.4 line search), Procedure (12.4 backtracking)

**Statement.**
**Steepest Descent**. Also known as **gradient descent**, this method is appropriate for differentiable functions. The iteration sequence is

$$
    g _ {i}  =\frac{\partial}{\partial x} f\left(x _ {i}\right)
$$

$$
    \alpha _ {i}  =\underset{\alpha}{\mathop{\mathrm{argmin}}\nolimits} f\left(x _ {i}-\alpha g _ {i}\right)  \qquad (12.1)
$$

$$
    x _ {i+1}  =x _ {i}-\alpha _ {i} g _ {i} .
$$

The vector $g$ is called the **direction** and the scalar $\alpha$ is called the **step length**.

The minimization (12.1) can be replaced by the backtracking algorithm to produce an approximation which reduces (but only approximately minimizes) the criterion at each iteration.

The method requires a starting value $x _ {1}$ and an algorithm to calculate the first derivative.

The method can work well when the function $f(x)$ is convex or "well behaved" but can fail to converge in other cases. In some cases it can be useful as a starting method as it can swiftly move through the first iterations.

**Proof.**
A motivation for the method is that for some $\alpha\gt0, f\left(x _ {i}-\alpha g _ {i}\right)\lt f\left(x _ {i}\right)$. Thus each iteration reduces $f(x)$. Gradient descent can be intrepreted as making a local linear approximation to $f(x)$.

**Note (addendum).** Mathematical completion: In the proof, strict decrease $f(x _ {i} - \alpha g _ {i}) \lt f(x _ {i})$ for small ${\alpha \gt 0}$ requires $x _ {i} \in \mathop{\mathrm{int}}\nolimits(\Theta)$, $f$ Fréchet differentiable at $x _ {i}$ (Magnus and Neudecker (2019, Definition 5.2)), and $g _ {i} \ne 0$: then $f(x _ {i} - \alpha g _ {i}) - f(x _ {i}) = -\alpha\Vert g _ {i}\Vert _ {2}^{2} + o(\alpha) \lt 0$ for sufficiently small ${\alpha \gt 0}$ (and by Cauchy–Schwarz $-g _ {i}/\Vert g _ {i}\Vert _ {2}$ uniquely solves $\min _ {\Vert d\Vert _ {2}=1}g _ {i}^{\prime}d$, whereas at $g _ {i} = 0$ the algorithm is already stationary). In (12.1), $\alpha$ should be restricted to ${\alpha \ge 0}$ with $x _ {i} - \alpha g _ {i} \in \Theta$, and attainment of $\alpha _ {i}$ requires closedness and coercivity of $\lbrace x \in \Theta : f(x) \le f(x _ {1})\rbrace$; when backtracking replaces (12.1), $f^{\prime}(x _ {i})/f^{\prime\prime}(x _ {i})$ in `Procedure (12.4 backtracking)` is replaced by $g _ {i}$ with the Armijo condition $f(x _ {i} - \alpha _ {i}g _ {i}) \le f(x _ {i}) - c _ {1}\alpha _ {i}\Vert g _ {i}\Vert _ {2}^{2}$ ($c _ {1} \in (0, 1){}$). If $f \in C^{1}(ℝ^{m})$ is bounded below with $L$-Lipschitz gradient, exact or Wolfe line search guarantees $\lim _ {i \to \infty}\Vert g _ {i}\Vert _ {2} = 0$ by Zoutendijk's theorem (Nocedal and Wright (2006, Theorem 3.2)), and if $0 \lt \mu 𝑰 _ {m} \le 𝑯(x) \le L𝑰 _ {m}$ ($\kappa = L/\mu$, cf. Horn and Johnson (2012, Theorem 4.2.2)), exact line search satisfies the Kantorovich linear contraction $f(x _ {i+1}) - f(x _ {0}) \le (\frac{\kappa - 1}{\kappa + 1})^{2}(f(x _ {i}) - f(x _ {0}))$ (Nocedal and Wright (2006, Theorem 3.3)).

**Note.** The motivation follows the direction and step-length definitions. The text explains the decrease along the negative gradient. Section 12.6 Minimization in Multiple Dimensions. Source passage: Ch_12/Ch_12.md, lines 386-400, 402-404, 412-412; proof lines 401-401; manuscript p. 259-260.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219) (3) Nocedal, Jorge and Stephen J. Wright (2006): *Numerical Optimization*, Second Edition, Springer. · [DOI 10.1007/978-0-387-40065-5](https://doi.org/10.1007/978-0-387-40065-5)

---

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

---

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

---

### Procedure (12.6 Newton eigenvalue modification)

**Depends on:** Procedure (12.6 multivariate Newton minimization)

**Statement.**
One method is to bound or modify the eigenvalues of $𝑯$. A simple solution is to replace the eigenvalues by their absolute values. A method that implements this is as follows. Calculate $\lambda _ {\text {min }}(𝑯)$. If it is positive no modification is necessary. Otherwise, calculate the spectral decomposition

$$
    𝑯=𝑸^{\prime} \Lambda 𝑸
$$

where $𝑸$ is the matrix of eigenvectors of $𝑯$ and $\Lambda=\mathop{\mathrm{diag}}\nolimits\left\lbrace\lambda _ {1}, \ldots, \lambda _ {m}\right\rbrace$ the associated eigenvalues. Define the function

$$
    c(\lambda)=\frac{1}{\vert\lambda\vert} \mathbb{1}\lbrace\lambda \neq 0\rbrace .
$$

This inverts the absolute value of $\lambda$ if $\lambda$ is non-zero, otherwise equals zero. Set

$$
    \begin{aligned}
    \Lambda^{\ast} & =\mathop{\mathrm{diag}}\nolimits\left\lbrace c\left(\lambda _ {1}\right), \ldots, c\left(\lambda _ {m}\right)\right\rbrace \cr
    𝑯^{\ast-1} & =𝑸^{\prime} \Lambda^{\ast} 𝑸 .
    \end{aligned}
$$

$𝑯^{\ast-1}$ can be defined for all Hessians $𝑯$ and is positive semi-definite. $𝑯^{\ast-1}$ can be used in place of $𝑯^{-1}$ in the Newton iteration sequence.

**Note (printed slip).** Under the standard convention that the eigenvectors form the columns of Q (as in MATLAB eig, R eigen, and Appendix A of Econometrics), the spectral decomposition and modified inverse are H = QΛQ′ and H*⁻¹ = QΛ\*Q′; writing Q′ΛQ and Q′Λ\*Q places the eigenvectors in the rows of Q.

**Note (addendum).** Mathematical completion: First, the real spectral decomposition $𝑯 = 𝑸\boldsymbol{\Lambda}𝑸^{\prime}$ requires $𝑯$ to be symmetric ($f \in C^{2}$) and $𝑸$ to be chosen *orthogonal* ($𝑸^{\prime}𝑸 = 𝑸𝑸^{\prime} = 𝑰 _ {m}$, Horn and Johnson (2012, Theorem 4.1.5); `hansen_2022_econometrics :: Theorem A.2` and `hansen_2022_econometrics :: Result (A.9 spectral decomposition of a symmetric matrix inverse)`). Second, the stated rule $c(\lambda) = \vert\lambda\vert^{-1}\mathbb{1}\lbrace\lambda \ne 0\rbrace$ has two serious pathologies near zero eigenvalues: (1) if $\lambda _ {k} = 0$ and $0 \ne g _ {i} \in \ker(𝑯 _ {i})$ (for instance, $m = 1$ and $f(x) = \frac{1}{3}x^{3} - x$ at $x _ {1} = 0$, where $g _ {1} = -1$ and $H _ {1} = 0$), then $𝑯 _ {i}^{\ast-1}g _ {i} = 0$ and the algorithm freezes permanently at a non-stationary point; (2) as $\vert\lambda _ {k}\vert \to 0^{+}$, $c(\lambda _ {k}) = \vert\lambda _ {k}\vert^{-1} \to +\infty$ is discontinuous at ${0}$ and produces unbounded, ill-conditioned steps near $\lbrace\det 𝑯(x) = 0\rbrace$. Standard modifications (Gill et al. (1981); Nocedal and Wright (2006, Section 3.4)) either floor small eigenvalues using ${\delta \gt 0}$ via $\tilde{c}(\lambda) = \max(\vert\lambda\vert, \delta)^{-1}$ — making $\widetilde{𝑯} _ {i}^{-1} \gt 0$ strictly positive definite with $g _ {i}^{\prime}(-\widetilde{𝑯} _ {i}^{-1}g _ {i}) \le -(\Vert 𝑯 _ {i}\Vert _ {\mathrm{op}} \vee \delta)^{-1}\Vert g _ {i}\Vert _ {2}^{2} \lt 0$ for all $g _ {i} \ne 0$ — or add a Levenberg–Marquardt / ridge shift $𝑯 _ {i} + \tau _ {i}𝑰 _ {m} \gt 0$ with $\tau _ {i} \gt \max(0, -\lambda _ {\min}(𝑯 _ {i}))$ (Horn and Johnson (2012, Theorem 4.1.10); cf. `hansen_2022_econometrics :: Result (29.5 full rank of ridge inverse)`).

**Note.** Section 12.6 Minimization in Multiple Dimensions. Source passage: Ch_12/Ch_12.md, lines 471-492; manuscript p. 261.

**Note (references).** (1) Gill, Philip E., Walter Murray, and Margaret H. Wright (1981): *Practical Optimization*, Academic Press. · [ISBN 0-12-283950-1](https://openlibrary.org/isbn/0122839501) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (4) Nocedal, Jorge and Stephen J. Wright (2006): *Numerical Optimization*, Second Edition, Springer. · [DOI 10.1007/978-0-387-40065-5](https://doi.org/10.1007/978-0-387-40065-5)

---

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

---

[Previous part](part_01.md) · [Next part](part_03.md)
