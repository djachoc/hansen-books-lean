[Probability and Statistics: records](../README.md) / [`ch12`](../ch12.md) / part 3 of 3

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

---

### Procedure (12.6 trust-region size update)

**Depends on:** Procedure (12.6 trust-region minimization)

**Statement.**
We mentioned above that the trust region $\Delta$ constant can be modified across iterations. Here is a standard recommendation, where we now index $\Delta _ {i}$ by iteration.

1. After calculating the iteration $x _ {i+1}=x _ {i}-\left(𝑯 _ {i}+\alpha _ {i} 𝑫\right)^{-1} g _ {i}$, calculate the percentage improvement in the function relative to that predicted by the approximation (12.4). This is

$$
    \rho _ {i}=\frac{f\left(x _ {i}\right)-f\left(x _ {i+1}\right)}{-g _ {i}^{\prime}\left(x _ {i+1}-x _ {i}\right)-\frac{1}{2}\left(x _ {i+1}-x _ {i}\right)^{\prime} 𝑯 _ {i}\left(x _ {i+1}-x _ {i}\right)} .
$$

2. If $\rho _ {i} \geq 0.9$ then increase $\Delta _ {i}$, e.g. $\Delta _ {i+1}=2 \Delta _ {i}$.
3. If $0.1 \leq \rho _ {i} \geq 0.9$ then keep $\Delta _ {i}$ constant.
4. If $\rho _ {i}\lt0.1$ then decrease $\Delta _ {i}$, e.g. $\Delta _ {i+1}=\frac{1}{2} \Delta _ {i}$.

This modification increases $\Delta$ when the quadratic approximation is excellent and decreases $\Delta$ when the quadratic approximation is poor.

**Referenced equations:**

$$
    f(x) \simeq f\left(x _ {i}\right)+g _ {i}^{\prime}\left(x-x _ {i}\right)+\frac{1}{2}\left(x-x _ {i}\right)^{\prime} 𝑯 _ {i}\left(x-x _ {i}\right) . \qquad (12.4)
$$

**Note (printed slip).** Step 3 prints 0.1 ≤ ρᵢ ≥ 0.9 where the middle case between steps 2 and 4 requires 0.1 ≤ ρᵢ < 0.9.

**Note (addendum).** Mathematical completion: Two details are essential for well-posedness and global convergence: (1) *Positivity of predicted reduction*: when the candidate step $p _ {i} = x _ {\mathrm{trial}} - x _ {i}$ globally solves the trust-region subproblem (`Procedure (12.6 trust-region minimization)`, so $(𝑯 _ {i} + \alpha _ {i}𝑫)p _ {i} = -g _ {i}$ with $\alpha _ {i} \ge 0$ and $𝑯 _ {i} + \alpha _ {i}𝑫 \ge 0$) at a non-stationary iterate ($p _ {i} \ne 0$), substituting $-g _ {i} = (𝑯 _ {i} + \alpha _ {i}𝑫)p _ {i}$ into the denominator of $\rho _ {i}$ gives $\mathop{\mathrm{pred}}\nolimits _ {i} := -g _ {i}^{\prime}p _ {i} - \frac{1}{2}p _ {i}^{\prime}𝑯 _ {i}p _ {i} = \frac{1}{2}p _ {i}^{\prime}(𝑯 _ {i} + \alpha _ {i}𝑫)p _ {i} + \frac{1}{2}\alpha _ {i}p _ {i}^{\prime}𝑫p _ {i} \gt 0$ (strictly positive both when $\alpha _ {i} \gt 0$, since $p _ {i}^{\prime}𝑫p _ {i} = \Delta _ {i} \gt 0$, and when $\alpha _ {i} = 0$ with $𝑯 _ {i} \gt 0$ and $g _ {i} \ne 0$); (2) *Step rejection on poor or negative improvement*: the text writes $x _ {i+1}$ unconditionally before checking $\rho _ {i}$, but whenever $\rho _ {i} \le \eta$ ($\eta \in [0, 0.1]$, in particular whenever $\rho _ {i} \le 0$ so $f(x _ {\mathrm{trial}}) \ge f(x _ {i}){}$), the trial step must be *rejected* by setting $x _ {i+1} = x _ {i}$ while shrinking $\Delta _ {i+1} = \frac{1}{2}\Delta _ {i}$ (Nocedal and Wright (2006, Section 4.1) and Nocedal and Wright (2006, Theorem 4.5); note also that in (12.5) $\Delta _ {i}$ is the squared $𝑫$-norm radius, so scaling $\Delta _ {i}$ by ${2}$ or ${1}/2$ scales the linear radius by $\sqrt{2}$ or $1/\sqrt{2}$).

**Note.** Section 12.6 Minimization in Multiple Dimensions. Source passage: Ch_12/Ch_12.md, lines 575-587; manuscript p. 264.

**Note (references).** (1) Nocedal, Jorge and Stephen J. Wright (2006): *Numerical Optimization*, Second Edition, Springer. · [DOI 10.1007/978-0-387-40065-5](https://doi.org/10.1007/978-0-387-40065-5)

---

### Procedure (12.6 Nelder-Mead)

**Depends on:** Definition (12.6 vector minimizer)

**Statement.**
**Nelder-Mead method**. This method is appropriate for potentially non-differentiable functions $f(x)$. It is a direct search method, also called the **downhill simplex** method.

Recall, $m$ is the dimension of $x$. Let $\left\lbrace x _ {1}, \ldots, x _ {m+1}\right\rbrace$ be a set of linearly independent **testpoints** arranged in a **simplex**, meaning that none are in the interior of their convex hull. For example, when $m=2$ the set $\left\lbrace x _ {1}, x _ {2}, x _ {3}\right\rbrace$ should be the vertices of a triangle. The set is updated by replacing the highest point with a reflected point. This is achieved by applying the following operations.

1. **Order** the elements so that $f\left(x _ {1}\right) \leq f\left(x _ {2}\right) \leq \cdots \leq f\left(x _ {m+1}\right)$.

   The goal is to discard the highest point $x _ {m+1}$ and replace it by a better point.

2. Calculate $c=m^{-1} \sum _ {i=1}^{m} x _ {i}$, the **center point** of the best $m$ points. For example, when $m=3$ the center point is the midpoint of the side opposite the highest point.
3. **Reflect** $x _ {m+1}$ across $c$, by setting $x _ {r}=2 c-x _ {m+1}$. The idea is to go the opposite direction of the current highest point.

   If $f\left(x _ {1}\right) \leq f\left(x _ {r}\right) \leq f\left(x _ {m}\right)$ then replace $x _ {m+1}$ with $x _ {r}$. Retun to step 1 and repeat.

4. If $f\left(x _ {r}\right) \leq f\left(x _ {1}\right)$ then compute the **expanded** point $x _ {e}=2 x _ {r}-c$. Replace $x _ {m+1}$ with either $x _ {e}$ or $x _ {r}$, depending if $f\left(x _ {e}\right) \leq f\left(x _ {r}\right)$ or conversely. The idea is to expand the simplex if it produces a greater improvement. Return to step 1 and repeat.
5. Compute the **contracted** point $x _ {c}=\left(x _ {m+1}+c\right) / 2$. If $f\left(x _ {c}\right) \leq f\left(x _ {m+1}\right)$ then replace $x _ {m+1}$ with $x _ {c}$. Return to step 1 and repeat. The idea is that reflection did not result in an improvement so reduce the size of the simplex.
6. **Shrink** all points but $x _ {1}$ by the rule $x _ {i}=\left(x _ {i}+x _ {1}\right) / 2$. Return to step 1 and repeat. This step only arises in extreme cases.

The operations are repeated until a stopping rule is reached, at which point the lowest value $x _ {1}$ is taken as the output.

Nelder-Mead is suitable for non-differentiable or difficult-to-optimize functions. It is computationally slow, especially in high dimensions. It is not guarenteed to converge, and can converge to a local minimum rather than the global minimum.

**Note (printed slip).** Step 2 gives m = 3 for the midpoint of the side opposite the worst point, a description of the triangle in dimension m = 2.

**Note (addendum).** The text calls the m + 1 testpoints in m dimensions linearly independent. This is impossible for m + 1 vectors in that space, while the vertices of a nondegenerate simplex are affinely independent.

**Note (addendum).** Step 5 places “Return to step 1 and repeat” after the conditional contraction, without qualifying the return. Taken literally this makes step 6 unreachable when the contraction fails, precisely the case that needs the shrink.

**Note (addendum).** Mathematical completion: Beyond affine independence of $\lbrace x _ {1}, \dots, x _ {m+1}\rbrace$ ($\det[x _ {2} - x _ {1}, \dots, x _ {m+1} - x _ {1}] \ne 0$, preserved in exact arithmetic since reflection, expansion, contraction, and shrink scale simplex volume by ${1}, 2, 1/2$, and $2^{-m}$) and qualifying step 5 so step 6 executes when contraction fails, standard Nelder–Mead (Lagarias et al. (1998)) enforces *strict* acceptance inequalities ($f(x _ {1}) \le f(x _ {r}) \lt f(x _ {m})$ in step 3; $f(x _ {r}) \lt f(x _ {1})$ and $f(x _ {e}) \lt f(x _ {r})$ in step 4; $f(x _ {c}) \lt f(x _ {m+1})$ in step 5, distinguishing outside contraction $x _ {o c} = (c + x _ {r})/2$ when $f(x _ {m}) \le f(x _ {r}) \lt f(x _ {m+1})$ from inside contraction $x _ {i c} = (c + x _ {m+1})/2$ when $f(x _ {r}) \ge f(x _ {m+1}){}$) to prevent $\text{period-}{2}$ reflection cycling on ties. Even with strict rules, while convergence holds in dimension $m = 1$ on strictly convex $f$ with bounded level sets (Lagarias et al. (1998, Theorem 4.1)), McKinnon (1998) constructed a $C^{2}$ *strictly convex* function on $ℝ^{2}$ ($f(x _ {1}, x _ {2}) = \theta\phi x _ {1}^{2} + x _ {2} + x _ {2}^{2}$ for $\theta = 6, \phi = 60$) on which Nelder–Mead repeatedly contracts along $x _ {1}$ and converges to $(0, 0)$ where $\nabla f(0, 0) = (0, 1)^{\prime} \ne 0$. Consequently, for structured nonsmooth convex econometric problems one uses guaranteed convex solvers instead — linear programming / interior-point methods for LAD and quantile regression (`hansen_2022_econometrics :: Definition (24.3 LAD estimator)` and `hansen_2022_econometrics :: Definition (24.6 quantile regression estimator)`) and coordinate descent, proximal soft-thresholding, or LARS for Lasso (`hansen_2022_econometrics :: Definition (29.8 Lasso estimator)`, `hansen_2022_econometrics :: Result (29.8 Lasso under orthogonal regressors)`, and `hansen_2022_econometrics :: Procedure (29.10 modified LARS algorithm for Lasso path)`).

**Note.** Section 12.6 Minimization in Multiple Dimensions. Source passage: Ch_12/Ch_12.md, lines 593-610, 624-624; manuscript p. 264-266.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Lagarias, Jeffrey C., James A. Reeds, Margaret H. Wright, and Paul E. Wright (1998): “Convergence properties of the Nelder-Mead simplex method in low dimensions,” *SIAM Journal on Optimization*, 9, 112-147. · [DOI 10.1137/s1052623496303470](https://doi.org/10.1137/s1052623496303470) (3) McKinnon, Ken I. M. (1998): “Convergence of the Nelder-Mead simplex method to a nonstationary point,” *SIAM Journal on Optimization*, 9, 148-158. · [DOI 10.1137/s1052623496303482](https://doi.org/10.1137/s1052623496303482)

---

### Definition (12.7 equality-constrained minimum)

**Depends on:** Definition (12.4 minimizer)

**Statement.**
**Equality Constraints**. The general problem is

$$
    x _ {0}=\underset{x}{\mathop{\mathrm{argmin}}\nolimits} f(x)
$$

subject to

$$
    h(x)=0 .
$$

**Note (addendum).** Mathematical completion: For $f : U \to ℝ$ and $h : U \to ℝ^{\ell}$ on $U \subseteq ℝ^{m}$ (cf. `hansen_2022_econometrics :: Definition (8.14 nonlinear equality constraint)` and `hansen_2022_econometrics :: Definition (8.14 nonlinearly constrained estimators)`), writing $x _ {0} = \mathop{\mathrm{argmin}}\nolimits _ {x \in U : h(x) = 0}f(x)$ presupposes that the feasible set $ℱ = \lbrace x \in U : h(x) = 0\rbrace$ is nonempty; if $U$ is closed, $h$ is continuous (so $ℱ$ is closed), and $f$ is continuous and coercive on $ℱ$ (so the sublevel set $\lbrace x \in ℱ : f(x) \le f(\bar{x})\rbrace$ is compact for $\bar{x} \in ℱ$), a global constrained minimizer exists by Weierstrass's theorem (Magnus and Neudecker (2019, Theorem 7.1)). Whenever $h$ is nonlinear, $ℱ$ is generally nonconvex even if the components of $h$ are convex, so global uniqueness is typically guaranteed when $h(x) = 𝑨x - b$ is affine and $f$ is strictly convex on $ℱ$ (Magnus and Neudecker (2019, Theorem 7.13)).

**Note.** Section 12.7 Constrained Optimization. Source passage: Ch_12/Ch_12.md, lines 630-640; manuscript p. 266.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

---

### Procedure (12.7 Lagrange multiplier method)

**Depends on:** Definition (12.7 equality-constrained minimum)

**Statement.**
In some cases the constraints can be eliminated by substitution. In other cases this cannot be done easily, or it is more convenient to write the problem in the above format. In this case the standard approach to minimization is **Lagrange multiplier** methods. Define the Lagrangian

$$
    ℒ(x, \lambda)=f(x)+\lambda^{\prime} h(x) .
$$

Let $\left(x _ {0}, \lambda _ {0}\right)$ be the stationary points of $ℒ(x, \lambda)$ (they satisfy a saddlepoint condition). These can be found by analogs of the Newton method, BFGS or Nelder-Mead.

**Note (addendum).** Mathematical completion: Four analytical qualifications govern formalization and computation (cf. `hansen_2022_econometrics :: Result (8.5 minimum distance solution)` and `hansen_2022_econometrics :: Theorem 8.10`): (1) *Constraint qualification* (Magnus and Neudecker (2019, Theorem 7.10)): for $f, h \in C^{1}(U)$ on open $U \subseteq ℝ^{m}$ ($h : U \to ℝ^{\ell}$, $\ell \lt m$), a local constrained minimizer $x _ {0}$ need *not* admit a multiplier $\lambda _ {0}$ without a regularity condition — for $f(x) = x$ subject to $h(x) = x^{3} = 0$, $x _ {0} = 0$ is the unique minimizer yet $\frac{\partial}{\partial x}ℒ(0, \lambda) = 1 \ne 0$ for all $\lambda$; under the linear independence constraint qualification $\mathop{\mathrm{rank}}\nolimits 𝑱 _ {h}(x _ {0}) = \ell$ ($𝑱 _ {h}(x) := \frac{\partial}{\partial x^{\prime}}h(x){}$), the Implicit Function Theorem (Magnus and Neudecker (2019, Theorem 7.14)) yields a *unique* $\lambda _ {0} \in ℝ^{\ell}$ with $\nabla f(x _ {0}) + 𝑱 _ {h}(x _ {0})^{\prime}\lambda _ {0} = 0$ and $h(x _ {0}) = 0$ (where $-\lambda _ {0}$ measures the marginal shadow price of relaxing $h(x) = b$, Magnus and Neudecker (2019, Section 7.16)); (2) *Tangent-space and bordered-Hessian second-order conditions*: for $f, h \in C^{2}(U)$ under $\mathop{\mathrm{rank}}\nolimits 𝑱 _ {h}(x _ {0}) = \ell$, $v^{\prime}\nabla _ {xx}^{2}ℒ(x _ {0}, \lambda _ {0})v \ge 0$ on $\ker 𝑱 _ {h}(x _ {0})$ is necessary (Nocedal and Wright (2006, Theorem 12.5)) and ${\gt 0}$ on $\ker 𝑱 _ {h}(x _ {0}) \setminus \lbrace0\rbrace$ is sufficient (Magnus and Neudecker (2019, Theorem 7.11); Nocedal and Wright (2006, Theorem 12.6)) — equivalently, assuming the first $\ell$ columns $𝑩 _ {\ell}$ of $𝑱 _ {h}(x _ {0})$ are nonsingular, $(-1)^{\ell}\det\boldsymbol{\Delta} _ {r} \gt 0$ for all $r = \ell + 1, \dots, m$ on the $(\ell + r) \times (\ell + r)$ bordered Hessian $\boldsymbol{\Delta} _ {r}$ with top row $(𝟎 _ {\ell \times \ell},\thinspace 𝑩 _ {r})$ and bottom row $(𝑩 _ {r}^{\prime},\thinspace [\nabla _ {xx}^{2}ℒ(x _ {0}, \lambda _ {0})] _ {1:r, 1:r})$ (Magnus and Neudecker (2019, Theorem 7.12)); (3) *Global sufficiency*: if $x \mapsto ℒ(x, \lambda _ {0})$ is convex on convex $U$, then $x _ {0}$ is a global constrained minimizer (Magnus and Neudecker (2019, Theorem 7.13)); (4) *Saddlepoint solver warning*: jointly in $(x, \lambda)$, $ℒ(x, \lambda)$ is unbounded below in $\lambda$ whenever $h(x) \ne 0$ (and need not be convex in $x$ off $\ker 𝑱 _ {h}(x _ {0})$, e.g., $-x _ {1}^{2} + x _ {2}^{2}$ subject to $x _ {1} = 0$), so direct minimization of $ℒ(x, \lambda)$ by BFGS or Nelder–Mead diverges; one instead applies Newton/SQP root-finding to the KKT system or minimizes an augmented Lagrangian $f(x) + \lambda^{\prime}h(x) + \frac{\rho}{2}\Vert h(x)\Vert _ {2}^{2}$.

**Note.** Section 12.7 Constrained Optimization. Source passage: Ch_12/Ch_12.md, lines 642-648; manuscript p. 266.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219) (3) Nocedal, Jorge and Stephen J. Wright (2006): *Numerical Optimization*, Second Edition, Springer. · [DOI 10.1007/978-0-387-40065-5](https://doi.org/10.1007/978-0-387-40065-5)

---

### Definition (12.7 inequality-constrained minimum)

**Depends on:** Definition (12.4 minimizer)

**Statement.**
**Inequality Constraints**. The general problem is

$$
    x _ {0}=\underset{x}{\mathop{\mathrm{argmin}}\nolimits} f(x) .
$$

subject to

$$
    g(x) \geq 0 .
$$

It will be useful to write the inequalities separately as $g _ {j}(x) \geq 0$ for $j=1, \ldots, J$. The general formulation includes boundary constraints such as $a \leq x \leq b$ by setting $g _ {1}(x)=x-a$ and $g _ {2}(x)=b-x$. It does not include open constraints such as $\sigma^{2}\gt0$. When the latter is desired the constraint $\sigma^{2} \geq 0$ can be tried (but may deliver an error message if the boundary value is attempted) or the constraint $\sigma^{2} \geq \epsilon$ can be used for some small ${\epsilon\gt0}$.

**Note (addendum).** Mathematical completion: When $g _ {1}, \dots, g _ {J}$ are continuous on closed $U \subseteq ℝ^{m}$, the feasible set $ℱ = \lbrace x \in U : g _ {j}(x) \ge 0\nobreakspace\forall j\rbrace$ is closed (whereas open constraints like $\sigma^{2} \gt 0$ can lack an attained minimum, e.g., $\inf _ {\sigma^{2} \gt 0}\sigma^{2} = 0$), so a global minimizer exists by Weierstrass's theorem (Magnus and Neudecker (2019, Theorem 7.1)) whenever $ℱ \ne \emptyset$ and $f$ is continuous and coercive on $ℱ$ (tightening $\sigma^{2} \gt 0$ to $\sigma^{2} \ge \epsilon \gt 0$ leaves the global minimizer unchanged iff $\sigma _ {0}^{2} \ge \epsilon$). For $f, g _ {j} \in C^{1}(U)$ at a local minimizer $x _ {0} \in ℱ \cap \mathop{\mathrm{int}}\nolimits(U)$, under a constraint qualification — such as LICQ of active constraint gradients $\lbrace\nabla g _ {j}(x _ {0}) : g _ {j}(x _ {0}) = 0\rbrace$, or Slater's condition $\exists \bar{x}$ with $g(\bar{x}) \gt 0$ when $f$ is convex and $g _ {j}$ are concave (without a qualification multipliers can fail to exist, e.g., $f(x) = x$ subject to $x^{3} \ge 0$ at $x _ {0} = 0$) — the Karush–Kuhn–Tucker (KKT) necessary conditions (Nocedal and Wright (2006, Theorem 12.1); Boyd and Vandenberghe (2004, Section 5.5.3)) guarantee $\lambda _ {0} \in ℝ^{J}$ satisfying $\nabla f(x _ {0}) - \sum _ {j=1}^{J}\lambda _ {0,j}\nabla g _ {j}(x _ {0}) = 0$, $g(x _ {0}) \ge 0$, $\lambda _ {0} \ge 0$, and complementary slackness $\lambda _ {0,j}g _ {j}(x _ {0}) = 0$ for $j = 1, \dots, J$ (which are also globally sufficient when $f$ is convex and $g _ {1}, \dots, g _ {J}$ are concave on convex $U$). In econometrics (`hansen_2022_econometrics :: Definition (8.15 inequality-constrained estimators)` and `hansen_2022_econometrics :: Procedure (8.15 CLS with one non-negativity constraint)`), if the true parameter lies on an active boundary $g _ {j}(\theta _ {0}) = 0$, the estimator has a non-normal truncated/projected asymptotic distribution (`hansen_2022_econometrics :: Result (8.15 inequality constraint at the boundary)`).

**Note.** Section 12.7 Constrained Optimization. Source passage: Ch_12/Ch_12.md, lines 650-662; manuscript p. 266-267.

**Note (references).** (1) Boyd, Stephen and Lieven Vandenberghe (2004): *Convex Optimization*, Cambridge University Press. · [DOI 10.1017/cbo9780511804441](https://doi.org/10.1017/cbo9780511804441) · [ISBN 0-521-83378-7](https://openlibrary.org/books/OL7765726M) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219) (4) Nocedal, Jorge and Stephen J. Wright (2006): *Numerical Optimization*, Second Edition, Springer. · [DOI 10.1007/978-0-387-40065-5](https://doi.org/10.1007/978-0-387-40065-5)

---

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

---

### Result (12.8 principle of nested minimization)

**Depends on:** Definition (12.8 concentrated criterion)

**Regime.** Deterministic minimization of a criterion in two possibly vector-valued inputs, for any partition of the variables.

**Delivers.** The joint minimizer from minimization of the concentrated criterion and recovery of the inner minimizer.

**Statement.**
Write the criterion $f(x, y)$ as a function of two possibly vector-valued inputs. The **principle of nested minimization** states that the joint solution

$$
    \left(x _ {0}, y _ {0}\right)=\underset{x, y}{\mathop{\mathrm{argmin}}\nolimits} f(x, y)
$$

is identical to the nested solution

$$
    x _ {0}=\underset{x}{\mathop{\mathrm{argmin}}\nolimits} \min _ {y} f(x, y)  \qquad (12.6)
$$

$$
    y _ {0}=\underset{y}{\mathop{\mathrm{argmin}}\nolimits} f\left(x _ {0}, y\right) .
$$

It is important to recognize that (12.6) is nested minimization, not sequential minimization. Thus the inner minimization in (12.6) over $y$ is for any given $x$.

This result is valid for any partition of the variables. However, it is most useful when the partition is made so that the inner minimization has an algebraic solution. If the inner minimization is algebraic (or more generally is computationally quick to compute) then the potentially difficult multivariate minimization over the pair $(x, y)$ is reduced to minimization over the lower-dimensional $x$.

**Proof.**
To see how this works, take the criterion $f(x, y)$ and imagine holding $x$ fixed and minimizing over $y$. The solution is

$$
    y _ {0}(x)=\underset{y}{\mathop{\mathrm{argmin}}\nolimits} f(x, y) .
$$

Define the concentrated criterion

$$
    f^{\ast}(x)=\min _ {y} f(x, y)=f\left(x, y _ {0}(x)\right) .
$$

It has minimizer

$$
    x _ {0}=\underset{x}{\mathop{\mathrm{argmin}}\nolimits} f^{\ast}(x) . \qquad (12.7)
$$

We can use numerical methods to solve (12.7). Given the solution $x _ {0}$ the solution for $y$ is

$$
    y _ {0}=y _ {0}\left(x _ {0}\right) .
$$

**Note (addendum).** Mathematical completion (complete hypotheses and proof): Let $f : \Omega \to ℝ$ on a nonempty set $\Omega \subseteq 𝒳 \times 𝒴$, with projection $𝒳 _ {\Omega} := \lbrace x \in 𝒳 : 𝒴(x) \ne \emptyset\rbrace$ and sections $𝒴(x) := \lbrace y \in 𝒴 : (x, y) \in \Omega\rbrace$ (reducing to $𝒴(x) = 𝒴$ when $\Omega = 𝒳 \times 𝒴$). While $\inf _ {(x,y) \in \Omega}f(x, y) = \inf _ {x \in 𝒳 _ {\Omega}}\inf _ {y \in 𝒴(x)}f(x, y)$ always holds in $[-\infty, +\infty]$, writing $f^{\ast}(x) = \min _ {y \in 𝒴(x)}f(x, y) = f(x, y _ {0}(x))$ requires the inner minimum to be attained on $𝒴(x)$ (without attainment, $f(x, y) = x^{2}(1 + e^{-y})$ on $ℝ^{2}$ has joint global minimizers $\lbrace0\rbrace \times ℝ$, yet $\mathop{\mathrm{argmin}}\nolimits _ {y \in ℝ}f(x, y) = \emptyset$ for every $x \ne 0$). Defining $f^{\ast}(x) := \inf _ {y \in 𝒴(x)}f(x, y)$ in general, we have the exact set equivalence $(x _ {0}, y _ {0}) \in \mathop{\mathrm{argmin}}\nolimits _ {(x,y) \in \Omega}f(x, y) \iff [x _ {0} \in \mathop{\mathrm{argmin}}\nolimits _ {x \in 𝒳 _ {\Omega}}f^{\ast}(x) \text{ and } y _ {0} \in \mathop{\mathrm{argmin}}\nolimits _ {y \in 𝒴(x _ {0})}f(x _ {0}, y)]$: ($\Rightarrow$) for all $y \in 𝒴(x _ {0})$, $f(x _ {0}, y _ {0}) \le f(x _ {0}, y)$ gives $y _ {0} \in \mathop{\mathrm{argmin}}\nolimits _ {y \in 𝒴(x _ {0})}f(x _ {0}, y)$ and $f^{\ast}(x _ {0}) = f(x _ {0}, y _ {0})$, and for any $x \in 𝒳 _ {\Omega}$ taking $\inf _ {y \in 𝒴(x)}$ over $f(x _ {0}, y _ {0}) \le f(x, y)$ gives $f^{\ast}(x _ {0}) \le f^{\ast}(x)$; ($\Leftarrow$) for every $(x, y) \in \Omega$, $f(x _ {0}, y _ {0}) = f^{\ast}(x _ {0}) \le f^{\ast}(x) \le f(x, y)$. Equivalently, for maximization of $Q = -f$ (as in profile likelihood, `Procedure (10.6 maximum likelihood estimation)`), $\max _ {(\theta _ {1}, \theta _ {2}) \in \Omega}Q(\theta _ {1}, \theta _ {2}) = \max _ {\theta _ {1} \in 𝒳 _ {\Omega}}Q(\theta _ {1}, \widehat{\theta} _ {2}(\theta _ {1}))$ whenever $\widehat{\theta} _ {2}(\theta _ {1}) \in \mathop{\mathrm{argmax}}\nolimits _ {\theta _ {2} \in 𝒴(\theta _ {1})}Q(\theta _ {1}, \theta _ {2})$ (note $\widehat{\theta} _ {2}(\theta _ {1})$ must be a *global* optimizer on $𝒴(\theta _ {1})$, not merely a local stationary point; for separable nonlinear least squares concentrating out linear parameters via OLS, see Golub and Pereyra (1973) and `hansen_2022_econometrics :: Definition (23.3 nested minimization and concentrated criterion)`).

**Note.** The argument begins with “To see how this works,” defines the concentrated criterion, and ends with recovery of the second minimizer. The definition is also indexed separately. Section 12.8 Nested Minimization. Source passage: Ch_12/Ch_12.md, lines 690-708; proof lines 710-732; manuscript p. 267.

**Note (references).** (1) Golub, Gene H. and Victor Pereyra (1973): “The differentiation of pseudo-inverses and nonlinear least squares problems whose variables separate,” *SIAM Journal on Numerical Analysis*, 10, 413-432. · [DOI 10.1137/0710036](https://doi.org/10.1137/0710036) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch12.lean#L216-L248)

---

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

---

[Previous part](part_02.md) · End of [`ch12`](../ch12.md)
