[Probability and Statistics: records](../README.md) / [`ch12`](README.md)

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
