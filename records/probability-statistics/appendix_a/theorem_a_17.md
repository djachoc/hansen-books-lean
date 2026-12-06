[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Theorem A.17

**Depends on:** Definition A.17

**Regime.** deterministic; integrable functions g(x) and f(x) on [a, b] and constants c, d

**Delivers.** linearity identity for definite integrals

**Statement.**
**Theorem A.17** **Linearity of Integration**

$$
    \int _ {a}^{b}(c g(x)+d f(x)) d x=c \int _ {a}^{b} g(x) d x+d \int _ {a}^{b} f(x) d x .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.17): Assume $f, g$ are Riemann integrable on $[a, b]$ ($-\infty \lt a \le b \lt \infty$; Rudin (1976, Theorem 6.12)) or Lebesgue integrable ($f, g \in ℒ^{1}(\mu)$ per `Definition A.19`, avoiding $\infty - \infty$; `MeasureTheory.integral_add` and `MeasureTheory.integral_smul` in `Mathlib`, Bass (2024, Theorem 7.4), Bass (2024, Proposition 7.5), and Davidson (1994, Theorem 4.7)), and $c, d \in ℝ$. *Proof*: (1) *Riemann setting*: For every tagged partition $\lbrace(x _ {i-1}, x _ {i}, t _ {i})\rbrace _ {i=1}^{m}$ of $[a, b]$, finite-sum distributivity gives $\sum _ {i=1}^{m}(cg(t _ {i}) + df(t _ {i}))(x _ {i} - x _ {i-1}) = c\sum _ {i=1}^{m} g(t _ {i})(x _ {i} - x _ {i-1}) + d\sum _ {i=1}^{m} f(t _ {i})(x _ {i} - x _ {i-1})$, and letting $\max _ {i}(x _ {i} - x _ {i-1}) \to 0$ yields linearity. (2) *Lebesgue setting*: For nonnegative simple functions $s = \sum _ {i=1}^{m} \alpha _ {i}\mathbb{1} _ {A _ {i}}$ and $t = \sum _ {j=1}^{r} \beta _ {j}\mathbb{1} _ {B _ {j}}$ (with disjoint partitions $\lbrace A _ {i}\rbrace, \lbrace B _ {j}\rbrace$ of $𝒳$), writing $s + t = \sum _ {i,j}(\alpha _ {i} + \beta _ {j})\mathbb{1} _ {A _ {i} \cap B _ {j}}$ and using finite additivity of $\mu$ gives $\int (s + t)\thinspace d\mu = \int s\thinspace d\mu + \int t\thinspace d\mu$, and $\int \gamma s\thinspace d\mu = \gamma \int s\thinspace d\mu$ for ${\gamma \ge 0}$. Approximating nonnegative measurable $u, v \ge 0$ by non-decreasing simple sequences $0 \le s _ {n} \uparrow u$, $0 \le t _ {n} \uparrow v$ and applying `Theorem A.25` gives $\int (u + v)\thinspace d\mu = \int u\thinspace d\mu + \int v\thinspace d\mu$. Finally, for $f, g \in ℒ^{1}(\mu)$, setting $h := f + g \in ℒ^{1}(\mu)$ ($\vert h\vert \le \vert f\vert + \vert g\vert$) gives $h^{+} - h^{-} = f^{+} - f^{-} + g^{+} - g^{-}$, i.e., $h^{+} + f^{-} + g^{-} = h^{-} + f^{+} + g^{+}$; integrating both nonnegative sides and subtracting finite integrals gives $\int (f + g)\thinspace d\mu = \int f\thinspace d\mu + \int g\thinspace d\mu$, while checking $c \ge 0$ and $c \lt 0$ ($(c f)^{+} = (-c)f^{-}, (c f)^{-} = (-c)f^{+}$) gives $\int cf\thinspace d\mu = c\int f\thinspace d\mu$ (underpinning linearity of expectation in `Theorem 2.1` and `Theorem 2.5`).

**Note.** Section A.8 Integration. Source passage: Appendix_A/Appendix_A.md, lines 243-247; manuscript p. 377.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L31-L38). Also: [`theorem_A_17_measure`](../../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L40-L45)
