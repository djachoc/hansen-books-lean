[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Definition (4.5 continuous bivariate distribution)

**Depends on:** Definition 4.2

**Statement.**
The pair $(X, Y)$ has a **continuous** distribution if the joint distribution function $F(x, y)$ is continuous in $(x, y)$.

**Note (addendum).** Mathematical completion: Joint continuity of $F(x, y)$ on $ℝ^{2}$ implies $ℙ[X = x, Y = y] = 0$ for all $(x, y) \in ℝ^{2}$, but is strictly weaker than absolute continuity of the law $ℙ _ {X, Y}$ with respect to two-dimensional Lebesgue measure $\lambda _ {2}$ (`MeasureTheory.Measure.AbsolutelyContinuous` in `Mathlib`; Bass (2024, Definition 13.1), `hansen_2022_econometrics :: Definition (2.2 probability density function)`). For example, if $X \sim U[0, 1]$ and $Y = X$, then $F(x, y) = \min(1, \max(0, \min(x, y)))$ is jointly continuous (even globally Lipschitz) on $ℝ^{2}$, yet $(X, Y)$ is supported on the diagonal segment $\lbrace(u, u) : u \in [0, 1]\rbrace$ of $\lambda _ {2}$-measure zero ($ℙ _ {X, Y} \perp \lambda _ {2}$; Bass (2024, Theorem 13.5)), so $\frac{\partial^{2} F}{\partial x \partial y}(x, y) = 0$ for all $x \ne y$ and $(X, Y)$ admits no joint density on $ℝ^{2}$.

**Note.** Section 4.5 Probability Density Function. Source passage: Ch_04/Ch_04.md, lines 95-95; manuscript p. 79.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
