[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Definition 4.3

**Depends on:** Definition 4.2, Definition (4.5 continuous bivariate distribution)

**Statement.**
**Definition 4.3** When $F(x, y)$ is continuous and differentiable its **joint density** $f(x, y)$ equals

$$
    f(x, y)=\frac{\partial^{2}}{\partial x \partial y} F(x, y) .
$$

**Note (addendum).** Mathematical completion: Existence of a joint density requires absolute continuity $ℙ _ {X, Y} \ll \lambda _ {2}$ (`MeasureTheory.Measure.rnDeriv` in `Mathlib`; Bass (2024, Theorem 13.4)), meaning there exists a Borel-measurable function $f : ℝ^{2} \to [0, \infty)$ with $\iint _ {ℝ^{2}} f(u, v)\thinspace du\thinspace dv = 1$ such that $F(x, y) = \int _ {-\infty}^{x}\int _ {-\infty}^{y} f(u, v)\thinspace dv\thinspace du$ for all $(x, y) \in ℝ^{2}$ (cf. `Definition 2.9` and `hansen_2022_econometrics :: Definition (2.2 probability density function)`); $f$ is then unique $\lambda _ {2}$-almost everywhere as the Radon–Nikodym derivative $dℙ _ {X, Y}/d\lambda _ {2}$. Pointwise recovery via $f(x, y) = \frac{\partial^{2}}{\partial x \partial y}F(x, y)$ holds wherever $F \in C^{2}$ near $(x, y)$ (where $\frac{\partial^{2} F}{\partial x \partial y} = \frac{\partial^{2} F}{\partial y \partial x}$ by Clairaut's theorem; Rudin (1976, Theorem 9.41)) and $\lambda _ {2}$-almost everywhere for any $f \in L^{1}(ℝ^{2})$, whereas piecewise-smooth CDFs such as $F$ for $U([0, 1]^{2})$ fail to be differentiable along support boundaries.

**Note.** Section 4.5 Probability Density Function. Source passage: Ch_04/Ch_04.md, lines 99-103; manuscript p. 79.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)
