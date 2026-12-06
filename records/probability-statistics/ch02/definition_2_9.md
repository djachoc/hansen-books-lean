[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Definition 2.9

**Depends on:** Definition 2.7

**Statement.**
**Definition 2.9** When $F(x)$ is differentiable, its **density** is $f(x)=\frac{d}{d x} F(x)$.

**Note (addendum).** Mathematical completion: Piecewise distributions such as $U[0, 1]$ (`Example (2.10 uniform density)`) and $\mathrm{Exponential}(1)$ (`Example (2.10 exponential density)`) fail two-sided differentiability at boundary corners, and—more fundamentally—pointwise or almost-everywhere differentiability of a continuous CDF does *not* suffice to define a probability density: for the Cantor singular CDF $F$ in Definition 2.8 (Bass (2024, Example 4.11) and Bass (2024, Proposition 14.7)), $F'(x) = 0$ Lebesgue-a.e., yet $\int _ {-\infty}^{\infty}F'(u)\thinspace du = 0 \ne 1$. In measure theory (`MeasureTheory.Measure.rnDeriv` and `MeasureTheory.Measure.withDensity` in Mathlib; see Bass (2024, Definition 13.1), Bass (2024, Proposition 13.2), Bass (2024, Theorem 13.4), and companion `hansen_2022_econometrics :: Definition (2.2 probability density function)`), $X \sim F$ admits a probability density function (is *absolutely continuous* with respect to Lebesgue measure $\lambda$, $ℙ _ {X} \ll \lambda$) if and only if there exists a Borel-measurable function $f : ℝ \to [0, \infty)$ such that $F(x) = \int _ {-\infty}^{x}f(u)\thinspace du$ for all $x \in ℝ$ (equivalently, $F$ is locally absolutely continuous on $ℝ$ by Bass (2024, Theorem 14.16) and Theorem A.20). Under this integral definition, $f$ is unique up to Lebesgue-null sets ($\int _ {-\infty}^{x}(f _ {1} - f _ {2})\thinspace du = 0$ for all $x \implies f _ {1} = f _ {2}$ $\lambda$-a.e. by Bass (2024, Corollary 8.3)), and by Lebesgue's differentiation theorem (Bass (2024, Theorem 14.5) and Theorem A.19) $F$ is differentiable with $F'(x) = f(x)$ at Lebesgue-almost every $x \in ℝ$ and at every continuity point $x$ of $f$.

**Note.** The next paragraph names this derivative the probability density function (PDF) and introduces the notation for the density of X. Section 2.10 Density Functions. Source passage: Ch_02/Ch_02.md, lines 325-325; manuscript p. 31.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
