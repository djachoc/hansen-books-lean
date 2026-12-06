[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Definition 4.6

**Depends on:** Definition (4.4 joint probability mass function), Definition 4.3

**Statement.**
**Definition 4.6** The **expectation** of real-valued $g(X, Y)$ is

$$
    𝔼[g(X, Y)]=\sum _ {(x, y) \in ℝ^{2}: \pi(x, y)\gt0} g(x, y) \pi(x, y)
$$

for the discrete case, and

$$
    𝔼[g(X, Y)]=\int _ {-\infty}^{\infty} \int _ {-\infty}^{\infty} g(x, y) f(x, y) d x d y
$$

for the continuous case.

**Note (addendum).** Mathematical completion: Well-posedness as a finite real number (`MeasureTheory.integral` under `MeasureTheory.Integrable` in `Mathlib`; Bass (2024, Proposition 21.3), Davidson (1994, Theorem 9.6), `hansen_2022_econometrics :: Definition (2.2 expectation)`) requires $g : ℝ^{2} \to ℝ$ to be Borel-measurable and integrable in $L^{1}(ℙ _ {X, Y})$, namely $𝔼\vert g(X, Y)\vert \lt \infty$: in the discrete case, $\sum _ {(x, y) : \pi(x, y) \gt 0} \vert g(x, y)\vert\pi(x, y) \lt \infty$ ensures unconditional convergence independently of enumeration order; in the density case, $\iint _ {ℝ^{2}} \vert g(x, y)\vert f(x, y)\thinspace dx\thinspace dy \lt \infty$ ensures via Fubini's theorem (`Theorem A.23`; `MeasureTheory.integral_prod` in `Mathlib`, Bass (2024, Theorem 11.3)) that the iterated integrals exist and agree in both orders $dx\thinspace dy$ and $dy\thinspace dx$ (without $L^{1}$ integrability, iterated integrals in opposite orders can disagree; see Bass (2024, Example 11.4), whereas for $g \ge 0$ Tonelli's theorem defines $𝔼[g(X, Y)] \in [0, \infty]$ without finiteness assumptions). For general bivariate laws (including singular or discrete-continuous mixtures), $𝔼[g(X, Y)] = \int _ {\Omega} g(X(\omega), Y(\omega))\thinspace dℙ(\omega) = \int _ {ℝ^{2}} g\thinspace dℙ _ {X, Y}$.

**Note.** Section 4.7 Bivariate Expectation. Source passage: Ch_04/Ch_04.md, lines 246-258; manuscript p. 82.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
