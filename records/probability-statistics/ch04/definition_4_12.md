[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Definition 4.12

**Depends on:** Definition 4.6

**Statement.**
**Definition 4.12** If $X$ and $Y$ have finite variances, the **covariance** between $X$ and $Y$ is

$$
    \begin{aligned}
    \mathop{\mathrm{cov}}\nolimits(X, Y) & =𝔼[(X-𝔼[X])(Y-𝔼[Y])] \cr
    & =𝔼[X Y]-𝔼[X] 𝔼[Y] .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Finite variances mean $𝔼[X^{2}] \lt \infty$ and $𝔼[Y^{2}] \lt \infty$ (`ProbabilityTheory.covariance` in `Mathlib`; Bass (2024, Definition (covariance)), `hansen_2022_econometrics :: Definition (2.21 covariance matrix)`); since $\vert x\vert \le \frac{1}{2}(1 + x^{2})$ and $\vert xy\vert \le \frac{1}{2}(x^{2} + y^{2})$ for all $x, y \in ℝ$, we have $𝔼\vert X\vert \lt \infty$, $𝔼\vert Y\vert \lt \infty$, $𝔼\vert XY\vert \le \frac{1}{2}(𝔼[X^{2}] + 𝔼[Y^{2}]) \lt \infty$, and likewise $𝔼\vert(X - 𝔼[X])(Y - 𝔼[Y])\vert \lt \infty$, so both expectations exist and are finite. Setting $\mu _ {X} = 𝔼[X]$ and $\mu _ {Y} = 𝔼[Y]$, linearity (`Theorem 2.5`) gives $𝔼[(X - \mu _ {X})(Y - \mu _ {Y})] = 𝔼[XY - \mu _ {X}Y - \mu _ {Y}X + \mu _ {X}\mu _ {Y}] = 𝔼[XY] - \mu _ {X}\mu _ {Y}$, confirming equivalence of the two displayed expressions.

**Note.** Section 4.12 Covariance and Correlation. Source passage: Ch_04/Ch_04.md, lines 630-637; manuscript p. 91.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
