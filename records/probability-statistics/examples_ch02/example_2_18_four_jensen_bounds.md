[Probability and Statistics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.18 four Jensen bounds)

**Depends on:** Theorem 2.9

**Statement.**
Examples of Jensen's inequality are:

1. $\exp (𝔼[X]) \leq 𝔼[\exp (X)]$
2. $(𝔼[X])^{2} \leq 𝔼\left[X^{2}\right]$
3. $𝔼[\log (X)] \leq \log (𝔼[X])$
4. $𝔼\left[X^{1 / 2}\right] \leq(𝔼[X])^{1 / 2}$.

**Note (addendum).** Mathematical completion: All four inequalities require $𝔼\vert X\vert \lt \infty$ so $𝔼[X] \in ℝ$ is finite (for finite real-valued expectations in Mathlib, assume $𝔼[\exp(X)] \lt \infty$ in 1, $𝔼[X^{2}] \lt \infty$ in 2, and $𝔼\vert\log(X)\vert \lt \infty$ in 3, though under Definition 2.23 bounds 1–2 hold in $(-\infty, \infty]$ and bound 3 holds in $[-\infty, \infty)$ without extra upper/lower integrability since $\log x \le x - 1$). In addition, bound 3 requires $ℙ[X \gt 0] = 1$ (giving $𝔼[X] \gt 0$, equivalent upon exponentiating to the geometric-arithmetic mean bound $\exp(𝔼[\log X]) \le 𝔼[X]$ in `hansen_2022_econometrics :: Result (2.4 geometric mean comparison)`) and bound 4 requires $ℙ[X \ge 0] = 1$ (under which $𝔼[X] \lt \infty$ automatically implies $𝔼[X^{1/2}] \le 1 + 𝔼[X] \lt \infty$). Because all four functions are strictly convex or strictly concave on their domains, equality holds in each (when finite) iff $X$ is degenerate (Theorem 2.9).

**Note.** Section 2.18 Jensen's Inequality. Source passage: Ch_02/Ch_02.md, lines 874-874, 876-879; manuscript p. 42-43.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
