[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Theorem 3.3

**Depends on:** Definition (3.16 chi-square distribution), Exercise 3.8

**Regime.** One $\chi^2 _ r$ variable with $r\ge 2$ as printed.

**Delivers.** First inverse moment of a chi-square variable.

**Statement.**
**Theorem 3.3** If $Q \sim \chi _ {r}^{2}$ with $r \geq 2$ then $𝔼\left[\frac{1}{Q}\right]=\frac{1}{r-2}$.

**Proof.** Not proved in source. The book says: "An interesting calculation (see Exercise 3.8) reveals the inverse moment."

**Note (printed slip).** The statement prints $r\ge 2$. The finite inverse moment requires $r\gt2$, since at $r=2$ the expectation diverges and the displayed denominator is zero.

**Note (addendum).** Mathematical completion (omitted proof of inverse chi-square moment): Assume strict inequality $r \gt 2$ (correcting the printed $r \ge 2$). Since $ℙ[Q \gt 0] = 1$, ${1}/Q$ is finite almost surely. Because $r/2 \gt 1$, part 2 of Theorem A.28 gives $\Gamma(r/2) = (\frac{r}{2} - 1)\Gamma(\frac{r-2}{2}) = \frac{r-2}{2}\Gamma(\frac{r-2}{2})$. Hence for every $x \gt 0$, $x^{-1}f(x \mid r) = \frac{x^{(r-2)/2 - 1}\exp(-x/2)}{2 \cdot 2^{(r-2)/2}\frac{r-2}{2}\Gamma((r-2)/2)} = \frac{1}{r-2}f(x \mid r-2)$. Integrating over $(0, \infty)$ yields $𝔼[1/Q] = \int _ {0}^{\infty} x^{-1}f(x \mid r)\thinspace dx = \frac{1}{r-2}\int _ {0}^{\infty} f(x \mid r-2)\thinspace dx = \frac{1}{r-2}$ because $f(\cdot \mid r-2)$ is a valid $\chi _ {r-2}^{2}$ density for $r - 2 \gt 0$ (iterating gives $𝔼[Q^{-k}] = \prod _ {j=1}^{k} \frac{1}{r - 2j}$ iff $r \gt 2k$). Conversely, when $0 \lt r \le 2$, $r/2 - 2 \le -1$ and $e^{-x/2} \ge e^{-1/2}$ on $(0, 1]$, so $𝔼[1/Q] \ge \frac{e^{-1/2}}{2^{r/2}\Gamma(r/2)}\int _ {0}^{1} x^{-1}\thinspace dx = +\infty$. This $r \gt 2$ threshold (corresponding to dimension $p \ge 3$ when $r = p$) drives James–Stein shrinkage dominance in `Result (15.9 inverse central chi-square moment)` and post-selection / Mallows risk bounds in companion `hansen_2022_econometrics :: Theorem 28.12`.

**Note.** The book defers the proof to Exercise 3.8, which is marked UNVERIFIED (an exercise posed without a solution). Section 3.16 Chi-Square Distribution. Source passage: Ch_03/Ch_03.md, lines 400-400; manuscript p. 63.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/StudentTLogisticChiSq.lean#L133-L226). Also: [`theorem_3_3_not_integrable`](../../../lean/Hansen_PSE/Ch03/StudentTLogisticChiSq.lean#L228-L275)
