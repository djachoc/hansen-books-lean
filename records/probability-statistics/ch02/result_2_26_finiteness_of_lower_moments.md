[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Result (2.26 finiteness of lower moments)

**Depends on:** Definition (2.26 finite absolute moment), Theorem 2.11

**Regime.** Finite absolute moment of order r and 0 ≤ s ≤ r.

**Delivers.** Finite absolute moments of all lower nonnegative orders.

**Statement.**
(2.10) implies $𝔼\vert X\vert^{s}\lt\infty$ for all $0 \leq s \leq r$. Thus, for example, if the fourth moment is finite then the first, second and third moments are also finite, and so is the $3.9^{t h}$ absolute moment.

**Referenced equations:**

$$
    𝔼\vert X\vert^{r}\lt\infty . \qquad (2.10)
$$

**Proof.**
By Lyapunov's Inequality (Theorem 2.11),

**Note (addendum).** Mathematical completion: Assume $r \gt 0$ in (2.10). Note that Theorem 2.11 requires strictly positive exponents ($0 \lt s \le r$), so the boundary case $s = 0$ included in $\text{'}0 \le s \le r$' must be checked separately: with the convention $\vert x\vert^{0} = 1$ for all $x \in ℝ$ (including $0^{0} = 1$), $𝔼\vert X\vert^{0} = 𝔼[1] = 1 \lt \infty$ holds directly by Axiom 2 of Definition 1.2; for $0 \lt s \le r$, Theorem 2.11 (Davidson (1994, Theorem 9.23) and `hansen_2022_econometrics :: Result (Lyapunov's Inequality B.35)`) gives $𝔼\vert X\vert^{s} \le (𝔼\vert X\vert^{r})^{s/r} \lt \infty$ (`MeasureTheory.MemLp.mono_exponent` in Mathlib, or directly $\vert X\vert^{s} \le 1 + \vert X\vert^{r} \implies 𝔼\vert X\vert^{s} \le 1 + 𝔼\vert X\vert^{r} \lt \infty$). For integer orders $1 \le m \le r$, $𝔼\vert X\vert^{m} \lt \infty$ in turn guarantees that the raw moment $𝔼[X^{m}]$ (Definition 2.18) and central moment $\mu _ {m}$ (for $m \ge 2$, Definition 2.19) are finite.

**Note.** The opening clause invokes Theorem 2.11. The remainder of the sentence states the implication and the next sentence illustrates it with a fourth moment. Section 2.26 Expectation: Mathematical Details. Source passage: Ch_02/Ch_02.md, lines 1405-1405; proof lines 1404-1404; manuscript p. 52.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/MGFAndCumulants.lean#L167-L173)
