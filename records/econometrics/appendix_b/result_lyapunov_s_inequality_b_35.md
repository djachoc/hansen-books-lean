[Econometrics: records](../README.md) / [`appendix_b`](README.md)

### Result (Lyapunov's Inequality B.35)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 2.11

**Regime.** random m x n matrix X; exponents 0 < r <= p; no moment condition stated explicitly

**Delivers.** monotonicity of L^r matrix norms (E&#124;&#124;X&#124;&#124;^r)^{1/r} <= (E&#124;&#124;X&#124;&#124;^p)^{1/p}

**Statement.**
**Lyapunov's Inequality**. For any random $m \times n$ matrix $X$ and any $0\lt r \leq p$,

$$
    \left(𝔼\Vert X\Vert^{r}\right)^{1 / r} \leq\left(𝔼\Vert X\Vert^{p}\right)^{1 / p} . \qquad (\text{B.35})
$$

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 2.11."

**Note (addendum).** Mathematical completion (omitted proof of $L^{r}\text{–}L^{p}$ Lyapunov monotonicity): Assume $m, n \ge 1$, $0 \lt r \le p \lt \infty$, and $X : (\Omega, ℱ, ℙ) \to ℝ^{m \times n}$ is a Borel-measurable random matrix under any matrix norm $\Vert\cdot\Vert$ (`MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le` in `Mathlib`; cf. `hansen_2022_probabilitystatistics :: Theorem 2.11` and Davidson (1994, Theorem 9.23)). *Proof*: In $[0, \infty]$, if $𝔼\Vert X\Vert^{p} = \infty$ then $(𝔼\Vert X\Vert^{r})^{1/r} \le \infty = (𝔼\Vert X\Vert^{p})^{1/p}$ holds trivially. Assume $𝔼\Vert X\Vert^{p} \lt \infty$; since $u^{r} \le 1 + u^{p}$ for all $u \ge 0$ when $0 \lt r \le p$ ($u^{r} \le 1$ on $[0, 1]$ and $u^{r} \le u^{p}$ on $(1, \infty){}$), $Z := \Vert X\Vert^{r} \ge 0$ satisfies $𝔼[Z] \le 1 + 𝔼\Vert X\Vert^{p} \lt \infty$. Because $s := p/r \ge 1$, the function $g : ℝ \to ℝ$ defined by $g(z) := \vert z\vert^{s}$ is convex on $ℝ$ and satisfies $g(Z) = Z^{p/r} = \Vert X\Vert^{p} \in L^{1}(ℙ)$; applying `Result (Jensen's Inequality B.27)` gives $(𝔼\Vert X\Vert^{r})^{p/r} = g(𝔼[Z]) \le 𝔼[g(Z)] = 𝔼\Vert X\Vert^{p}$, and raising both nonnegative sides to $1/p \gt 0$ yields $(𝔼\Vert X\Vert^{r})^{1/r} \le (𝔼\Vert X\Vert^{p})^{1/p}$. A finite total measure ($ℙ[\Omega] = 1$) is indispensable: on $((0, \infty), ℬ, \lambda)$ under Lebesgue measure, $f(u) = (1 + u)^{-1}$ has $\Vert f\Vert _ {L^{2}(\lambda)} = 1 \lt \infty = \Vert f\Vert _ {L^{1}(\lambda)}$.

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 229-233; manuscript p. 983.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L2002-L2020)
