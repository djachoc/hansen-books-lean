[Econometrics: records](../README.md) / [`appendix_b`](README.md)

### Result (Minkowski's Inequality B.34)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 4.16

**Regime.** random m x n matrices X and Y; exponent p left unstated in the printed statement (requires p >= 1)

**Delivers.** L^p triangle inequality (E&#124;&#124;X + Y&#124;&#124;^p)^{1/p} <= (E&#124;&#124;X&#124;&#124;^p)^{1/p} + (E&#124;&#124;Y&#124;&#124;^p)^{1/p}

**Statement.**
**Minkowski's Inequality**. For any random $m \times n$ matrices $X$ and $Y$,

$$
    \left(𝔼\Vert X+Y\Vert^{p}\right)^{1 / p} \leq\left(𝔼\Vert X\Vert^{p}\right)^{1 / p}+\left(𝔼\Vert Y\Vert^{p}\right)^{1 / p} . \qquad (\text{B.34})
$$

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 4.16."

**Note (addendum).** The statement leaves $p$ unquantified; Minkowski's inequality requires $p \geq 1$ (as in (B.13) and Theorem 4.16 of Probability and Statistics for Economists). For $0 \lt p \lt 1$ the inequality fails (for example, with $p = 1/2$ and $X = \mathbb{1}(A)$, $Y = \mathbb{1}(A^c)$ where $ℙ[A] = 1/2$, the left-hand side is ${1}$ while the right-hand side is $(1/2)^2 + (1/2)^2 = 1/2$).

**Note (addendum).** Mathematical completion (omitted proof of matrix $L^{p}$ Minkowski inequality): Complementing the addendum that $p \ge 1$ is required, assume $m, n \ge 1$, $1 \le p \lt \infty$, and $X, Y : (\Omega, ℱ, ℙ) \to ℝ^{m \times n}$ are Borel-measurable random matrices with $𝔼\Vert X\Vert^{p} \lt \infty$ and $𝔼\Vert Y\Vert^{p} \lt \infty$, under either the spectral norm $\Vert\cdot\Vert$ or the Frobenius norm $\Vert\cdot\Vert _ {F}$ (`MeasureTheory.eLpNorm_add_le` in `Mathlib`; cf. `hansen_2022_probabilitystatistics :: Theorem 4.16` and Davidson (1994, Theorem 9.27)). *Proof*: Set $U := \Vert X\Vert \ge 0$ and $V := \Vert Y\Vert \ge 0$; by `Result (Triangle Inequality B.16)`, $\Vert X + Y\Vert \le U + V$ pointwise, so $(𝔼\Vert X + Y\Vert^{p})^{1/p} \le (𝔼[(U + V)^{p}])^{1/p}$. If $p = 1$, linearity of expectation gives $𝔼[U + V] = 𝔼[U] + 𝔼[V]$, proving (B.34). Suppose $1 \lt p \lt \infty$ and set $q := p/(p - 1) \in (1, \infty)$ ($\frac{1}{p} + \frac{1}{q} = 1$). First, `Result (Loève's cr Inequality B.5)` (display (B.7)) gives $(U + V)^{p} \le 2^{p-1}(U^{p} + V^{p})$, so $s := 𝔼[(U + V)^{p}] \le 2^{p-1}(𝔼[U^{p}] + 𝔼[V^{p}]) \lt \infty$. If $s = 0$, then $s^{1/p} = 0 \le (𝔼[U^{p}])^{1/p} + (𝔼[V^{p}])^{1/p}$ trivially. If $s \in (0, \infty)$, note $(p - 1)q = p$ so $W := (U + V)^{p-1}$ satisfies $𝔼[W^{q}] = s \lt \infty$; applying scalar `Result (Hölder's Inequality B.31)` to $U W$ and $V W$ gives $s = 𝔼[UW] + 𝔼[VW] \le ((𝔼[U^{p}])^{1/p} + (𝔼[V^{p}])^{1/p})s^{1/q}$, and dividing by $s^{1/q} = s^{1 - 1/p} \in (0, \infty)$ yields $s^{1/p} \le (𝔼\Vert X\Vert^{p})^{1/p} + (𝔼\Vert Y\Vert^{p})^{1/p}$, proving (B.34).

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 223-227; manuscript p. 982.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1967-L1991)
