[Econometrics: records](../README.md) / [`appendix_b`](README.md)

### Result (Cauchy-Schwarz Inequality B.32)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 4.11

**Regime.** random m x n matrices X and Y; no moment condition stated explicitly

**Delivers.** matrix moment Cauchy-Schwarz bound E&#124;&#124;X'Y&#124;&#124; <= (E&#124;&#124;X&#124;&#124;^2)^{1/2} (E&#124;&#124;Y&#124;&#124;^2)^{1/2}

**Statement.**
**Cauchy-Schwarz Inequality**. For any random $m \times n$ matrices $X$ and $Y$,

$$
    𝔼\left\Vert X^{\prime} Y\right\Vert \leq\left(𝔼\Vert X\Vert^{2}\right)^{1 / 2}\left(𝔼\Vert Y\Vert^{2}\right)^{1 / 2} . \qquad (\text{B.32})
$$

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 4.11."

**Note (addendum).** Mathematical completion (omitted proof of matrix $L^{2}$ Cauchy–Schwarz inequality): Let $m, n \ge 1$ and let $X, Y : (\Omega, ℱ, ℙ) \to ℝ^{m \times n}$ be Borel-measurable random matrices with $𝔼\Vert X\Vert^{2} \lt \infty$ and $𝔼\Vert Y\Vert^{2} \lt \infty$, under either the spectral norm $\Vert\cdot\Vert$ or the Frobenius norm $\Vert\cdot\Vert _ {F}$ (cf. `hansen_2022_probabilitystatistics :: Theorem 4.11`). *Proof*: Specialize `Result (Hölder's Inequality B.31)` to $p = q = 2$ ($\frac{1}{2} + \frac{1}{2} = 1$) to obtain $\Vert 𝔼[X^{\prime}Y]\Vert \le 𝔼\Vert X^{\prime}Y\Vert \le 𝔼[\Vert X\Vert\thinspace\Vert Y\Vert] \le (𝔼\Vert X\Vert^{2})^{1/2}(𝔼\Vert Y\Vert^{2})^{1/2}$ (equivalently, $𝔼[(\Vert X\Vert - t\Vert Y\Vert)^{2}] \ge 0$ for all $t \in ℝ$ has nonpositive discriminant $(𝔼[\Vert X\Vert\thinspace\Vert Y\Vert])^{2} - (𝔼\Vert X\Vert^{2})(𝔼\Vert Y\Vert^{2}) \le 0$). For scalar random variables ($m = n = 1$), equality $\vert 𝔼[XY]\vert = (𝔼[X^{2}])^{1/2}(𝔼[Y^{2}])^{1/2}$ holds if and only if $X$ and $Y$ are $ℙ$-a.s. linearly dependent ($\alpha X + \beta Y = 0$ $ℙ$-a.s. for some $(\alpha, \beta) \ne (0, 0){}$).

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 211-215; manuscript p. 982.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1706-L1725)
