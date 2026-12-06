[Econometrics: records](../README.md) / [`appendix_b`](README.md)

### Result (Hölder's Inequality B.31)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 4.15

**Regime.** random m x n matrices X and Y; conjugate exponents p > 1 and q > 1 with 1/p + 1/q = 1; no moment condition stated explicitly

**Delivers.** matrix moment Hölder bound E&#124;&#124;X'Y&#124;&#124; <= (E&#124;&#124;X&#124;&#124;^p)^{1/p} (E&#124;&#124;Y&#124;&#124;^q)^{1/q}

**Statement.**
**Hölder's Inequality**. For any $p\gt1$ and $q\gt1$ such that $\frac{1}{p}+\frac{1}{q}=1$, and any random $m \times n$ matrices $X$ and $Y$,

$$
    𝔼\left\Vert X^{\prime} Y\right\Vert \leq\left(𝔼\Vert X\Vert^{p}\right)^{1 / p}\left(𝔼\Vert Y\Vert^{q}\right)^{1 / q} . \qquad (\text{B.31})
$$

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 4.15."

**Note (addendum).** Mathematical completion (omitted proof of matrix $L^{p}\text{–}L^{q}$ Hölder inequality): Let $m, n \ge 1$, let $X, Y : (\Omega, ℱ, ℙ) \to ℝ^{m \times n}$ be Borel-measurable random matrices equipped with either the spectral norm $\Vert\cdot\Vert$ or the Frobenius norm $\Vert\cdot\Vert _ {F}$, and let $p, q \in (1, \infty)$ satisfy $\frac{1}{p} + \frac{1}{q} = 1$ with $𝔼\Vert X\Vert^{p} \lt \infty$ and $𝔼\Vert Y\Vert^{q} \lt \infty$ (valid also in $[0, \infty]$ under $0 \cdot \infty = 0$, and at $p = 1, q = \infty$ with essential supremum $\Vert Y\Vert _ {L^{\infty}}$; `ENNReal.lintegral_mul_le_Lp_mul_Lq` in `Mathlib`, cf. `hansen_2022_probabilitystatistics :: Theorem 4.15` and Davidson (1994, Theorem 9.21)). *Proof*: Because $\Vert X^{\prime}\Vert = \Vert X\Vert$ (`Theorem A.2` part 4 on $XX^{\prime}$ vs $X^{\prime}X$) and $\Vert X^{\prime}\Vert _ {F} = \Vert X\Vert _ {F}$, `Result (Schwarz Matrix Inequality B.15)` applied to the conformable $n \times m$ and $m \times n$ matrices $X^{\prime}$ and $Y$ gives $\Vert X^{\prime}Y\Vert \le \Vert X^{\prime}\Vert\thinspace\Vert Y\Vert = \Vert X\Vert\thinspace\Vert Y\Vert$ pointwise, while `Result (Expectation Inequality B.30)` (extended to $ℝ^{n \times n}$ via subadditivity and homogeneity of $\Vert\cdot\Vert$: choosing a dual functional $\ell$ of norm ${1}$ on $ℝ^{n \times n}$ with $\ell(𝔼[X^{\prime}Y]) = \Vert 𝔼[X^{\prime}Y]\Vert$ gives $\Vert 𝔼[X^{\prime}Y]\Vert = 𝔼[\ell(X^{\prime}Y)] \le 𝔼\Vert X^{\prime}Y\Vert$) yields $\Vert 𝔼[X^{\prime}Y]\Vert \le 𝔼\Vert X^{\prime}Y\Vert \le 𝔼[\Vert X\Vert\thinspace\Vert Y\Vert]$. Set $a := (𝔼\Vert X\Vert^{p})^{1/p} \in [0, \infty)$ and $b := (𝔼\Vert Y\Vert^{q})^{1/q} \in [0, \infty)$. If $a = 0$ (resp. $b = 0$), then $\Vert X\Vert = 0$ $ℙ$-a.s. (resp. $\Vert Y\Vert = 0$ $ℙ$-a.s.), so $\Vert X\Vert\thinspace\Vert Y\Vert = 0$ $ℙ$-a.s. and all terms in (B.31) equal ${0}$. If $a \gt 0$ and $b \gt 0$, applying `Result (Geometric Mean Inequality B.4)` pointwise to $u = \Vert X\Vert^{p}/a^{p} \ge 0$ and $v = \Vert Y\Vert^{q}/b^{q} \ge 0$ with weights $(1/p, 1/q)$ gives $\frac{\Vert X\Vert\thinspace\Vert Y\Vert}{ab} = u^{1/p}v^{1/q} \le \frac{\Vert X\Vert^{p}}{pa^{p}} + \frac{\Vert Y\Vert^{q}}{qb^{q}}$; taking expectations yields $\frac{𝔼[\Vert X\Vert\thinspace\Vert Y\Vert]}{ab} \le \frac{1}{p} + \frac{1}{q} = 1$, proving (B.31). On a probability space conjugacy can be relaxed to $1/p + 1/q \le 1$ (with $p' := q/(q - 1) \le p$, apply (B.31) to $(p', q)$ and then `Result (Lyapunov's Inequality B.35)`), but not further: if $1/p + 1/q \gt 1$ and $X = Y = \mathbb{1} _ {A}$ with $ℙ[A] = \eta \in (0, 1)$, $\eta \gt \eta^{1/p + 1/q}$ violates (B.31).

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 205-209; manuscript p. 982.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1685-L1704)
