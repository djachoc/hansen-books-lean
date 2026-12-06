[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Theorem 4.11

**Depends on:** Theorem 2.13

**Regime.** Any two random variables. No moment condition stated.

**Delivers.** Upper bound on the expected absolute product in terms of the second moments.

**Statement.**
**Theorem 4.11 Cauchy-Schwarz Inequality**. For any random variables $X$ and $Y$

$$
    𝔼\vert X Y\vert \leq \sqrt{𝔼\left[X^{2}\right] 𝔼\left[Y^{2}\right]} .
$$

**Proof.**
By the Geometric Mean Inequality (Theorem 2.13)

$$
    \vert a b\vert=\sqrt{a^{2}} \sqrt{b^{2}} \leq \frac{a^{2}+b^{2}}{2} . \qquad (4.1)
$$

Set $U=\vert X\vert / \sqrt{𝔼\left[X^{2}\right]}$ and $V=\vert Y\vert / \sqrt{𝔼\left[Y^{2}\right]}$. Using (4.1) we obtain

$$
    \vert U V\vert \leq \frac{U^{2}+V^{2}}{2} .
$$

Taking expectations we find

$$
    \frac{𝔼\vert X Y\vert}{\sqrt{𝔼\left[X^{2}\right] 𝔼\left[Y^{2}\right]}}=𝔼\vert U V\vert \leq 𝔼\left[\frac{U^{2}+V^{2}}{2}\right]=1
$$

the final equality since $𝔼\left[U^{2}\right]=1$ and $𝔼\left[V^{2}\right]=1$. This is the theorem.

**Note (addendum).** Mathematical completion (boundary cases and exact $ℙ$-a.s. equality conditions): In `Mathlib` (`ENNReal.lintegral_mul_le_Lp_mul_Lq` at $p = q = 2$ and `real_inner_le_norm`; Bass (2024, Proposition 15.1), Bass (2024, Theorem 19.2), Davidson (1994, Theorem 9.20), `hansen_2022_econometrics :: Result (Cauchy-Schwarz Inequality B.32)`), the printed proof divides by $\sqrt{𝔼[X^{2}]}$ and $\sqrt{𝔼[Y^{2}]}$, which requires $0 \lt 𝔼[X^{2}] \lt \infty$ and $0 \lt 𝔼[Y^{2}] \lt \infty$. The remaining extended-nonnegative cases in $[0, \infty]$ hold directly: if $𝔼[X^{2}] = 0$ (or $𝔼[Y^{2}] = 0$), then $X^{2} \ge 0$ forces $X = 0$ $ℙ$-almost surely (or $Y = 0$ $ℙ$-a.s. by Bass (2024, Proposition 8.1)), so $\vert XY\vert = 0$ $ℙ$-a.s. and $𝔼\vert XY\vert = 0 \le 0$ (using the measure-theoretic convention $0 \cdot \infty = 0$); if $𝔼[X^{2}] \gt 0$ and $𝔼[Y^{2}] \gt 0$ with at least one equal to $+\infty$, the right-hand side is $+\infty$ so the bound holds trivially in $[0, \infty]$. When $X, Y \in L^{2}(ℙ)$, combining with `Theorem 2.10` (`hansen_2022_econometrics :: Result (Expectation Inequality B.30)`) gives $\vert 𝔼[XY]\vert \le 𝔼\vert XY\vert \le \sqrt{𝔼[X^{2}]𝔼[Y^{2}]}$. For $X, Y \in L^{2}(ℙ)$, since $\frac{U^{2} + V^{2}}{2} - \vert UV\vert = \frac{1}{2}(\vert U\vert - \vert V\vert)^{2} \ge 0$, modulus equality $𝔼\vert XY\vert = \sqrt{𝔼[X^{2}]𝔼[Y^{2}]}$ holds if and only if $\alpha\vert X\vert = \beta\vert Y\vert$ $ℙ$-almost surely for some nonnegative $(\alpha, \beta) \ne (0, 0)$ (i.e., $X = 0$ a.s., $Y = 0$ a.s., or $\vert Y\vert = c\vert X\vert$ a.s. for some $c \gt 0$), whereas signed equality $\vert 𝔼[XY]\vert = \sqrt{𝔼[X^{2}]𝔼[Y^{2}]}$ additionally requires $\vert 𝔼[XY]\vert = 𝔼\vert XY\vert$ ($X Y$ $ℙ$-a.s. of constant sign) and thus holds if and only if $X = 0$ $ℙ$-a.s. or $Y = \lambda X$ $ℙ$-a.s. for some deterministic $\lambda \in ℝ$.

**Note.** Section 4.13 Cauchy-Schwarz. Source passage: Ch_04/Ch_04.md, lines 734-738; proof lines 740-758; manuscript p. 93.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/IndependenceAndCovariance.lean#L195-L204). Also: [`theorem_4_11_real`](../../../lean/Hansen_PSE/Ch04/IndependenceAndCovariance.lean#L206-L228)
