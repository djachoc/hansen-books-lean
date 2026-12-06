[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Theorem 4.15

**Depends on:** Theorem 2.13

**Regime.** Random variables X and Y with conjugate exponents p and q at least one. No moment condition stated.

**Delivers.** Product moment bound by the product of the two moment norms.

**Statement.**
**Theorem 4.15** **Hölder's Inequality**. For any random variables $X$ and $Y$ and any $p \geq 1$ and $q \geq 1$ satisfying ${1} / p+1 / q=1$,

$$
    𝔼\vert X Y\vert \leq\left(𝔼\vert X\vert^{p}\right)^{1 / p}\left(𝔼\vert Y\vert^{q}\right)^{1 / q} .
$$

**Proof.**
By the Geometric Mean Inequality (Theorem 2.13) for non-negative $a$ and $b$

$$
    a b=\left(a^{p}\right)^{1 / p}\left(b^{q}\right)^{1 / q} \leq \frac{a^{p}}{p}+\frac{b^{q}}{q} . \qquad (4.3)
$$

Without loss of generality assume $𝔼\vert X\vert^{p}=1$ and $𝔼\vert Y\vert^{q}=1$. Applying (4.3)

$$
    𝔼\vert X Y\vert \leq \frac{𝔼\vert X\vert^{p}}{p}+\frac{𝔼\vert Y\vert^{q}}{q}=\frac{1}{p}+\frac{1}{q}=1
$$

as needed.

**Note (addendum).** Mathematical completion (conjugate boundary $p=1$, zero/infinite norms, and exact $ℙ$-a.s. equality conditions): In `Mathlib` (`ENNReal.lintegral_mul_le_Lp_mul_Lq` and `MeasureTheory.MemLp.integrable_mul`; Bass (2024, Proposition 15.1), Davidson (1994, Theorem 9.21), Davidson (1994, Lemma 9.22), `hansen_2022_econometrics :: Result (Hölder's Inequality B.31)`), three points complete the statement and proof: (1) *Conjugate-exponent range*: For finite reals $p, q$, ${1}/p + 1/q = 1$ with $p \ge 1, q \ge 1$ requires $p \in (1, \infty)$ and $q = p/(p - 1) \in (1, \infty)$; the boundary case $p = 1$ (or $q = 1$) holds in $[1, \infty]$ with $q = \infty$ by interpreting $(𝔼\vert Y\vert^{\infty})^{1/\infty}$ as the essential supremum $\Vert Y\Vert _ {L^{\infty}(ℙ)} := \inf\lbrace M \ge 0 : ℙ[\vert Y\vert \le M] = 1\rbrace$ (Bass (2024, Definition (L infinity norm))), where $\vert XY\vert \le \vert X\vert\thinspace\Vert Y\Vert _ {L^{\infty}(ℙ)}$ $ℙ$-a.s. gives $𝔼\vert XY\vert \le 𝔼\vert X\vert\thinspace\Vert Y\Vert _ {L^{\infty}(ℙ)}$. (2) *Zero and infinite moment cases*: Rescaling $\tilde{X} = \vert X\vert/(𝔼\vert X\vert^{p})^{1/p}$ and $\tilde{Y} = \vert Y\vert/(𝔼\vert Y\vert^{q})^{1/q}$ requires $0 \lt 𝔼\vert X\vert^{p} \lt \infty$ and $0 \lt 𝔼\vert Y\vert^{q} \lt \infty$; if $𝔼\vert X\vert^{p} = 0$ or $𝔼\vert Y\vert^{q} = 0$, then $X = 0$ $ℙ$-a.s. or $Y = 0$ $ℙ$-a.s. so $𝔼\vert XY\vert = 0 \le 0$ (using $0 \cdot \infty = 0$), while if both norms are positive and at least one is $+\infty$, the right-hand side is $+\infty$. Note also that in the printed proof of Young's inequality (4.3) (`Theorem 2.13`), $ab = \exp(\frac{1}{p}\log u + \frac{1}{q}\log v) \le \frac{u}{p} + \frac{v}{q}$ with $u = a^{p}, v = b^{q}$ assumes $a \gt 0, b \gt 0$ (since ${\log 0}$ is undefined), while if $a = 0$ or $b = 0$ then $0 \le \frac{a^{p}}{p} + \frac{b^{q}}{q}$ holds trivially; strict convexity of $\exp$ forces equality in (4.3) iff $a^{p} = b^{q}$. (3) *Exact* $ℙ$*-a.s. equality conditions and Lyapunov's inequality*: For $p, q \in (1, \infty)$ and $X \in L^{p}(ℙ), Y \in L^{q}(ℙ)$, equality $𝔼\vert XY\vert = (𝔼\vert X\vert^{p})^{1/p}(𝔼\vert Y\vert^{q})^{1/q}$ holds if and only if $\alpha\vert X\vert^{p} = \beta\vert Y\vert^{q}$ $ℙ$-almost surely for some nonnegative $(\alpha, \beta) \ne (0, 0)$ (and for $p = 1, q = \infty$ with $X \in L^{1}(ℙ), Y \in L^{\infty}(ℙ)$, iff $\vert Y\vert = \Vert Y\Vert _ {L^{\infty}(ℙ)}$ $ℙ$-a.s. on $\lbrace X \ne 0\rbrace$). Setting $Y \equiv 1$ and $p = s/r \gt 1$ for $0 \lt r \lt s \lt \infty$ applied to $\vert X\vert^{r}$ immediately yields Lyapunov's inequality $(𝔼\vert X\vert^{r})^{1/r} \le (𝔼\vert X\vert^{s})^{1/s}$ (`Theorem 2.11`; Davidson (1994, Theorem 9.23), `hansen_2022_econometrics :: Result (Lyapunov's Inequality B.35)`).

**Note.** Section 4.17 Hölder's and Minkowski's Inequalities. Source passage: Ch_04/Ch_04.md, lines 998-1002; proof lines 1004-1016; manuscript p. 99.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/IndependenceAndCovariance.lean#L305-L313). Also: [`theorem_4_15_one_top`](../../../lean/Hansen_PSE/Ch04/IndependenceAndCovariance.lean#L325-L336), [`theorem_4_15_real`](../../../lean/Hansen_PSE/Ch04/IndependenceAndCovariance.lean#L315-L323)
