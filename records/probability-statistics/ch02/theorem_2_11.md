[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Theorem 2.11

**Depends on:** Theorem 2.9

**Regime.** Any random variable X and positive orders r and p with r at most p, no moment condition stated.

**Delivers.** Monotonicity of absolute moment norms in the moment order.

**Statement.**
**Theorem 2.11** **Lyapunov's Inequality**. For any random variable $X$ and any $0\lt r \leq p$

$$
    \left(𝔼\vert X\vert^{r}\right)^{1 / r} \leq\left(𝔼\vert X\vert^{p}\right)^{1 / p} .
$$

**Proof.**
The function $g(x)=x^{p / r}$ is convex for $x\gt0$ since $p \geq r$. Let $Y=\vert X\vert^{r}$. By Jensen's inequality

$$
    g(𝔼[Y]) \leq 𝔼[g(Y)]
$$

or

$$
    \left(𝔼\vert X\vert^{r}\right)^{p / r} \leq 𝔼\vert X\vert^{p} .
$$

Raising both sides to the power ${1} / p$ completes the proof.

**Note (addendum).** Mathematical completion (complete Jensen and Hölder proofs, $L^{p}$ norm ordering for $1 \le r \le s$, and equality condition): (1) *Completing the Jensen proof for* $0 \lt r \le p \lt \infty$: Since $Y = \vert X\vert^{r}$ takes values in $[0, \infty)$ (including ${0}$ whenever $ℙ[X = 0] \gt 0$), extend $g(u) = u^{p/r}$ continuously to $[0, \infty)$ by $g(0) = 0$; since $p/r \ge 1$, $g$ is convex on the entire closed half-line $[0, \infty)$ (strictly convex when $r \lt p$). If $𝔼\vert X\vert^{p} = \infty$, the inequality holds trivially in $[0, \infty]$; if $𝔼\vert X\vert^{p} \lt \infty$, one must *first* verify $𝔼[Y] = 𝔼\vert X\vert^{r} \lt \infty$ before applying Theorem 2.9 to $Y$, which follows without circularity from the pointwise bound $u^{r} \le 1 + u^{p}$ for all $u \ge 0$ ($u^{r} \le 1$ on $[0, 1]$ and $u^{r} \le u^{p}$ on $(1, \infty){}$), giving $𝔼\vert X\vert^{r} \le 1 + 𝔼\vert X\vert^{p} \lt \infty$; applying Theorem 2.9 to $g(Y) = \vert X\vert^{p}$ then gives $(𝔼\vert X\vert^{r})^{p/r} \le 𝔼\vert X\vert^{p}$, and raising to $1/p \gt 0$ yields $\Vert X\Vert _ {r} := (𝔼\vert X\vert^{r})^{1/r} \le (𝔼\vert X\vert^{p})^{1/p} =: \Vert X\Vert _ {p}$ (with equality for $0 \lt r \lt p$ and $\Vert X\Vert _ {p} \lt \infty$ iff $\vert X\vert$ is degenerate $ℙ$-a.s.; see Davidson (1994, Theorem 9.23) and companion `hansen_2022_econometrics :: Result (Lyapunov's Inequality B.35)`). (2) *Hölder derivation and* $L^{p}(ℙ)$ *norm hierarchy for* $1 \le r \le s \lt \infty$: Equivalently, for $0 \lt r \lt s \lt \infty$, applying Hölder's inequality (Theorem 4.15; Bass (2024, Proposition 15.1), Davidson (1994, Theorem 9.21), and `hansen_2022_econometrics :: Result (Hölder's Inequality B.31)`) to $\vert X\vert^{r} \cdot 1$ with conjugate exponents $q _ {1} = s/r \gt 1$ and $q _ {2} = s/(s - r) \gt 1$ gives $𝔼\vert X\vert^{r} \le (𝔼[(\vert X\vert^{r})^{s/r}])^{r/s}(𝔼[1^{q _ {2}}])^{1/q _ {2}} = (𝔼\vert X\vert^{s})^{r/s}$, so $\Vert X\Vert _ {r} \le \Vert X\Vert _ {s}$ (`MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le` and `MeasureTheory.MemLp.mono_exponent` in Mathlib; the case $r = 1, s = 2$ is Cauchy–Schwarz in `hansen_2022_econometrics :: Result (Cauchy-Schwarz Inequality B.32)`). For $1 \le r \le s \lt \infty$, Minkowski's inequality (Theorem 4.16; Bass (2024, Proposition 15.3), Davidson (1994, Theorem 9.27), and `hansen_2022_econometrics :: Result (Minkowski's Inequality B.34)`) makes $\Vert\cdot\Vert _ {p}$ a genuine seminorm on $L^{p}(ℙ)$, so Lyapunov's inequality establishes the contractive Banach-space inclusion $L^{s}(ℙ) \hookrightarrow L^{r}(ℙ) \hookrightarrow L^{1}(ℙ)$.

**Note.** Section 2.19 Applications of Jensen's Inequality. Source passage: Ch_02/Ch_02.md, lines 896-900; proof lines 902-914; manuscript p. 43.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L140-L146). Also: [`theorem_2_11_lintegral`](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L148-L155)
