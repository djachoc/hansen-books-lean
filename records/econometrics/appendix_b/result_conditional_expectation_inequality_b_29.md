[Econometrics: records](../README.md) / [`appendix_b`](README.md)

### Result (Conditional Expectation Inequality B.29)

**Depends on:** Result (Conditional Jensen's Inequality B.28), Theorem 2.1

**Regime.** random variables (Y, X) in R x R^k; exponent r >= 1 with E&#124;Y&#124;^r < infty

**Delivers.** L^r contraction property of conditional expectation E&#124;E(Y &#124; X)&#124;^r <= E&#124;Y&#124;^r < infty

**Statement.**
**Conditional Expectation Inequality**. For any $r \geq 1$ and for any random variables $(Y, X) \in ℝ \times ℝ^{k}$ such that $𝔼\vert Y\vert^{r}\lt\infty$,

$$
    𝔼\vert 𝔼(Y \mid X)\vert^{r} \leq 𝔼\vert Y\vert^{r}\lt\infty . \qquad (\text{B.29})
$$

**Referenced equations:**

$$
    g(𝔼[Y \mid X]) \leq 𝔼[g(Y) \mid X] . \qquad (\text{B.28})
$$

**Proof.**
**Proof of Conditional Expectation Inequality (B.29)**. As the function $\vert u\vert^{r}$ is convex for $r \geq 1$, the conditional Jensen's inequality (B.28) implies

$$
    \vert 𝔼[Y \mid X]\vert^{r} \leq 𝔼\left[\vert Y\vert^{r} \mid X\right] .
$$

Taking unconditional expectations and the law of iterated expectations, we obtain

$$
    𝔼\left[\vert 𝔼[Y \mid X]\vert^{r}\right] \leq 𝔼\left[𝔼\left[\vert Y\vert^{r} \mid X\right]\right]=𝔼\left[\vert Y\vert^{r}\right]\lt\infty
$$

as required.

**Note (addendum).** Mathematical completion: Assume $Y : (\Omega, ℱ, ℙ) \to ℝ$ is Borel measurable with $𝔼\vert Y\vert^{r} \lt \infty$ for some $r \ge 1$, and let $X$ be any random element (or $𝒢 = \sigma(X) \subseteq ℱ$ any $\text{sub-}\sigma$-field; cf. `hansen_2022_probabilitystatistics :: Theorem 4.14`). First, $\vert y\vert \le 1 + \vert y\vert^{r}$ (or `Result (Lyapunov's Inequality B.35)`) ensures $𝔼\vert Y\vert \le 1 + 𝔼\vert Y\vert^{r} \lt \infty$, so $𝔼[Y \mid X] \in L^{1}(ℙ)$ is well-defined before invoking `Result (Conditional Jensen's Inequality B.28)` with convex $g(u) := \vert u\vert^{r}$ ($r \ge 1$); taking unconditional expectations via monotonicity and the law of iterated expectations $𝔼[𝔼[\vert Y\vert^{r} \mid X]] = 𝔼\vert Y\vert^{r}$ then shows conditional expectation is a contraction on $L^{r}(ℙ)$ (likewise $𝔼\Vert 𝔼[Y \mid X]\Vert^{r} \le 𝔼\Vert Y\Vert^{r}$ for $Y \in ℝ^{m}$ using convex $g(𝒚) = \Vert 𝒚\Vert^{r}$). The restriction $r \ge 1$ cannot be weakened to $0 \lt r \lt 1$: for $ℙ[Y = 0] = ℙ[Y = 2] = 1/2$, trivial $X \equiv 0$, and $r = 1/2$, $𝔼\vert 𝔼[Y \mid X]\vert^{1/2} = 1 \gt 2^{-1/2} = 𝔼\vert Y\vert^{1/2}$.

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 193-197; proof lines 526-538; manuscript p. 982.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1393-L1422). Also: [`result_conditional_expectation_inequality_b_vector`](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1424-L1458)
