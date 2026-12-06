[Econometrics: records](../README.md) / [`ch08`](README.md)

### Theorem 8.2

**Depends on:** Definition (8.2 constrained least squares), Definition (8.1 linear constraints), Theorem 8.1, Exercise 8.7

**Regime.** Linear regression with conditional mean-zero errors and the correct full-rank linear restriction (8.1).

**Delivers.** Conditional unbiasedness of CLS given the design.

**Statement.**
**Theorem 8.2** In the linear regression model (8.14)-(8.15) under (8.1), $𝔼\left[\widetilde{\beta} _ {\text {cls }} \mid 𝑿\right]=\beta$.

**Referenced equations:**

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e  \qquad (8.14)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼[e \mid X] & =0 . \qquad (8.15)
    \end{aligned}
$$

$$
    𝑹^{\prime} \beta=𝒄 \qquad (8.1)
$$

**Proof.** Not proved in source. The book says: "For a proof see Exercise 8.7."

**Note (addendum).** Mathematical completion (omitted proof of `Theorem 8.2`): Assume $n \ge k \ge 1$, $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$, $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$, $𝑹^{\prime}\beta = 𝒄$, $𝔼\vert e _ {i}\vert \lt \infty$ ($i = 1, \dots, n$), and full-design strict exogeneity $𝔼[𝒆 \mid 𝑿] = 0$ a.s. (which follows from rowwise $𝔼[e _ {i} \mid X _ {i}] = 0$ in (8.15) under mutual independence across $i$ as in `Assumption 4.1`, whereas in dynamic autoregressions $Y _ {i} = \beta Y _ {i-1} + e _ {i}$ with $𝔼[e _ {i} \mid Y _ {i-1}] = 0$ alone, $𝔼[𝒆 \mid 𝑿] \ne 0$ and finite-sample unbiasedness fails; likewise, if $𝑹^{\prime}\beta = 𝒄^{\ast} \ne 𝒄$, $𝔼[\widetilde{\beta} _ {\mathrm{cls}} \mid 𝑿] = \beta - (𝑿^{\prime}𝑿)^{-1}𝑹[𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑹]^{-1}(𝒄^{\ast} - 𝒄) \ne \beta$). *Proof*: On the $\text{probability-}{1}$ event $\lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k\rbrace$, the matrix $𝑳(𝑿) := (𝑿^{\prime}𝑿)^{-1}𝑿^{\prime} - 𝑨𝑿^{\prime}$ is $\sigma(𝑿)$-measurable and finite. Taking conditional expectations in part 2 of `Theorem 8.1` via linearity and the conditioning theorem (`Theorem 2.3`) yields $𝔼[\widetilde{\beta} _ {\mathrm{cls}} - \beta \mid 𝑿] = 𝑳(𝑿)𝔼[𝒆 \mid 𝑿] = 0$ a.s., whence $𝔼[\widetilde{\beta} _ {\mathrm{cls}} \mid 𝑿] = \beta$ a.s.

**Note.** The book defers the proof to Exercise 8.7, which is marked UNVERIFIED (an exercise posed without a solution). Section 8.4 Finite Sample Properties. Source passage: Ch_08/Ch_08.md, lines 214-214; manuscript p. 200.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/FiniteSampleCLSAndMD.lean#L665-L938). Also: [`theorem_8_2`](../../../lean/Hansen_METRICS/Ch08/FiniteSampleCLSAndMD.lean#L634-L658)
