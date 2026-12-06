[Econometrics: records](../README.md) / [`appendix_b`](README.md)

### Result (Chebyshev's Inequality B.38)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 7.1

**Regime.** scalar random variable X in R; threshold epsilon > 0; finite variance left implicit

**Delivers.** deviation tail bound P[&#124;X - E[X]&#124; > epsilon] <= epsilon^{-2} var[X]

**Statement.**
**Chebyshev's Inequality**. For any random $X \in ℝ$ and any ${\epsilon\gt0}$,

$$
    ℙ[\vert X-𝔼[X]\vert\gt\epsilon] \leq \epsilon^{-2} \mathop{\mathrm{var}}\nolimits[X] . \qquad (\text{B.38})
$$

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 7.1."

**Note (addendum).** Mathematical completion (moment hypothesis and omitted proof): Let $X : (\Omega, ℱ, ℙ) \to ℝ$ be Borel measurable with $𝔼[X^{2}] \lt \infty$ (so $𝔼\vert X\vert \le (𝔼[X^{2}])^{1/2} \lt \infty$ by `Result (Lyapunov's Inequality B.35)` and $\mu := 𝔼[X] \in ℝ$ exists; if $𝔼\vert X\vert = \infty$, as for $X \sim \mathrm{Cauchy}(0, 1)$, $𝔼[X]$ is undefined, whereas if $𝔼\vert X\vert \lt \infty$ and $\mathop{\mathrm{var}}\nolimits[X] = \infty$, (B.38) holds trivially with $+\infty$ on the right), and let ${\epsilon \gt 0}$ (`ProbabilityTheory.meas_ge_le_variance_div_sq` in `Mathlib`; cf. `hansen_2022_probabilitystatistics :: Theorem 7.1`). *Proof*: Since ${\epsilon \gt 0}$, strict monotonicity of $u \mapsto u^{2}$ on $[0, \infty)$ gives $\lbrace\vert X - \mu\vert \gt \epsilon\rbrace = \lbrace(X - \mu)^{2} \gt \epsilon^{2}\rbrace$ (and $\lbrace\vert X - \mu\vert \ge \epsilon\rbrace = \lbrace(X - \mu)^{2} \ge \epsilon^{2}\rbrace$). Applying `Result (Markov's Inequality (standard form) B.36)` to the nonnegative Borel function $g(x) := (x - \mu)^{2} \ge 0$ at threshold $\epsilon^{2} \gt 0$ yields $ℙ[\vert X - 𝔼[X]\vert \gt \epsilon] \le ℙ[\vert X - 𝔼[X]\vert \ge \epsilon] \le \epsilon^{-2}𝔼[(X - 𝔼[X])^{2}] = \epsilon^{-2}\mathop{\mathrm{var}}\nolimits[X]$ without requiring $X$ to admit a density.

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 247-251; manuscript p. 983.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L215-L229)
