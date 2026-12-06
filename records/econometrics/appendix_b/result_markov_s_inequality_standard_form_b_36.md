[Econometrics: records](../README.md) / [`appendix_b`](README.md)

### Result (Markov's Inequality (standard form) B.36)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 7.3

**Regime.** random vector X in R^k; non-negative function g(x) >= 0; threshold epsilon > 0

**Delivers.** tail probability bound P[g(X) > epsilon] <= epsilon^{-1} E[g(X)]

**Statement.**
**Markov's Inequality (standard form)**. For any random $X \in ℝ^{k}$, non-negative function $g(x) \geq 0$, and any ${\epsilon\gt0}$,

$$
    ℙ[g(X)\gt\epsilon] \leq \epsilon^{-1} 𝔼[g(X)] . \qquad (\text{B.36})
$$

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 7.3."

**Note (addendum).** Mathematical completion (measurability hypothesis and omitted proof): Let $X : (\Omega, ℱ, ℙ) \to ℝ^{k}$ ($k \ge 1$) and $g : ℝ^{k} \to [0, \infty)$ be Borel measurable, and let ${\epsilon \gt 0}$ (both ${\epsilon \gt 0}$ and nonnegativity $g \ge 0$ are essential: for $g(X) \equiv -2$ and $\epsilon = 1$, $0 \not\le -2$; `MeasureTheory.mul_meas_ge_le_lintegral` in `Mathlib`, cf. `hansen_2022_probabilitystatistics :: Theorem 7.3`). *Proof*: Deduce (B.36) immediately from `Result (Markov's Inequality (strong form) B.37)` via $g(X)\mathbb{1}\lbrace g(X) \gt \epsilon\rbrace \le g(X)$, or directly from the everywhere pointwise inequality $\epsilon\thinspace\mathbb{1}\lbrace g(X) \gt \epsilon\rbrace \le \epsilon\thinspace\mathbb{1}\lbrace g(X) \ge \epsilon\rbrace \le g(X)$ (on $\lbrace g(X) \lt \epsilon\rbrace$ the left side is $0 \le g(X)$, and on $\lbrace g(X) \ge \epsilon\rbrace$ it is $\epsilon \le g(X){}$): taking expectations in $[0, \infty]$ gives $\epsilon\thinspace ℙ[g(X) \gt \epsilon] \le \epsilon\thinspace ℙ[g(X) \ge \epsilon] \le 𝔼[g(X)]$, and dividing by ${\epsilon \gt 0}$ yields both (B.36) and the closed-tail strengthening $ℙ[g(X) \ge \epsilon] \le \epsilon^{-1}𝔼[g(X)]$.

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 235-239; manuscript p. 983.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L49-L86)
