[Econometrics: records](../README.md) / [`appendix_b`](README.md)

### Result (Markov's Inequality (strong form) B.37)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 7.3

**Regime.** random vector X in R^k; non-negative function g(x) >= 0; threshold epsilon > 0

**Delivers.** truncated-moment tail bound P[g(X) > epsilon] <= epsilon^{-1} E[g(X) 1{g(X) > epsilon}]

**Statement.**
**Markov's Inequality (strong form)**. For any random $X \in ℝ^{k}$, non-negative function $g(x) \geq 0$, and any ${\epsilon\gt0}$,

$$
    ℙ[g(X)\gt\epsilon] \leq^{-1} 𝔼[g(X) \mathbb{1}\lbrace g(X)\gt\epsilon\rbrace] . \qquad (\text{B.37})
$$

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 7.3."

**Note (printed slip).** Display (B.37) omits $\epsilon$ before the exponent $-1$, printing $\text{'}\leq^{-1} 𝔼[g(X)\mathbb{1}\lbrace g(X) \gt \epsilon\rbrace]$'; read $\text{'}\leq \epsilon^{-1} 𝔼[g(X)\mathbb{1}\lbrace g(X) \gt \epsilon\rbrace]$'.

**Note (addendum).** Mathematical completion (measurability hypothesis and omitted proof): Complementing the printed slip ($\epsilon^{-1}$), let $X : (\Omega, ℱ, ℙ) \to ℝ^{k}$ ($k \ge 1$) and $g : ℝ^{k} \to [0, \infty)$ be Borel measurable (nonnegativity $g(x) \ge 0$ is needed only on $\lbrace x : g(x) \gt \epsilon\rbrace$, automatic since ${\epsilon \gt 0}$!), and fix ${\epsilon \gt 0}$ (cf. `hansen_2022_probabilitystatistics :: Theorem 7.3` and Davidson (1994, Corollary 9.10)). *Proof*: For every $\omega \in \Omega$, either $g(X(\omega)) \le \epsilon$, in which case $\epsilon\thinspace\mathbb{1}\lbrace g(X(\omega)) \gt \epsilon\rbrace = 0 = g(X(\omega))\mathbb{1}\lbrace g(X(\omega)) \gt \epsilon\rbrace$, or $g(X(\omega)) \gt \epsilon$, in which case $\epsilon\thinspace\mathbb{1}\lbrace g(X(\omega)) \gt \epsilon\rbrace = \epsilon \lt g(X(\omega)) = g(X(\omega))\mathbb{1}\lbrace g(X(\omega)) \gt \epsilon\rbrace$. Integrating the everywhere inequality $\epsilon\thinspace\mathbb{1}\lbrace g(X) \gt \epsilon\rbrace \le g(X)\mathbb{1}\lbrace g(X) \gt \epsilon\rbrace$ against $ℙ$ in $[0, \infty]$ and dividing by ${\epsilon \gt 0}$ yields $ℙ[g(X) \gt \epsilon] \le \epsilon^{-1}𝔼[g(X)\mathbb{1}\lbrace g(X) \gt \epsilon\rbrace]$ (and similarly $ℙ[g(X) \ge \epsilon] \le \epsilon^{-1}𝔼[g(X)\mathbb{1}\lbrace g(X) \ge \epsilon\rbrace]$), which is strictly tighter than (B.36) whenever $𝔼[g(X)\mathbb{1}\lbrace0 \lt g(X) \le \epsilon\rbrace] \gt 0$ and underpins the Lindeberg truncation arguments of Chapter 6.

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 241-245; manuscript p. 983.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L90-L165). Also: [`result_markov_s_inequality_strong_any_sign`](../../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L167-L211)
