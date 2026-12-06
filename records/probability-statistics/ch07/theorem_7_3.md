[Probability and Statistics: records](../README.md) / [`ch07`](README.md)

### Theorem 7.3

**Depends on:** none

**Regime.** Single random variable and positive threshold, no moment condition stated.

**Delivers.** Tail bound by a truncated first absolute moment and by the first absolute moment.

**Statement.**
**Theorem 7.3 Markov's Inequality**. For any random variable $X$ and any ${\delta\gt0}$

$$
    ℙ[\vert X\vert \geq \delta] \leq \frac{𝔼[\vert X\vert \mathbb{1}\lbrace\vert X\vert \geq \delta\rbrace]}{\delta} \leq \frac{𝔼\vert X\vert}{\delta} .
$$

**Proof.** Not proved in source. The book says: "Markov's inequality can be shown by an argument similar to that for Chebyshev's."

**Note (addendum).** Mathematical completion (omitted proof of Theorem 7.3): Let $X : (\Omega, ℱ, ℙ) \to ℝ$ be a Borel-measurable random variable with $𝔼\vert X\vert \lt \infty$ (in $[0, \infty]$ both inequalities hold without any moment condition; `MeasureTheory.mul_meas_ge_le_lintegral` in `Mathlib`; Bass (2024, Lemma 10.4); Davidson (1994, Theorem 9.9); Davidson (1994, Corollary 9.10); companion `hansen_2022_econometrics :: Result (Markov's Inequality (standard form) B.36)` and `hansen_2022_econometrics :: Result (Markov's Inequality (strong form) B.37)`) and let ${\delta \gt 0}$. Pointwise on $\Omega$, $\delta\mathbb{1}\lbrace\vert X\vert \ge \delta\rbrace \le \vert X\vert\mathbb{1}\lbrace\vert X\vert \ge \delta\rbrace \le \vert X\vert$, since on $\lbrace\vert X\vert \lt \delta\rbrace$ the first two expressions equal $0 \le \vert X\vert$, while on $\lbrace\vert X\vert \ge \delta\rbrace$ they satisfy $\delta \le \vert X\vert = \vert X\vert$. Dividing by ${\delta \gt 0}$ gives $\mathbb{1}\lbrace\vert X\vert \ge \delta\rbrace \le \delta^{-1}\vert X\vert\mathbb{1}\lbrace\vert X\vert \ge \delta\rbrace \le \delta^{-1}\vert X\vert$, and taking expectations by monotonicity and linearity yields $ℙ[\vert X\vert \ge \delta] = 𝔼[\mathbb{1}\lbrace\vert X\vert \ge \delta\rbrace] \le \delta^{-1}𝔼[\vert X\vert\mathbb{1}\lbrace\vert X\vert \ge \delta\rbrace] \le \delta^{-1}𝔼\vert X\vert$. More generally, for any nondecreasing nonnegative $g : [0, \infty) \to [0, \infty)$ with $g(\delta) \gt 0$ (Davidson (1994, Corollary 9.11)), $g(\delta)\mathbb{1}\lbrace\vert X\vert \ge \delta\rbrace \le g(\vert X\vert)\mathbb{1}\lbrace\vert X\vert \ge \delta\rbrace \le g(\vert X\vert)$ gives $ℙ[\vert X\vert \ge \delta] \le g(\delta)^{-1}𝔼[g(\vert X\vert)\mathbb{1}\lbrace\vert X\vert \ge \delta\rbrace] \le g(\delta)^{-1}𝔼[g(\vert X\vert)]$, recovering $g(u) = u^{r}$ ($r \gt 0$) and `Theorem 7.1` at $g(u) = u^{2}$ applied to $X - 𝔼[X]$.

**Note.** The preceding density argument is in the proof of Theorem 7.1. Section 7.4 Chebyshev's Inequality. Source passage: Ch_07/Ch_07.md, lines 132-136; manuscript p. 152.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch07/ConvergenceAndWeakLaws.lean#L157-L194). Also: [`theorem_7_3_real`](../../../lean/Hansen_PSE/Ch07/ConvergenceAndWeakLaws.lean#L196-L255)
