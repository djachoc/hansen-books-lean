[Econometrics: records](../README.md) / [`appendix_b`](README.md)

### Result (Monotone Probability Inequality B.22)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 1.2

**Regime.** arbitrary probability space; events A and B with A subset B

**Delivers.** monotonicity of probability P[A] <= P[B]

**Statement.**
**Monotone Probability Inequality**. For any events $A$ and $B$ such that $A \subset B$,

$$
    ℙ[A] \leq ℙ[B] . \qquad (\text{B.22})
$$

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 1.2.4."

**Note (addendum).** Mathematical completion (omitted proof of probability monotonicity): Let $(\Omega, ℱ, ℙ)$ be a probability space (`MeasureTheory.IsProbabilityMeasure` in `Mathlib`) and assume $A, B \in ℱ$ with $A \subseteq B$ (cf. `hansen_2022_probabilitystatistics :: Theorem 1.2`). *Proof*: Applying countable additivity to $(\varnothing, \varnothing, \dots)$ gives $ℙ[\varnothing] = \sum _ {k=1}^{\infty} ℙ[\varnothing] \in [0, 1]$, forcing $ℙ[\varnothing] = 0$, and padding $(E _ {1}, E _ {2}, \varnothing, \varnothing, \dots)$ yields finite additivity for disjoint measurable sets. Since $A, B \in ℱ$ and $A \subseteq B$, $B \setminus A = B \cap A^{c} \in ℱ$ is disjoint from $A$ with $B = A \cup (B \setminus A)$, so finite additivity and nonnegativity $ℙ[B \setminus A] \ge 0$ give $ℙ[B] = ℙ[A] + ℙ[B \setminus A] \ge ℙ[A]$ (`measure_mono`).

**Note.** Theorem 1.2.4 refers to part 4 of Theorem 1.2 in Probability and Statistics for Economists. Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 147-151; manuscript p. 981.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1205-L1210)
