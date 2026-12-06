[Econometrics: records](../README.md) / [`appendix_b`](README.md)

### Result (Bonferroni's Inequality B.25)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 1.2

**Regime.** arbitrary probability space; arbitrary events A and B

**Delivers.** lower bound on intersection probability P[A intersect B] >= P[A] + P[B] - 1

**Statement.**
**Bonferroni's Inequality**. For any events $A$ and $B$,

$$
    ℙ[A \cap B] \geq ℙ[A]+ℙ[B]-1 . \qquad (\text{B.25})
$$

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 1.2.7."

**Note (addendum).** Mathematical completion (omitted proof of Bonferroni's inequality): Let $(\Omega, ℱ, ℙ)$ be a probability space and assume $A, B \in ℱ$ (cf. `hansen_2022_probabilitystatistics :: Theorem 1.2`). *Proof*: Applying `Result (Monotone Probability Inequality B.22)` to $A \cup B \subseteq \Omega$ gives $ℙ[A \cup B] \le ℙ[\Omega] = 1$, and rearranging `Result (Inclusion-Exclusion Principle B.23)` yields $ℙ[A \cap B] = ℙ[A] + ℙ[B] - ℙ[A \cup B] \ge ℙ[A] + ℙ[B] - 1$ (equivalently, applying `Result (Boole's Inequality (Union Bound) B.24)` to $(A \cap B)^{c} = A^{c} \cup B^{c}$ gives $1 - ℙ[A \cap B] \le (1 - ℙ[A]) + (1 - ℙ[B])$, which extends immediately to $m \ge 1$ events as $ℙ[\bigcap _ {j=1}^{m} A _ {j}] \ge \sum _ {j=1}^{m} ℙ[A _ {j}] - (m - 1){}$).

**Note.** Theorem 1.2.7 refers to part 7 of Theorem 1.2 in Probability and Statistics for Economists. Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 165-169; manuscript p. 982.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1252-L1257). Also: [`result_bonferroni_s_inequality_b_finset`](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1259-L1274)
