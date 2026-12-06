[Econometrics: records](../README.md) / [`appendix_b`](README.md)

### Result (Boole's Inequality (Union Bound) B.24)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 1.2

**Regime.** arbitrary probability space; arbitrary events A and B

**Delivers.** two-event union bound P[A U B] <= P[A] + P[B]

**Statement.**
**Boole's Inequality (Union Bound)**. For any events $A$ and $B$,

$$
    ℙ[A \cup B] \leq ℙ[A]+ℙ[B] . \qquad (\text{B.24})
$$

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 1.2.6."

**Note (printed slip).** In Section B.5 the proof heading is misnumbered 'Proof of Boole's Inequality (B.29)'; read '(B.24)'.

**Note (addendum).** Mathematical completion (omitted proof of Boole's union bound): Let $(\Omega, ℱ, ℙ)$ be a probability space and assume $A, B \in ℱ$ (`measure_union_le` in `Mathlib`; cf. `hansen_2022_probabilitystatistics :: Theorem 1.2`). *Proof*: By `Result (Inclusion-Exclusion Principle B.23)` and nonnegativity $ℙ[A \cap B] \ge 0$, $ℙ[A \cup B] = ℙ[A] + ℙ[B] - ℙ[A \cap B] \le ℙ[A] + ℙ[B]$ (with equality iff $ℙ[A \cap B] = 0$). More generally, for any finite or countable sequence $(A _ {j}) _ {j \ge 1}$ in $ℱ$ (used in `Result (Bernstein's Inequality for Vectors B.41)`), disjointifying via $D _ {1} := A _ {1}$ and $D _ {j} := A _ {j} \setminus \bigcup _ {k=1}^{j-1} A _ {k} \subseteq A _ {j}$ gives $\bigcup _ {j} A _ {j} = \bigsqcup _ {j} D _ {j}$ and $ℙ[\bigcup _ {j} A _ {j}] = \sum _ {j} ℙ[D _ {j}] \le \sum _ {j} ℙ[A _ {j}]$ by `Result (Monotone Probability Inequality B.22)`.

**Note.** Theorem 1.2.6 refers to part 6 of Theorem 1.2 in Probability and Statistics for Economists. Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 159-163; manuscript p. 981.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1222-L1227). Also: [`result_boole_s_inequality_union_eq_iff`](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1229-L1236), [`result_boole_s_inequality_union_iUnion`](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1238-L1243), [`result_boole_s_inequality_union_finset`](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1245-L1250)
