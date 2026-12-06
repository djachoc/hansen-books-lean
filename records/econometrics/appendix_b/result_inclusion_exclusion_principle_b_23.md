[Econometrics: records](../README.md) / [`appendix_b`](README.md)

### Result (Inclusion-Exclusion Principle B.23)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 1.2

**Regime.** arbitrary probability space; arbitrary events A and B

**Delivers.** two-event inclusion-exclusion identity P[A U B] = P[A] + P[B] - P[A intersect B]

**Statement.**
**Inclusion-Exclusion Principle**. For any events $A$ and $B$,

$$
    ℙ[A \cup B]=ℙ[A]+ℙ[B]-ℙ[A \cap B] . \qquad (\text{B.23})
$$

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 1.2.5."

**Note (addendum).** Mathematical completion (omitted proof of two-event inclusion–exclusion): Let $(\Omega, ℱ, ℙ)$ be a probability space and assume $A, B \in ℱ$ (`measure_union` in `Mathlib`; cf. `hansen_2022_probabilitystatistics :: Theorem 1.2`). *Proof*: Decompose $A \cup B = A \cup (B \setminus A)$ and $B = (A \cap B) \cup (B \setminus A)$, where $A \cap (B \setminus A) = \varnothing$, $(A \cap B) \cap (B \setminus A) = \varnothing$, and $A \cap B, B \setminus A \in ℱ$. Finite additivity gives $ℙ[A \cup B] = ℙ[A] + ℙ[B \setminus A]$ and $ℙ[B] = ℙ[A \cap B] + ℙ[B \setminus A]$; since all probabilities lie in $[0, 1]$ (finite, avoiding $\infty - \infty$), subtracting $ℙ[B \setminus A] = ℙ[B] - ℙ[A \cap B]$ yields $ℙ[A \cup B] = ℙ[A] + ℙ[B] - ℙ[A \cap B]$.

**Note.** Theorem 1.2.5 refers to part 5 of Theorem 1.2 in Probability and Statistics for Economists. Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 153-157; manuscript p. 981.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1212-L1220)
