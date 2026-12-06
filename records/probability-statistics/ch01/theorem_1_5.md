[Probability and Statistics: records](../README.md) / [`ch01`](README.md)

### Theorem 1.5

**Depends on:** Definition 1.1, Definition 1.2, Definition 1.3, Theorem 1.1

**Regime.** A partition of the sample space with positive probability in every cell. No moment condition.

**Delivers.** An event probability as a weighted sum of conditional probabilities.

**Statement.**
**Theorem 1.5 Law of Total Probability**. If $\left\lbrace B _ {1}, B _ {2}, \cdots\right\rbrace$ is a partition of $S$ and $ℙ\left[B _ {i}\right]\gt0$ for all $i$ then

$$
    ℙ[A]=\sum _ {i=1}^{\infty} ℙ\left[A \mid B _ {i}\right] ℙ\left[B _ {i}\right] .
$$

**Proof.**
An important relationship can be derived from the partitioning theorem (Theorem 1.1) which states that if $\left\lbrace B _ {i}\right\rbrace$ is a partition of the sample space $S$ then

$$
    A=\bigcup _ {i=1}^{\infty}\left(A \cap B _ {i}\right) .
$$

Since the events $\left(A \cap B _ {i}\right)$ are disjoint an application of the third Axiom and the definition of conditional probability implies

$$
    ℙ[A]=\sum _ {i=1}^{\infty} ℙ\left[A \cap B _ {i}\right]=\sum _ {i=1}^{\infty} ℙ\left[A \mid B _ {i}\right] ℙ\left[B _ {i}\right] .
$$

This is called the Law of Total Probability.

**Note (addendum).** Mathematical completion: Assume $A \in ℬ$ and $\lbrace B _ {i}\rbrace _ {i \in I} \subseteq ℬ$ is a finite ($I = \lbrace1, \dots, K\rbrace$) or countably infinite ($I = ℕ$) measurable partition of $S$ (so $\sum _ {i \in I} ℙ[B _ {i}] = ℙ[\bigcup _ {i \in I} B _ {i}] = ℙ[S] = 1$) satisfying the division guard $ℙ[B _ {i}] \gt 0$ for all $i \in I$, yielding $ℙ[A] = \sum _ {i \in I} ℙ[A \mid B _ {i}]ℙ[B _ {i}]$ (in `Mathlib` via `ProbabilityTheory.cond_mul_eq_inter`, `MeasureTheory.measure_iUnion` and `Set.inter_iUnion`; two-cell case `ProbabilityTheory.cond_add_cond_compl_eq`). Allowing finite index sets $I$ explicitly without padding by $B _ {i} = \varnothing$ ($i \gt K$) is essential (as used in `Example (1.9 odd die roll)` and Theorem 1.6), because $B _ {i} = \varnothing$ has $ℙ[B _ {i}] = 0$ and violates $ℙ[B _ {i}] \gt 0$ for all $i \ge 1$. More generally, if $\lbrace B _ {i}\rbrace _ {i \in I} \subseteq ℬ$ are pairwise disjoint with $\sum _ {i \in I} ℙ[B _ {i}] = ℙ[\bigcup _ {i \in I} B _ {i}] = 1$ (an almost-sure countable partition possibly containing null cells), then part 4 of Theorem 1.2 (Bass (2024, Proposition 3.5)) gives $0 \le ℙ[A \cap (\bigcup _ {i \in I} B _ {i})^{c}] \le 1 - ℙ[\bigcup _ {i \in I} B _ {i}] = 0$ and $0 \le ℙ[A \cap B _ {i}] \le ℙ[B _ {i}] = 0$ whenever $ℙ[B _ {i}] = 0$, so restricting the sum to $I _ {+} := \lbrace i \in I : ℙ[B _ {i}] \gt 0\rbrace$ gives $ℙ[A] = \sum _ {i \in I _ {+}} ℙ[A \mid B _ {i}]ℙ[B _ {i}]$. In random-variable terms, writing $ℙ[A] = 𝔼[\mathbb{1} _ {A}]$ and $𝒢 := \sigma(\lbrace B _ {i} : i \in I\rbrace)$ makes Theorem 1.5 the discrete-partition specialization of the Law of Iterated Expectations $𝔼[Y] = 𝔼[𝔼[Y \mid 𝒢]]$ at $Y = \mathbb{1} _ {A}$ (Theorem 4.13; Davidson (1994, Theorem 10.8); companion `hansen_2022_econometrics :: Theorem 2.1`).

**Note.** The section derives the identity just before naming it, starting with the partition of the event into disjoint intersections. Section 1.9 Law of Total Probability. Source passage: Ch_01/Ch_01.md, lines 325-329; proof lines 311-323; manuscript p. 10.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch01.lean#L209-L224)
