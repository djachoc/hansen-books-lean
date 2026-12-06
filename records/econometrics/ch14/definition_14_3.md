[Econometrics: records](../README.md) / [`ch14`](README.md)

### Definition 14.3

**Depends on:** Definition (14.6 infinite-order moving average transformation)

**Statement.**
**Definition 14.3** The infinite series (14.3) **converges almost surely** if $\sum _ {j=0}^{N} a _ {j} Y _ {t-j}$ has a finite limit as $N \rightarrow \infty$ with probability one. In this case we describe $X _ {t}$ as **convergent**.

**Referenced equations:**

$$
    X _ {t}=\sum _ {j=0}^{\infty} a _ {j} Y _ {t-j} . \qquad (14.3)
$$

**Note (addendum).** Mathematical completion: By completeness of $ℝ$ (`hansen_2022_probabilitystatistics :: Theorem A.2`), the sequence of partial sums $S _ N = \sum _ {j=0}^N b _ j$ converges to a finite real limit $S \in ℝ$ if and only if $(S _ N) _ {N \ge 0}$ is Cauchy: $\forall \epsilon \gt 0,\thinspace \exists M \in ℕ _ 0$ such that $\forall N \gt m \ge M$, $\vert S _ N - S _ m\vert = \vert\sum _ {j=m+1}^N b _ j\vert \lt \epsilon$. Absolute summability $\sum _ {j=0}^\infty \vert b _ j\vert \lt \infty$ implies convergence of $S _ N$ because $\vert\sum _ {j=m+1}^N b _ j\vert \le \sum _ {j=m+1}^N \vert b _ j\vert \to 0$ as $m, N \to \infty$ (`hansen_2022_probabilitystatistics :: Theorem A.3`), and also guarantees invariance of the sum under arbitrary index rearrangements.

**Note.** Section 14.6 Convergent Series. Source passage: Ch_14/Ch_14.md, lines 180-180; manuscript p. 450.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
