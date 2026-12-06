[Probability and Statistics: records](../README.md) / [`ch07`](README.md)

### Result (7.2 uniqueness of the limit)

**Depends on:** Definition 7.1

**Regime.** Deterministic sequence with a limit.

**Delivers.** Uniqueness of the limit.

**Statement.**
If a sequence has a limit, that limit is unique (a sequence cannot have two distinct limits).

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of uniqueness of the limit): Suppose a real sequence $(a _ {n}) _ {n \ge 1}$ converges to both $a \in ℝ$ and $b \in ℝ$ under `Definition 7.1` (`tendsto_nhds_unique` in `Mathlib`), and suppose toward a contradiction that $a \ne b$. Set $\delta = \vert a - b\vert / 3 \gt 0$. By `Definition 7.1`, there exist $n _ {1} \lt \infty$ and $n _ {2} \lt \infty$ such that $\vert a _ {n} - a\vert \le \delta$ for all $n \ge n _ {1}$ and $\vert a _ {n} - b\vert \le \delta$ for all $n \ge n _ {2}$. Choosing the integer $n = \max(1, \lceil n _ {1} \rceil, \lceil n _ {2} \rceil) \in ℕ _ {\gt0}$, the triangle inequality yields $\vert a - b\vert \le \vert a - a _ {n}\vert + \vert a _ {n} - b\vert \le 2\delta = \frac{2}{3}\vert a - b\vert \lt \vert a - b\vert$, a contradiction; hence $a = b$.

**Note.** Section 7.2 Asymptotic Limits. Source passage: Ch_07/Ch_07.md, lines 22-22; manuscript p. 149.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch07/ConvergenceAndWeakLaws.lean#L21-L26)
