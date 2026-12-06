[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Theorem A.1

**Depends on:** Definition A.1, Definition A.3, Definition A.4

**Regime.** deterministic; real sequence a_n with limit a

**Delivers.** equality of limit inferior, limit, and limit superior

**Statement.**
**Theorem A.1** If $a _ {n}$ has a limit $a$ then $\liminf _ {n \rightarrow \infty} a _ {n}=\lim _ {n \rightarrow \infty} a _ {n}=\limsup _ {n \rightarrow \infty} a _ {n}$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.1): Let $(a _ {n}) _ {n \ge 1}$ be a real sequence with limit $a \in [-\infty, +\infty]$ (`Filter.Tendsto.liminf_eq` and `Filter.Tendsto.limsup_eq` in `Mathlib`; Rudin (1976, Theorem 3.17)). If $a \in ℝ$ is finite, then for every ${\delta \gt 0}$ there exists $n _ {\delta} \lt \infty$ (`Definition A.1`) such that $a - \delta \le a _ {m} \le a + \delta$ for all $m \ge n _ {\delta}$; taking the infimum and supremum over $m \ge n$ for any $n \ge n _ {\delta}$ gives $a - \delta \le \inf _ {m \ge n} a _ {m} \le \sup _ {m \ge n} a _ {m} \le a + \delta$, so both $\inf _ {m \ge n} a _ {m}$ and $\sup _ {m \ge n} a _ {m}$ converge to $a$ as $n \to \infty$. If $a = +\infty$, for every $M \in ℝ$ there exists $n _ {M}$ such that $a _ {m} \ge M$ for all $m \ge n _ {M}$, whence $\sup _ {m \ge n} a _ {m} \ge \inf _ {m \ge n} a _ {m} \ge M$ for $n \ge n _ {M}$ and both limits equal $+\infty$ (and symmetrically $-\infty$ when $a = -\infty$). Conversely (`tendsto_of_liminf_eq_limsup` in `Mathlib`), if $\liminf _ {n \to \infty} a _ {n} = \limsup _ {n \to \infty} a _ {n} = a \in [-\infty, +\infty]$, the squeeze inequality $\inf _ {m \ge n} a _ {m} \le a _ {n} \le \sup _ {m \ge n} a _ {m}$ forces $\lim _ {n \to \infty} a _ {n} = a$.

**Note.** Section A.1 Limits. Source passage: Appendix_A/Appendix_A.md, lines 15-15; manuscript p. 372.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L23-L29). Also: [`theorem_A_1_real`](../../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L31-L35)
