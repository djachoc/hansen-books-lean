[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Definition A.3

**Depends on:** Definition A.1

**Statement.**
**Definition A.3** $\liminf _ {n \rightarrow \infty} a _ {n}=\lim _ {n \rightarrow \infty} \inf _ {m \geq n} a _ {m}$.

**Note (addendum).** Mathematical completion: Requires $(a _ {n}) _ {n \ge 1}$ to take values in $ℝ$ (or $[-\infty, +\infty]$, `EReal` in `Mathlib`, where $\liminf$ is `Filter.liminf`; $\inf$ is inapplicable to $ℂ$). Set $b _ {n} := \inf _ {m \ge n} a _ {m} \in [-\infty, +\infty]$; because $\lbrace m : m \ge n + 1\rbrace \subset \lbrace m : m \ge n\rbrace$, the sequence $(b _ {n}) _ {n \ge 1}$ is monotonically non-decreasing ($b _ {n} \le b _ {n+1}$), so its limit in the extended real line $[-\infty, +\infty]$ always exists unconditionally and equals $\sup _ {n \ge 1} b _ {n} = \sup _ {n \ge 1} \inf _ {m \ge n} a _ {m}$ (by least-upper-bound completeness of $ℝ$, Rudin (1976, Theorem 1.19), whenever $(b _ {n})$ is finite and bounded above). In particular, $\liminf _ {n \to \infty} a _ {n} \in ℝ$ is finite whenever $(a _ {n})$ is bounded in $ℝ$.

**Note.** Section A.1 Limits. Source passage: Appendix_A/Appendix_A.md, lines 11-11; manuscript p. 372.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)
