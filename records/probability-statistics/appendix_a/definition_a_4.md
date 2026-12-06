[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Definition A.4

**Depends on:** Definition A.1

**Statement.**
**Definition A.4** $\limsup _ {n \rightarrow \infty} a _ {n}=\lim _ {n \rightarrow \infty} \sup _ {m \geq n} a _ {m}$.

**Note (addendum).** Mathematical completion: Requires $(a _ {n}) _ {n \ge 1}$ to take values in $ℝ$ (or $[-\infty, +\infty]$, `Filter.limsup` in `Mathlib`; Rudin (1976, Definition 3.16)). Set $c _ {n} := \sup _ {m \ge n} a _ {m} \in [-\infty, +\infty]$; because $\lbrace m : m \ge n + 1\rbrace \subset \lbrace m : m \ge n\rbrace$, the sequence $(c _ {n}) _ {n \ge 1}$ is monotonically non-increasing ($c _ {n+1} \le c _ {n}$), so its limit in $[-\infty, +\infty]$ always exists unconditionally and equals $\inf _ {n \ge 1} c _ {n} = \inf _ {n \ge 1} \sup _ {m \ge n} a _ {m}$ (finite whenever $(a _ {n})$ is bounded in $ℝ$, with $\limsup _ {n \to \infty}(-a _ {n}) = -\liminf _ {n \to \infty} a _ {n}$). Since $\inf _ {m \ge n} a _ {m} \le a _ {n} \le \sup _ {m \ge n} a _ {m}$ for every $n \ge 1$, monotonicity of limits yields $\liminf _ {n \to \infty} a _ {n} \le \limsup _ {n \to \infty} a _ {n}$.

**Note.** Section A.1 Limits. Source passage: Appendix_A/Appendix_A.md, lines 13-13; manuscript p. 372.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)
