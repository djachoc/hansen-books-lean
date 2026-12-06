[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Theorem A.3

**Depends on:** Definition A.1, Definition A.5, Definition A.6, Definition A.7, Definition A.17

**Regime.** deterministic; series S_n with non-negative terms satisfying the Comparison, Ratio, or Integral Test condition

**Delivers.** absolute convergence of the series S_n

**Statement.**
**Theorem A.3** **Tests for Convergence**. The series $S _ {n}$ is absolutely convergent if any of the following hold:

1. **Comparison Test**. If $0 \leq a _ {i} \leq b _ {i}$ and $\sum _ {i=1}^{n} b _ {i}$ converges.
2. **Ratio Test**. If $a _ {i} \geq 0$ and $\lim _ {n \rightarrow \infty} \frac{a _ {n+1}}{a _ {n}}\lt1$.
3. **Integral Test**. If $a _ {i}=f(i)\gt0$ where $f(x)$ is monotonically decreasing and $\int _ {1}^{\infty} f(x) d x\lt\infty$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.3): In all three tests $a _ {i} \ge 0$, so $\vert a _ {i}\vert = a _ {i}$ and absolute convergence (`Definition A.7`) coincides with ordinary convergence (`Definition A.6`); for general signed or complex terms $a _ {i}$, applying items 1–3 to $\vert a _ {i}\vert$ yields absolute convergence of $\sum _ {i=1}^{n} a _ {i}$ (and in every test it suffices that the hypotheses hold eventually, for all $i \ge N _ {0}$). *Proofs*: (1) *Comparison Test* (`Summable.of_nonneg_of_le` in `Mathlib`; Rudin (1976, Theorem 3.25)): Since $0 \le a _ {i} \le b _ {i}$, $(S _ {n})$ and $B _ {n} := \sum _ {i=1}^{n} b _ {i}$ are non-decreasing with $S _ {n} \le B _ {n} \le \lim _ {m \to \infty} B _ {m} =: B \lt \infty$; being monotonically non-decreasing and bounded above in $ℝ$, $(S _ {n})$ converges to $\sup _ {n \ge 1} S _ {n} \le B$ (Rudin (1976, Theorem 3.14)). (2) *Ratio Test* (`summable_of_ratio_test_tendsto_lt_one` in `Mathlib`; Rudin (1976, Theorem 3.34)): Requires $a _ {n} \gt 0$ eventually so $a _ {n+1}/a _ {n}$ is defined (and weakens to $\limsup _ {n \to \infty} (a _ {n+1}/a _ {n}) = L \lt 1$). Choose $r \in (\max(L, 0), 1)$ and $N \ge 1$ such that $a _ {n+1}/a _ {n} \le r$ for all $n \ge N$; by induction $0 \lt a _ {n} \le a _ {N} r^{n-N}$ for $n \ge N$, and since $\sum _ {n=N}^{M} a _ {N} r^{n-N} = a _ {N}(1 - r^{M-N+1})/(1 - r) \to a _ {N}/(1 - r) \lt \infty$ as $M \to \infty$, item 1 yields convergence. (3) *Integral Test* (`AntitoneOn.sum_le_integral` and `summable_of_sum_range_le` in `Mathlib`): Requires $f : [1, \infty) \to [0, \infty)$ to be monotonically non-increasing (which ensures Riemann integrability on every $[1, n]$; Bass (2024, Proposition 1.6) and Bass (2024, Theorem 9.1)) with finite improper integral $\int _ {1}^{\infty} f(x)\thinspace dx := \lim _ {R \to \infty} \int _ {1}^{R} f(x)\thinspace dx \lt \infty$. For each integer $i \ge 2$ and $x \in [i - 1, i]$, monotonicity gives $a _ {i} = f(i) \le f(x)$, so $a _ {i} \le \int _ {i-1}^{i} f(x)\thinspace dx$; summing over $i = 2, \dots, n$ yields $S _ {n} \le f(1) + \int _ {1}^{n} f(x)\thinspace dx \le f(1) + \int _ {1}^{\infty} f(x)\thinspace dx \lt \infty$, and monotonicity of $(S _ {n})$ yields convergence.

**Note.** Section A.2 Series. Source passage: Appendix_A/Appendix_A.md, lines 37-41; manuscript p. 372-373.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L160-L171). Also: [`theorem_A_3_part1`](../../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L76-L82), [`theorem_A_3_part2`](../../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L84-L94), [`theorem_A_3_part3`](../../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L96-L126), [`theorem_A_3_part3_nonneg`](../../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L128-L158)
