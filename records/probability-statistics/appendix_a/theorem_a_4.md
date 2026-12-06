[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Theorem A.4

**Depends on:** Definition A.1, Definition A.5

**Regime.** deterministic; sequence a_i converging to a as i -> infinity

**Delivers.** convergence of Cesaro arithmetic means n^{-1} sum\_{i=1}^n a_i to a as n -> infinity

**Statement.**
**Theorem A.4** **Theorem of Cesaro Means**. If $a _ {i} \rightarrow a$ as $i \rightarrow \infty$ then $n^{-1} \sum _ {i=1}^{n} a _ {i} \rightarrow a$ as $n \rightarrow \infty$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.4): Assume $a \in ℝ$ is finite (`Filter.Tendsto.cesaro` in `Mathlib`; Davidson (1994, Theorem 2.26), though the result also holds in $[-\infty, +\infty]$ when $a = \pm\infty$). *Proof*: Fix ${\epsilon \gt 0}$; since $a _ {i} \to a$, there exists $N \ge 1$ such that $\vert a _ {i} - a\vert \le \epsilon/2$ for all $i \gt N$. Set $M := \sum _ {i=1}^{N} \vert a _ {i} - a\vert \lt \infty$ and choose $N^{\prime} \ge N$ with $M/N^{\prime} \le \epsilon/2$. For all $n \ge N^{\prime}$, splitting the sum at $N$ gives $\vert n^{-1}\sum _ {i=1}^{n} a _ {i} - a\vert$ ${} = \vert n^{-1}\sum _ {i=1}^{n} (a _ {i} - a)\vert$ ${} \le n^{-1}\sum _ {i=1}^{N} \vert a _ {i} - a\vert + n^{-1}\sum _ {i=N+1}^{n} \vert a _ {i} - a\vert$ ${} \le M/n + ((n - N)/n)(\epsilon/2)$ ${} \le \epsilon/2 + \epsilon/2$ ${} = \epsilon$. (This is the uniform-weight $w _ {n i} = 1/n$ specialization of `Theorem A.5`; its converse fails for bounded oscillating sequences such as $a _ {i} = (-1)^{i}$, where $n^{-1}\sum _ {i=1}^{n} a _ {i} \to 0$ while $(a _ {i})$ diverges.)

**Note.** Section A.2 Series. Source passage: Appendix_A/Appendix_A.md, lines 43-43; manuscript p. 373.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L191-L196). Also: [`theorem_A_4_Icc`](../../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L198-L205)
