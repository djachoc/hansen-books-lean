[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Theorem A.5

**Depends on:** Definition A.1, Definition A.5

**Regime.** deterministic; triangular weights w\_{ni} with w\_{ni} -> 0 for each i, unit row sums, and bounded absolute row sums; sequence a_n -> a

**Delivers.** convergence of weighted averages sum\_{i=1}^n w\_{ni} a_i to a as n -> infinity

**Statement.**
**Theorem A.5** **Toeplitz Lemma**. Suppose $w _ {n i}$ satisfies $w _ {n i} \rightarrow 0$ as $n \rightarrow \infty$ for all $i, \sum _ {i=1}^{n} w _ {n i}=1$, and $\sum _ {i=1}^{n}\left\vert w _ {n i}\right\vert\lt\infty$. If $a _ {n} \rightarrow a$ then $\sum _ {i=1}^{n} w _ {n i} a _ {i} \rightarrow a$ as $n \rightarrow \infty$.

**Proof.** Not proved in source.

**Note (addendum).** The third weight condition prints $\text{'}\sum _ {i=1}^{n} \vert w _ {ni}\vert \lt \infty$', which holds automatically for every fixed finite $n$ and does not suffice for the conclusion (for instance, $w _ {n,n-1} = -n$, $w _ {n,n} = n+1$, $w _ {n,i} = 0$ for $i \leq n-2$, and $a _ n = (-1)^n n^{-1/2} \rightarrow 0$). The Toeplitz Lemma requires the absolute row sums $\sum _ {i=1}^{n} \vert w _ {ni}\vert$ to be bounded uniformly in $n$.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.5): Because $\sum _ {i=1}^{n} \vert w _ {ni}\vert \lt \infty$ holds trivially for every fixed finite $n$, the third hypothesis must be read as the *uniform* row-sum bound $C := \sup _ {n \ge 1} \sum _ {i=1}^{n} \vert w _ {ni}\vert \lt \infty$ (see addendum; cf. Davidson (1994, Lemma 2.34), where row normalization also relaxes from $\sum _ {i=1}^{n} w _ {ni} = 1$ to $\lim _ {n \to \infty} \sum _ {i=1}^{n} w _ {ni} = 1$), and assume $a _ {n} \to a \in ℝ$ finite. *Proof*: Write $\sum _ {i=1}^{n} w _ {ni} a _ {i} - a = \sum _ {i=1}^{n} w _ {ni}(a _ {i} - a) + a(\sum _ {i=1}^{n} w _ {ni} - 1)$, where the second term vanishes identically when $\sum _ {i=1}^{n} w _ {ni} = 1$ (and tends to ${0}$ whenever $\sum _ {i=1}^{n} w _ {ni} \to 1$). Given ${\epsilon \gt 0}$, choose $N \ge 1$ such that $\vert a _ {i} - a\vert \le \epsilon / (2(C + 1))$ for all $i \gt N$, set $B := \max _ {1 \le i \le N} \vert a _ {i} - a\vert \ge 0$, and use $\lim _ {n \to \infty} w _ {ni} = 0$ ($1 \le i \le N$) to choose $N^{\prime} \ge N$ such that $\vert w _ {ni}\vert \le \epsilon / (2N(B + 1))$ for all $n \ge N^{\prime}$ and $1 \le i \le N$. Then for all $n \ge N^{\prime}$, $\vert\sum _ {i=1}^{n} w _ {ni}(a _ {i} - a)\vert \le \sum _ {i=1}^{N} \vert w _ {ni}\vert\thinspace\vert a _ {i} - a\vert + \sum _ {i=N+1}^{n} \vert w _ {ni}\vert\thinspace\vert a _ {i} - a\vert \le N \cdot \frac{\epsilon B}{2N(B + 1)} + \frac{\epsilon}{2(C + 1)} \sum _ {i=N+1}^{n} \vert w _ {ni}\vert \lt \frac{\epsilon}{2} + \frac{\epsilon C}{2(C + 1)} \lt \epsilon$.

**Note.** Section A.2 Series. Source passage: Appendix_A/Appendix_A.md, lines 45-45; manuscript p. 373.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L273-L285). Also: [`theorem_A_5_eventually`](../../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L207-L271)
