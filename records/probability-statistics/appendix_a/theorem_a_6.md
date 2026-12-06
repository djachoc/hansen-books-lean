[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Theorem A.6

**Depends on:** Definition A.1, Definition A.5, Definition A.6

**Regime.** deterministic; sequence a_i such that sum\_{i=1}^n i^{-1} a_i converges to a finite limit a as n -> infinity

**Delivers.** convergence n^{-1} sum\_{i=1}^n a_i -> 0 as n -> infinity

**Statement.**
**Theorem A.6** **Kronecker Lemma**. If $\sum _ {i=1}^{n} i^{-1} a _ {i} \rightarrow a\lt\infty$ as $n \rightarrow \infty$ then $n^{-1} \sum _ {i=1}^{n} a _ {i} \rightarrow 0$ as $n \rightarrow \infty$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.6): Here $\text{"}a \lt \infty$\" requires $a \in ℝ$ to be a *finite* real limit ($\vert a\vert \lt \infty$; for $a _ {i} = -i$, $\sum _ {i=1}^{n} i^{-1} a _ {i} = -n \to -\infty$, while $n^{-1}\sum _ {i=1}^{n} a _ {i} = -(n + 1)/2 \not\to 0$), with arbitrary signed real terms $a _ {i} \in ℝ$ (cf. Davidson (1994, Lemma 2.35), which states $x _ {t} \gt 0$ although the Abel summation proof requires no sign restriction on $a _ {i}$). *Proof*: Set $s _ {0} := 0$ and $s _ {i} := \sum _ {j=1}^{i} j^{-1} a _ {j}$ for $i \ge 1$, so $a _ {i} = i(s _ {i} - s _ {i-1})$ and $s _ {n} \to a \in ℝ$. Summation by parts (Abel's transformation) yields $\sum _ {i=1}^{n} a _ {i} = \sum _ {i=1}^{n} i s _ {i} - \sum _ {i=1}^{n} i s _ {i-1} = n s _ {n} + \sum _ {i=1}^{n-1} i s _ {i} - \sum _ {i=1}^{n-1} (i + 1) s _ {i} = n s _ {n} - \sum _ {i=1}^{n-1} s _ {i}$. Dividing by $n$ (for $n \ge 2$) gives $n^{-1}\sum _ {i=1}^{n} a _ {i} = s _ {n} - \frac{n-1}{n}((n - 1)^{-1}\sum _ {i=1}^{n-1} s _ {i}) \to a - 1 \cdot a = 0$ by `Theorem A.4` (Cesàro Means). More generally (Davidson (1994, Lemma 2.35), fundamental to Kolmogorov's Strong Law of Large Numbers), for any positive non-decreasing sequence $0 \lt b _ {1} \le b _ {2} \le \cdots \uparrow \infty$ (positivity and monotonicity to $+\infty$ are essential: if $b _ {i} \equiv 1$, $b _ {n}^{-1}\sum _ {i=1}^{n} a _ {i} \to a \ne 0$ when $a \ne 0$), convergence of $s _ {n} := \sum _ {i=1}^{n} b _ {i}^{-1} a _ {i}$ to $a \in ℝ$ gives $\sum _ {i=1}^{n} a _ {i} = \sum _ {i=1}^{n} b _ {i}(s _ {i} - s _ {i-1}) = b _ {n}s _ {n} - \sum _ {i=1}^{n-1}(b _ {i+1} - b _ {i})s _ {i}$, so $b _ {n}^{-1}\sum _ {i=1}^{n} a _ {i} = s _ {n} - \sum _ {i=1}^{n-1} w _ {ni}s _ {i} \to a - a = 0$ by the asymptotic-sum form of `Theorem A.5` applied to $w _ {ni} := (b _ {i+1} - b _ {i})/b _ {n} \ge 0$ ($1 \le i \le n - 1$, $w _ {n n} := 0$), since $w _ {ni} \to 0$ for each $i$ and $\sum _ {i=1}^{n} \vert w _ {ni}\vert = \sum _ {i=1}^{n} w _ {ni} = (b _ {n} - b _ {1})/b _ {n} \in [0, 1]$ tends to ${1}$.

**Note.** Section A.2 Series. Source passage: Appendix_A/Appendix_A.md, lines 47-47; manuscript p. 373.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L300-L330)
