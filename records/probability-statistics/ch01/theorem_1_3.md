[Probability and Statistics: records](../README.md) / [`ch01`](README.md)

### Theorem 1.3

**Depends on:** Definition (1.2 sample space), Definition 1.2

**Regime.** Finite experiment with N equally likely outcomes. No moment condition.

**Delivers.** Probability 1/N for each outcome.

**Statement.**
**Theorem 1.3 Principle of Equally-Likely Outcomes**: If an experiment has $N$ outcomes $a _ {1}, \ldots, a _ {N}$ which are symmetric in the sense that each outcome is equally likely, then $ℙ\left[a _ {i}\right]=\frac{1}{N}$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 1.3): Assume the sample space $S = \lbrace a _ {1}, \dots, a _ {N}\rbrace$ is finite and nonempty ($1 \le N \lt \infty$) with $N$ distinct outcomes ($a _ {i} \ne a _ {j}$ for $i \ne j$), each singleton $\lbrace a _ {i}\rbrace$ belongs to $ℬ$ (with $ℙ[a _ {i}]$ abbreviating $ℙ[\lbrace a _ {i}\rbrace]$), and $ℙ[\lbrace a _ {1}\rbrace] = \cdots = ℙ[\lbrace a _ {N}\rbrace] =: p$ (cf. Bass (2024, Example 3.3)). Because $a _ {1}, \dots, a _ {N}$ are distinct, the singletons $\lbrace a _ {1}\rbrace, \dots, \lbrace a _ {N}\rbrace$ are pairwise disjoint ($\lbrace a _ {i}\rbrace \cap \lbrace a _ {j}\rbrace = \varnothing$ for $i \ne j$) and partition $S = \bigcup _ {i=1}^{N} \lbrace a _ {i}\rbrace$. By axiom 2 of Definition 1.2 and finite additivity (from axiom 3 of Definition 1.2 and part 2 of Theorem 1.2, setting $A _ {j} = \varnothing$ for $j \gt N$), $1 = ℙ[S] = \sum _ {i=1}^{N} ℙ[\lbrace a _ {i}\rbrace] = Np$; dividing by $N \ge 1$ yields $ℙ[\lbrace a _ {i}\rbrace] = p = 1/N$ for every $i \in \lbrace1, \dots, N\rbrace$. Decomposing any subset $A \subseteq S$ into $\vert A\vert$ pairwise disjoint singletons gives the finite uniform probability measure $ℙ[A] = \vert A\vert/N = \vert A\vert/\vert S\vert$ on $𝒫(S)$ (`Finset.card` ratio in `Mathlib`). By contrast, no countably additive equally-likely law exists on a countably infinite sample space $S = \lbrace a _ {1}, a _ {2}, \dots\rbrace$ since $\sum _ {i=1}^{\infty} p = 0$ if $p = 0$ and $+\infty$ if $p \gt 0$ (never ${1}$), whereas on uncountable bounded intervals such as $[0, 1]$ symmetry is modeled via Lebesgue measure (Davidson (1994, Example 7.3)), where every singleton has $ℙ[\lbrace x\rbrace] = 0$.

**Note.** The sentence immediately before the theorem attributes the conclusion to the axioms. Section 1.5 Equally-Likely Outcomes. Source passage: Ch_01/Ch_01.md, lines 129-129; manuscript p. 5.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch01.lean#L116-L139)
