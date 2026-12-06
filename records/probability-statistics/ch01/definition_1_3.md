[Probability and Statistics: records](../README.md) / [`ch01`](README.md)

### Definition 1.3

**Depends on:** Definition 1.1, Definition 1.2

**Statement.**
**Definition 1.3** If $ℙ[B]\gt0$ the **conditional probability** of $A$ given $B$ is

$$
    ℙ[A \mid B]=\frac{ℙ[A \cap B]}{ℙ[B]} .
$$

**Note (addendum).** Mathematical completion: Requires $A, B \in ℬ$ (so $A \cap B \in ℬ$) and strictly positive conditioning probability $ℙ[B] \gt 0$ (`ProbabilityTheory.cond` in `Mathlib`; note that in `Mathlib`, division by zero assigns a totalized junk value when $ℙ[B] = 0$, whereas mathematically elementary conditional probability $ℙ[A \mid B]$ is undefined when $ℙ[B] = 0$, and conditioning on probability-zero level sets $\lbrace X = x\rbrace$ of continuous random variables requires conditional densities or Radon–Nikodym conditional expectations in `Definition 4.9` and `Definition (4.15 conditional expectation as a random variable)`). Whenever $B \in ℬ$ satisfies $ℙ[B] \gt 0$, the set function $A \mapsto ℙ _ {B}[A] := ℙ[A \mid B] = ℙ[A \cap B]/ℙ[B]$ is itself a Kolmogorov probability measure on $(S, ℬ)$ satisfying Definition 1.2 (Davidson (1994, Definition 7.1)): (1) $ℙ _ {B}[A] \ge 0$ since $ℙ[A \cap B] \ge 0$ and $ℙ[B] \gt 0$; (2) $ℙ _ {B}[S] = ℙ[B]/ℙ[B] = 1$ (and $ℙ _ {B}[B] = 1$, $ℙ _ {B}[B^{c}] = 0$); and (3) for pairwise disjoint $A _ {1}, A _ {2}, \dots \in ℬ$, the intersections $(A _ {j} \cap B) _ {j=1}^{\infty}$ are pairwise disjoint in $ℬ$ with $(\bigcup _ {j=1}^{\infty} A _ {j}) \cap B = \bigcup _ {j=1}^{\infty} (A _ {j} \cap B)$ (Theorem 1.1), so $ℙ _ {B}[\bigcup _ {j=1}^{\infty} A _ {j}] = ℙ[B]^{-1}\sum _ {j=1}^{\infty} ℙ[A _ {j} \cap B] = \sum _ {j=1}^{\infty} ℙ _ {B}[A _ {j}]$. Consequently all properties in Theorem 1.2 hold conditionally given $B$ (including $ℙ[A^{c} \mid B] = 1 - ℙ[A \mid B]$), and iterating $ℙ[E \cap F] = ℙ[E \mid F]ℙ[F]$ by induction on $m \ge 2$ yields the **general multiplication (chain) rule**: for any $A _ {1}, \dots, A _ {m} \in ℬ$ with $ℙ[\bigcap _ {j=1}^{m-1} A _ {j}] \gt 0$ (which by part 4 of Theorem 1.2 implies $ℙ[\bigcap _ {j=1}^{k-1} A _ {j}] \ge ℙ[\bigcap _ {j=1}^{m-1} A _ {j}] \gt 0$ for every $2 \le k \le m$), $ℙ[\bigcap _ {k=1}^{m} A _ {k}] = ℙ[A _ {1}]\prod _ {k=2}^{m} ℙ[A _ {k} \mid \bigcap _ {j=1}^{k-1} A _ {j}]$.

**Note.** Section 1.7 Conditional Probability. Source passage: Ch_01/Ch_01.md, lines 170-174; manuscript p. 6.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)
