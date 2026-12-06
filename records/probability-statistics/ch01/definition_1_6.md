[Probability and Statistics: records](../README.md) / [`ch01`](README.md)

### Definition 1.6

**Depends on:** Definition 1.1

**Statement.**
**Definition 1.6** A collection $ℬ$ of sets is called a **sigma field** if it satisfies the following three properties:

1. $\varnothing \in ℬ$.
2. If $A \in ℬ$ then $A^{c} \in ℬ$.
3. If $A _ {1}, A _ {2}, \ldots \in ℬ$ then $\bigcup _ {i=1}^{\infty} A _ {i} \in ℬ$.

**Note (addendum).** Mathematical completion: A sigma field $ℬ$ (`MeasurableSpace` in `Mathlib`; Bass (2024, Definition 2.1)) is defined relative to a fixed ambient sample space $S$, meaning $ℬ \subseteq 𝒫(S)$ and $A^{c} := S \setminus A$ in property 2. Properties 1–3 immediately imply closure under all countable Boolean set operations: (1) $S = \varnothing^{c} \in ℬ$ (by properties 1 and 2); (2) finite unions $\bigcup _ {i=1}^{n} A _ {i} \in ℬ$ (setting $A _ {i} = \varnothing$ for $i \gt n$ in property 3); (3) countable intersections $\bigcap _ {i=1}^{\infty} A _ {i} = (\bigcup _ {i=1}^{\infty} A _ {i}^{c})^{c} \in ℬ$ by De Morgan's law (Davidson (1994, Theorem 1.1)) and properties 2 and 3 (and finite intersections by setting $A _ {i} = S$ for $i \gt n$); (4) set differences $A \setminus B = A \cap B^{c} \in ℬ$ and symmetric differences $A \triangle B := (A \setminus B) \cup (B \setminus A) \in ℬ$; and (5) tail limit events $\limsup _ {n} A _ {n} := \bigcap _ {n=1}^{\infty}\bigcup _ {k=n}^{\infty} A _ {k} \in ℬ$ and $\liminf _ {n} A _ {n} := \bigcup _ {n=1}^{\infty}\bigcap _ {k=n}^{\infty} A _ {k} \in ℬ$. By contrast, a sigma field need not be closed under *uncountable* unions: on $ℝ$, every singleton $\lbrace x\rbrace$ belongs to the Borel sigma field $ℬ(ℝ)$ (Definition 1.7), yet uncountable unions of singletons include Vitali non-Borel sets (Bass (2024, Theorem 4.16)).

**Note.** The book also calls a sigma field a “sigma algebra”. Section 1.14 Sigma Fields. Source passage: Ch_01/Ch_01.md, lines 591-595; manuscript p. 16.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)
