[Probability and Statistics: records](../README.md) / [`ch01`](README.md)

### Definition 1.1

**Depends on:** Definition (1.2 sample space), Definition (1.2 event)

**Statement.**
**Definition 1.1** For events $A$ and $B$

1. $A$ is a **subset** of $B$, written $A \subset B$, if every element of $A$ is an element of $B$.
2. The event with no outcomes $\varnothing=\lbrace \rbrace$ is called the **null** or **empty set**.
3. The **union** $A \cup B$ is the collection of all outcomes that are in either $A$ **or** $B$ (or both).
4. The **intersection** $A \cap B$ is the collection of elements that are in both $A$ **and** $B$.
5. The **complement** $A^{c}$ of $A$ are all outcomes in $S$ which are not in $A$.
6. The events $A$ and $B$ are **disjoint** if they have no outcomes in common: $A \cap B=\varnothing$.
7. The events $A _ {1}, A _ {2}, \ldots$ are a **partition** of $S$ if they are mutually disjoint and their union is $S$.

**Note (addendum).** Mathematical completion: Four set-theoretic conventions matter for Lean 4 (`Set` in `Mathlib`) formalization (cf. Davidson (1994, Theorem 1.1)): (1) in part 1, $A \subset B$ denotes weak (non-strict) inclusion ($A \subseteq B$, allowing $A = B$), as required in part 4 of Theorem 1.2 and Exercise 1.8; (2) in part 5, the complement $A^{c} = S \setminus A = \lbrace\omega \in S : \omega \notin A\rbrace$ is relative to the ambient sample space $S$, satisfying $(A^{c})^{c} = A$ and De Morgan's laws $(\bigcup _ {i \in I} A _ {i})^{c} = \bigcap _ {i \in I} A _ {i}^{c}$ and $(\bigcap _ {i \in I} A _ {i})^{c} = \bigcup _ {i \in I} A _ {i}^{c}$ (Davidson (1994, Theorem 1.1)); (3) in part 7, \"mutually disjoint\" means pairwise disjoint (`Set.PairwiseDisjoint`: $A _ {i} \cap A _ {j} = \varnothing$ for all $i \ne j$, strictly stronger for $\vert I\vert \ge 3$ than $\bigcap _ {i \in I} A _ {i} = \varnothing$, as $A _ {1} = \lbrace1, 2\rbrace$, $A _ {2} = \lbrace2, 3\rbrace$, $A _ {3} = \lbrace1, 3\rbrace$ have $A _ {1} \cap A _ {2} \cap A _ {3} = \varnothing$ yet no pair is disjoint); and (4) throughout Chapter 1 a partition $\lbrace A _ {i}\rbrace _ {i \in I}$ of $S$ may be indexed either by a finite set $I = \lbrace1, \dots, K\rbrace$ or by $I = ℕ$ with $\bigcup _ {i \in I} A _ {i} = S$.

**Note.** Section 1.2 Outcomes and Events. Source passage: Ch_01/Ch_01.md, lines 36-44; manuscript p. 2.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)
