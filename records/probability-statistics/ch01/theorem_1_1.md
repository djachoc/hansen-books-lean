[Probability and Statistics: records](../README.md) / [`ch01`](README.md)

### Theorem 1.1

**Depends on:** Definition 1.1

**Regime.** Deterministic set algebra for an event and a partition of its sample space.

**Delivers.** Disjoint decomposition of an event by the cells of a partition.

**Statement.**
**Theorem 1.1 Partitioning Theorem**. If $\left\lbrace B _ {1}, B _ {2}, \cdots\right\rbrace$ is a partition of $S$, then for any event $A$,

$$
    A=\bigcup _ {i=1}^{\infty}\left(A \cap B _ {i}\right) .
$$

The sets $\left(A \cap B _ {i}\right)$ are mutually disjoint.

**Proof.**
Take an outcome $\omega$ in $A$. Since $\left\lbrace B _ {1}, B _ {2}, \cdots\right\rbrace$ is a partition of $S$ it follows that $\omega \in B _ {i}$ for some $i$. Thus $\omega \in A _ {i} \subset \bigcup _ {i=1}^{\infty} A _ {i}$. This shows that every element in $A$ is an element of $\bigcup _ {i=1}^{\infty} A _ {i}$.

Now take an outcome $\omega$ in $\bigcup _ {i=1}^{\infty} A _ {i}$. Thus $\omega \in A _ {i}=\left(A \cap B _ {i}\right)$ for some $i$. This implies $\omega \in A$. This shows that every element in $\bigcup _ {i=1}^{\infty} A _ {i}$ is an element of $A$.

Set $A _ {i}=\left(A \cap B _ {i}\right)$. For $i \neq j, A _ {i} \cap A _ {j}=\left(A \cap B _ {i}\right) \cap\left(A \cap B _ {j}\right)=A \cap\left(B _ {i} \cap B _ {j}\right)=\varnothing$ since $B _ {i}$ are mutually disjoint. Thus $A _ {i}$ are mutually disjoint.

**Note (addendum).** Mathematical completion: In the first paragraph of the printed proof, read $A _ {i} := A \cap B _ {i}$ (defined explicitly in the second and third paragraphs) and note that $\omega \in A$ implies $\omega \in S = \bigcup _ {i \in I} B _ {i}$ because $A \subseteq S$. Set-theoretically (`Set.inter_iUnion` and `Set.PairwiseDisjoint` in `Mathlib`; Davidson (1994, Theorem 1.1)), distributivity of intersection over arbitrary unions gives $A = A \cap S = A \cap (\bigcup _ {i \in I} B _ {i}) = \bigcup _ {i \in I} (A \cap B _ {i})$ and associativity/commutativity give $(A \cap B _ {i}) \cap (A \cap B _ {j}) = A \cap (B _ {i} \cap B _ {j}) = A \cap \varnothing = \varnothing$ for all $i \ne j$, valid for any finite, countably infinite, or uncountable index set $I$. When $(S, ℬ)$ is a measurable space (Definition 1.6) with $A \in ℬ$ and $\lbrace B _ {i}\rbrace _ {i \in I} \subseteq ℬ$ is a finite or countable measurable partition of $S$, De Morgan's law ensures each cell $A \cap B _ {i} = (A^{c} \cup B _ {i}^{c})^{c}$ belongs to $ℬ$, licensing axiom 3 of Definition 1.2.

**Note.** Section 1.2 Outcomes and Events. Source passage: Ch_01/Ch_01.md, lines 48-54; proof lines 614-618; manuscript p. 2.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch01.lean#L28-L37)
