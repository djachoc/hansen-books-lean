[Probability and Statistics: records](../README.md) / [`ch01`](README.md)

### Theorem 1.7

**Depends on:** none

**Regime.** Deterministic counting for K separate tasks with the stated number of ways to perform each.

**Delivers.** Product of the task counts.

**Statement.**
**Theorem 1.7 Counting Rule**. If a job consists of $K$ separate tasks, the $k^{t h}$ of which can be done in $n _ {k}$ ways, then the entire job can be done in $n _ {1} n _ {2} \cdots n _ {K}$ ways.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 1.7): Assume integers $K \ge 1$ and $n _ {k} \ge 0$ ($1 \le k \le K$; at $K = 0$, the empty job has $\prod _ {k=1}^{0} n _ {k} = 1$ way). In Lean 4 (`Fintype.card_sigma` and `Fintype.card_pi` in `Mathlib`), \"separate tasks\" requires that for every admissible prefix $(x _ {1}, \dots, x _ {k-1})$ of choices in tasks $1, \dots, k - 1$, the finite set $T _ {k}(x _ {1}, \dots, x _ {k-1})$ of admissible ways to perform task $k$ has *constant* cardinality $\vert T _ {k}(x _ {1}, \dots, x _ {k-1})\vert = n _ {k}$ independent of $(x _ {1}, \dots, x _ {k-1})$ (note that the set $T _ {k}$ itself may depend on prior choices, as in Theorem 1.8 and Theorem 1.9, whereas if $\vert T _ {2}(x _ {1})\vert$ varies with $x _ {1}$ then $\vert J _ {2}\vert = \sum _ {x _ {1} \in T _ {1}} \vert T _ {2}(x _ {1})\vert$ is not a single product), and that distinct $K$-tuples $(x _ {1}, \dots, x _ {K})$ represent distinct ways to complete the job. We prove $\vert J _ {K}\vert = n _ {1}n _ {2}\cdots n _ {K}$ for $J _ {K} := \lbrace(x _ {1}, \dots, x _ {K}) : x _ {k} \in T _ {k}(x _ {1}, \dots, x _ {k-1}) \text{ for } 1 \le k \le K\rbrace$ by induction on $K \ge 1$: for $K = 1$, $\vert J _ {1}\vert = \vert T _ {1}\vert = n _ {1}$; assuming $\vert J _ {K-1}\vert = \prod _ {k=1}^{K-1} n _ {k}$ for some $K \ge 2$, the projection $(x _ {1}, \dots, x _ {K}) \mapsto (x _ {1}, \dots, x _ {K-1})$ decomposes $J _ {K} = \bigsqcup _ {𝒙 \in J _ {K-1}} (\lbrace 𝒙\rbrace \times T _ {K}(𝒙))$ into $\vert J _ {K-1}\vert$ pairwise disjoint fibers, each in bijection with $T _ {K}(𝒙)$ via $(𝒙, y) \mapsto y$ of cardinality $n _ {K}$, so $\vert J _ {K}\vert = \sum _ {𝒙 \in J _ {K-1}} \vert T _ {K}(𝒙)\vert = \vert J _ {K-1}\vert\thinspace n _ {K} = n _ {1}n _ {2}\cdots n _ {K}$.

**Note.** Section 1.11 Permutations and Combinations. Source passage: Ch_01/Ch_01.md, lines 408-408; manuscript p. 11.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch01.lean#L245-L250)
