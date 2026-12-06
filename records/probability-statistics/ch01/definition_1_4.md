[Probability and Statistics: records](../README.md) / [`ch01`](README.md)

### Definition 1.4

**Depends on:** Definition 1.1, Definition 1.2

**Statement.**
**Definition 1.4** The events $A$ and $B$ are **statistically independent** if $ℙ[A \cap B]=ℙ[A] ℙ[B]$.

**Note (addendum).** Mathematical completion: Requires $A, B \in ℬ$ (`ProbabilityTheory.IndepSet` in `Mathlib`). Unlike Definition 1.3, the multiplicative criterion $ℙ[A \cap B] = ℙ[A]ℙ[B]$ is symmetric in $(A, B)$ and well-defined without division even when $ℙ[A] = 0$ or $ℙ[B] = 0$; in particular, an event $A \in ℬ$ is independent of every $B \in ℬ$ (equivalently, independent of itself: $ℙ[A] = ℙ[A \cap A] = ℙ[A]^{2}$) if and only if $ℙ[A] \in \lbrace0, 1\rbrace$ (`Definition (1.4 trivial event)`). Moreover, if $A$ and $B$ are independent, then $(A, B^{c})$, $(A^{c}, B)$, and $(A^{c}, B^{c})$ are all independent (Bass (2024, Proposition 21.7); Davidson (1994, Theorem 7.5)): decomposing $A = (A \cap B) \sqcup (A \cap B^{c})$ via Theorem 1.1 and applying finite additivity and part 1 of Theorem 1.2 gives $ℙ[A \cap B^{c}] = ℙ[A] - ℙ[A \cap B] = ℙ[A] - ℙ[A]ℙ[B] = ℙ[A] (1 - ℙ[B]) = ℙ[A]ℙ[B^{c}]$, and applying this implication twice more to $(B, A)$ and $(A^{c}, B)$ yields independence of $(A^{c}, B)$ and $(A^{c}, B^{c})$, which is equivalent to independence of the generated sigma fields $\sigma(\lbrace A\rbrace) = \lbrace\varnothing, A, A^{c}, S\rbrace$ and $\sigma(\lbrace B\rbrace) = \lbrace\varnothing, B, B^{c}, S\rbrace$ (`ProbabilityTheory.Indep` in `Mathlib`).

**Note.** Section 1.8 Independence. Source passage: Ch_01/Ch_01.md, lines 214-214; manuscript p. 7.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)
