[Probability and Statistics: records](../README.md) / [`ch01`](README.md)

### Theorem 1.4

**Depends on:** Definition 1.3, Definition 1.4

**Regime.** Independent events A and B with positive marginal probabilities. No moment condition.

**Delivers.** Each conditional probability equals its corresponding marginal probability.

**Statement.**
**Theorem 1.4** If $A$ and $B$ are independent with $ℙ[A]\gt0$ and $ℙ[B]\gt0$, then

$$
    \begin{aligned}
    & ℙ[A \mid B]=ℙ[A] \cr
    & ℙ[B \mid A]=ℙ[B] .
    \end{aligned}
$$

**Proof.**
This discussion implies that two unrelated (independent) events $A$ and $B$ will satisfy the properties $ℙ[A \mid B]=ℙ[A]$ and $ℙ[B \mid A]=ℙ[B]$. In words, the probability that a coin is H is unaffected by the outcome (H or T) of another coin. From the definition of conditional probability this implies $ℙ[A \cap B]=$ $ℙ[A] ℙ[B]$. We use this as the formal definition.

We typically use the simpler label **independent** for brevity. As an immediate consequence of the derivation we obtain the following equivalence.

**Note (addendum).** Mathematical completion: Assume $A, B \in ℬ$ (`ProbabilityTheory.IndepSet` and `ProbabilityTheory.cond` in `Mathlib`; Davidson (1994, Definition 7.1)). In the forward direction, each conditional identity requires positivity only of its own conditioning event: if $ℙ[A \cap B] = ℙ[A]ℙ[B]$ and $ℙ[B] \gt 0$, Definition 1.3 gives $ℙ[A \mid B] = \frac{ℙ[A \cap B]}{ℙ[B]} = \frac{ℙ[A]ℙ[B]}{ℙ[B]} = ℙ[A]$ (valid even when $ℙ[A] = 0$), and symmetrically $ℙ[B \mid A] = ℙ[B]$ requires only $ℙ[A] \gt 0$. Conversely, justifying the \"equivalence\" noted before the theorem, if $ℙ[B] \gt 0$ and $ℙ[A \mid B] = ℙ[A]$, multiplying $\frac{ℙ[A \cap B]}{ℙ[B]} = ℙ[A]$ by $ℙ[B] \gt 0$ recovers $ℙ[A \cap B] = ℙ[A]ℙ[B]$; moreover, when $0 \lt ℙ[B] \lt 1$, independence of $A$ and $B$ is also equivalent to $ℙ[A \mid B] = ℙ[A \mid B^{c}]$, because Theorem 1.5 on the partition $\lbrace B, B^{c}\rbrace$ gives $ℙ[A] = ℙ[A \mid B]ℙ[B] + ℙ[A \mid B^{c}] (1 - ℙ[B])$, so $ℙ[A] - ℙ[A \mid B] = (1 - ℙ[B])(ℙ[A \mid B^{c}] - ℙ[A \mid B])$ vanishes if and only if $ℙ[A \mid B] = ℙ[A \mid B^{c}]$.

**Note.** The discussion before the theorem relates the conditional identities to the product identity by the definition of conditional probability. Section 1.8 Independence. Source passage: Ch_01/Ch_01.md, lines 218-225; proof lines 212-212, 216-216; manuscript p. 8.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch01.lean#L162-L169). Also: [`theorem_1_4_part1`](../../../lean/Hansen_PSE/Ch01.lean#L143-L151), [`theorem_1_4_part2`](../../../lean/Hansen_PSE/Ch01.lean#L153-L160)
