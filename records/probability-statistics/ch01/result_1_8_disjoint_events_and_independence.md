[Probability and Statistics: records](../README.md) / [`ch01`](README.md)

### Result (1.8 disjoint events and independence)

**Depends on:** Definition 1.1, Definition 1.4, Theorem 1.2

**Regime.** Disjoint events in a common probability space. The passage asserts a nonzero product of their probabilities. No moment condition.

**Delivers.** Incompatibility of disjointness and independence when both marginal probabilities are positive.

**Statement.**
Naïvely, one might think that independence relates to disjoint events, but the converse if true. If $A$ and $B$ are disjoint then they cannot be independent.

**Proof.**
That is, disjointness means $A \cap B=\varnothing$, and by part 2 of Theorem 1.2

$$
    ℙ[A \cap B]=ℙ[\varnothing]=0 \neq ℙ[A] ℙ[B]
$$

and the right-side is non-zero under the definition of independence.

**Note (addendum).** The passage says that disjoint events “cannot be independent” because the product $ℙ[A] ℙ[B]$ “is non-zero under the definition of independence”. Definition 1.4 does not require positive probabilities: if $ℙ[A]=0$ or $ℙ[B]=0$ then $ℙ[A \cap B]=0=ℙ[A] ℙ[B]$, and the disjoint events are independent (for example $A=\varnothing$). The claim holds when $ℙ[A]\gt0$ and $ℙ[B]\gt0$.

**Note (addendum).** Mathematical completion: Complementing the addendum on the missing positivity hypotheses $ℙ[A] \gt 0$ and $ℙ[B] \gt 0$, let $(S, ℬ, ℙ)$ be a probability space and let $A, B \in ℬ$ be disjoint (`Disjoint` and `ProbabilityTheory.IndepSet` in `Mathlib`; Definition 1.1 and Definition 1.4). Because $A \cap B = \varnothing$, part 2 of Theorem 1.2 gives $ℙ[A \cap B] = ℙ[\varnothing] = 0$. Therefore $A$ and $B$ are independent ($ℙ[A \cap B] = ℙ[A]ℙ[B]$) if and only if $ℙ[A]ℙ[B] = 0$; since $ℝ$ has no zero divisors, this holds if and only if $ℙ[A] = 0$ or $ℙ[B] = 0$. Equivalently, whenever $A, B \in ℬ$ satisfy $ℙ[A] \gt 0$ and $ℙ[B] \gt 0$, disjointness $A \cap B = \varnothing$ implies $ℙ[A \cap B] = 0 \lt ℙ[A]ℙ[B]$ (and $ℙ[A \mid B] = 0 \lt ℙ[A]$ under Definition 1.3), so $A$ and $B$ are strictly negatively dependent and cannot be independent.

**Note.** The rest of the same paragraph compares the intersection probability with the product of the marginal probabilities. Section 1.8 Independence. Source passage: Ch_01/Ch_01.md, lines 265-265; proof lines 266-272; manuscript p. 9.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch01.lean#L171-L180). Also: [`result_1_8_disjoint_events_independence_iff`](../../../lean/Hansen_PSE/Ch01.lean#L182-L190)
