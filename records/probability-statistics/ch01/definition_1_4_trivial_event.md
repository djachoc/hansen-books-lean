[Probability and Statistics: records](../README.md) / [`ch01`](README.md)

### Definition (1.4 trivial event)

**Depends on:** Definition 1.2

**Statement.**
A further comment related to Part 2 is that any event which occurs with probability zero or one is called **trivial**. Such events are essentially non-random.

**Note (addendum).** Mathematical completion: An event $A \in ℬ$ with $ℙ[A] = 0$ is called a **null** (probability-zero) event and an event with $ℙ[A] = 1$ (equivalently $ℙ[A^{c}] = 0$ by part 1 of Theorem 1.2) is called **almost sure** (see `Definition (7.13 almost sure event)`). Note that $ℙ[A] = 0$ is strictly weaker than $A = \varnothing$: under the continuous uniform Lebesgue law on $[0, 1]$ (Davidson (1994, Example 7.3)), every singleton $\lbrace x\rbrace$ is nonempty yet satisfies $ℙ[\lbrace x\rbrace] = 0$ (Davidson (1994, Theorem 3.15)). By countable Boole subadditivity and De Morgan's law (Davidson (1994, Theorem 3.6)), probability-zero events are closed under countable unions ($ℙ[A _ {j}] = 0 \text{ for all } j \ge 1 \implies ℙ[\bigcup _ {j=1}^{\infty} A _ {j}] = 0$) and probability-one events are closed under countable intersections ($ℙ[E _ {j}] = 1 \text{ for all } j \ge 1 \implies ℙ[\bigcap _ {j=1}^{\infty} E _ {j}] = 1$), and an event $A \in ℬ$ is trivial ($ℙ[A] \in \lbrace0, 1\rbrace$) if and only if it is independent of itself under Definition 1.4 ($ℙ[A] = ℙ[A \cap A] = ℙ[A]^{2}$).

**Note.** Section 1.4 Properties of the Probability Function. Source passage: Ch_01/Ch_01.md, lines 120-120; manuscript p. 5.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)
