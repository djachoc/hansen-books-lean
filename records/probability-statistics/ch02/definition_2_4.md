[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Definition 2.4

**Depends on:** Definition 2.3, Definition (2.3 support points)

**Statement.**
**Definition 2.4** The **probability mass function** of a random variable is $\pi(x)=ℙ[X=x]$, the probability that $X$ equals the value $x$. When evaluated at the support points $\tau _ {j}$ we write $\pi _ {j}=\pi\left(\tau _ {j}\right)$.

**Note (addendum).** Mathematical completion: Because singletons $\lbrace x\rbrace = \bigcap _ {n=1}^{\infty}(x - 1/n, x]$ are Borel sets, $\lbrace X = x\rbrace \in ℬ$ and $\pi(x) \in [0, 1]$ is well-defined for every random variable $X$ and every $x \in ℝ$ (equaling the CDF jump $F(x) - F(x-)$ by Davidson (1994, Section 8.2), and vanishing identically for continuous $X$). Moreover, $X$ is discrete (Definition 2.3) with distinct support points $\lbrace\tau _ {j}\rbrace _ {j \in J}$ ($J$ finite or countably infinite) if and only if $\pi _ {j} \gt 0$ for all $j \in J$, $\pi(x) = 0$ for $x \notin \lbrace\tau _ {j}\rbrace _ {j \in J}$, and $\sum _ {j \in J} \pi _ {j} = 1$ by Axiom 3 of Definition 1.2 applied to the pairwise disjoint events $\lbrace X = \tau _ {j}\rbrace$ (`PMF` in Mathlib; see Bass (2024, Example 3.3)).

**Note.** Section 2.3 Discrete Random Variables. Source passage: Ch_02/Ch_02.md, lines 45-45; manuscript p. 23.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)
