[Probability and Statistics: records](../README.md) / [`ch13`](README.md)

### Definition 13.7

**Depends on:** Definition (13.4 Type I and Type II errors), Definition 13.5, Definition 13.2

**Statement.**
**Definition 13.7** The **power** of a hypothesis test is the complement of the probability of a Type II error

$$
    1-ℙ\left[\text { Accept } ℍ _ {0} \mid ℍ _ {1}\right]=ℙ\left[\text { Reject } ℍ _ {0} \mid F\right]=\pi(F)
$$

for $F$ in $ℍ _ {1}$.

**Note (addendum).** Mathematical completion: In the display $1 - ℙ[\text{Accept } ℍ _ {0} \mid ℍ _ {1}] = ℙ[\text{Reject } ℍ _ {0} \mid F] = \pi(F)$, when $ℍ _ {1}$ is composite (`Definition 13.4`) there is no single scalar probability $ℙ[\text{Accept } ℍ _ {0} \mid ℍ _ {1}]$; rather, for each individual alternative law $F \in ℱ _ {1} := \lbrace F \in ℱ : ℍ _ {1} \text{ holds}\rbrace$, because $(S _ {0}, S _ {1})$ partitions $𝒳^{n}$ (or $\psi + (1 - \psi) \equiv 1$ for a randomized test $\psi$), the Type II error probability at $F$ is $\beta(F) := 𝔼 _ {P _ {F}^{\otimes n}}[1 - \psi] = 1 - \pi(F)$, and the power $1 - \beta(F) = \pi(F)$ is the restriction of $\pi$ to $ℱ _ {1}$.

**Note.** Section 13.4 Type I and II Error. Source passage: Ch_13/Ch_13.md, lines 135-141; manuscript p. 277.
