[Probability and Statistics: records](../README.md) / [`ch13`](README.md)

### Definition 13.5

**Depends on:** Definition (13.3 test statistic and critical value), Definition (13.3 acceptance and rejection regions)

**Statement.**
**Definition 13.5** The **power function** of a hypothesis test is the probability of rejection

$$
    \pi(F)=ℙ\left[\mathop{\mathrm{Reject}}\nolimits ℍ _ {0} \mid F\right]=ℙ[T \in C \mid F] .
$$

**Note (addendum).** Mathematical completion: In frequentist notation, $ℙ[\text{Reject } ℍ _ {0} \mid F] = ℙ[T \in C \mid F]$ is not a conditional probability given a random event $F$, but evaluation under the $n$-fold product probability measure $P _ {F}^{\otimes n}$ indexed by $F \in ℱ$, i.e., $\pi(F) := P _ {F}^{\otimes n}(T^{-1}(C)) = 𝔼 _ {P _ {F}^{\otimes n}}[\psi(X _ {1}, \dots, X _ {n})] \in [0, 1]$ for a measurable test $\psi : 𝒳^{n} \to [0, 1]$. When $ℱ = \lbrace F _ {\theta} : \theta \in \Theta\rbrace$ is an identifiable parametric model (`Definition 10.2`), the power function is equivalently written on the parameter space as $\pi(\theta) := \pi(F _ {\theta})$.

**Note.** Section 13.4 Type I and II Error. Source passage: Ch_13/Ch_13.md, lines 122-125; manuscript p. 277.
