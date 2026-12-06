[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Definition (4.4 joint probability mass function)

**Depends on:** Definition (4.4 discrete bivariate distribution)

**Statement.**
The **joint probability mass function** is $\pi(x, y)=ℙ[X=x, Y=y]$. At the support points we set $\pi _ {i j}=\pi\left(\tau _ {i}^{x}, \tau _ {j}^{y}\right)$. There is no loss in generality in assuming the support takes a product form if we allow $\pi _ {i j}=0$ for some pairs.

**Note (addendum).** Mathematical completion: A function $\pi : ℝ^{2} \to ℝ$ is the joint probability mass function of a discrete pair $(X, Y)$ (`PMF` in `Mathlib`) if and only if $\pi(x, y) \ge 0$ for all $(x, y) \in ℝ^{2}$, $𝒮 _ {+} = \lbrace(x, y) \in ℝ^{2} : \pi(x, y) \gt 0\rbrace$ is countable, and $\sum _ {(x, y) \in 𝒮 _ {+}} \pi(x, y) = 1$; because all summands are nonnegative, Tonelli's theorem for counting measure (Bass (2024, Example 11.6)) guarantees that the sum is independent of enumeration order and equals $\sum _ {i}\sum _ {j} \pi _ {ij}$ on any countable product grid $𝒳 \times 𝒴 \supseteq 𝒮 _ {+}$.

**Note.** Section 4.4 Probability Mass Function. Source passage: Ch_04/Ch_04.md, lines 78-78; manuscript p. 78.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.
