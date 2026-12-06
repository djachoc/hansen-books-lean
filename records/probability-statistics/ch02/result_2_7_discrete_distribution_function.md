[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Result (2.7 discrete distribution function)

**Depends on:** Definition 2.4, Definition 2.7

**Regime.** Discrete X with ordered support points and probability masses.

**Delivers.** A step CDF with jumps equal to the point masses.

**Statement.**
For a discrete random variable with support points $\tau _ {j}$, the CDF at the support points equals the cumulative sum of the probabilities less than $j$.

$$
    F\left(\tau _ {j}\right)=\sum _ {k=1}^{j} \pi\left(\tau _ {k}\right) .
$$

The CDF is constant between the support points. Therefore the CDF of a discrete random variable is a step function with jumps at each support point of magnitude $\pi\left(\tau _ {j}\right)$.

**Proof.** Not proved in source.

**Note (printed slip).** The sentence says that the CDF at a support point equals the cumulative sum of the probabilities “less than j”. The display sums k = 1, …, j, so the mass at the j-th support point is included: read “up to and including j”.

**Note (addendum).** Mathematical completion (omitted proof of discrete CDF formula and support-ordering hypothesis): For a general discrete random variable $X$ with countable support $𝒳$ ($ℙ[X \in 𝒳] = 1$), decomposing $\lbrace X \le x\rbrace = (\bigsqcup _ {\tau \in 𝒳 : \tau \le x}\lbrace X = \tau\rbrace) \sqcup (\lbrace X \le x\rbrace \cap \lbrace X \notin 𝒳\rbrace)$ and applying Axiom 3 of Definition 1.2 (since $ℙ[X \notin 𝒳] = 0$) gives $F(x) = \sum _ {\tau \in 𝒳 : \tau \le x}\pi(\tau)$ for all $x \in ℝ$ (see Bass (2024, Example 4.4) and Davidson (1994, Theorem 8.3)); moreover, for $x _ {n} \uparrow x$ ($x _ {n} \lt x$), $\lbrace x _ {n} \lt X \le x\rbrace \downarrow \lbrace X = x\rbrace$ yields the jump formula $F(x) - F(x-) = ℙ[X = x] = \pi(x)$ by continuity of probability from above. However, the displayed formula $F(\tau _ {j}) = \sum _ {k=1}^{j}\pi(\tau _ {k})$ and constancy between support points require the additional hypothesis that $𝒳$ can be indexed in strictly increasing order $\tau _ {1} \lt \tau _ {2} \lt \cdots$ (finite or order-isomorphic to $ℕ$, i.e. $\lbrace\tau \in 𝒳 : \tau \le \tau _ {j}\rbrace$ is finite for every $j$; accumulation at a finite limit such as $\tau _ {j} = 1 - 1/j$ is allowed; counterexample without such an ordering: if $𝒳 = ℚ$, $F$ is strictly increasing on $ℝ$ and constant on no non-degenerate interval, while $𝒳 = ℤ$ has no least element $\tau _ {1}$). Under $\tau _ {1} \lt \tau _ {2} \lt \cdots$ (no condition on $\lim _ {j \to \infty}\tau _ {j}$ is needed), $\lbrace\tau \in 𝒳 : \tau \le \tau _ {j}\rbrace = \lbrace\tau _ {1}, \ldots, \tau _ {j}\rbrace$ gives $F(\tau _ {j}) = \sum _ {k=1}^{j}\pi(\tau _ {k})$, $\lbrace\tau \in 𝒳 : \tau \le x\rbrace = \varnothing$ gives $F(x) = 0$ for $x \lt \tau _ {1}$, and $\lbrace\tau \in 𝒳 : \tau \le x\rbrace = \lbrace\tau _ {1}, \ldots, \tau _ {j}\rbrace$ for $\tau _ {j} \le x \lt \tau _ {j+1}$ proves $F(x) = F(\tau _ {j})$ is constant on $[\tau _ {j}, \tau _ {j+1})$.

**Note.** Section 2.7 Distribution Function. Source passage: Ch_02/Ch_02.md, lines 212-218; manuscript p. 28.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L95-L121). Also: [`result_2_7_discrete_distribution_function_step`](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L141-L169), [`result_2_7_discrete_distribution_function_below`](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L123-L139)
