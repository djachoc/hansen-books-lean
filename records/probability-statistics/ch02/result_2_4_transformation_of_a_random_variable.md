[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Result (2.4 transformation of a random variable)

**Depends on:** Definition 2.1

**Regime.** A real-valued random variable and a real-valued transformation of its support.

**Delivers.** The composition is a random variable.

**Statement.**
If $X$ is a random variable and $Y=g(X)$ for some function $g: 𝒳 \rightarrow 𝒴 \subset ℝ$ then $Y$ is also a random variable.

**Proof.**
To see this formally, since $X$ is a mapping from the sample space $S$ to $𝒳$, and $g$ maps $𝒳$ to $𝒴 \subset ℝ$, then $Y$ is also a mapping from $S$ to $ℝ$.

**Note (addendum).** Mathematical completion: Both the statement and the proof omit domain and measurability conditions: (1) If $𝒳$ is a $\text{probability-}{1}$ support set rather than the full image $X(S)$, $g$ must be extended measurable-wise to all of $ℝ$ (e.g., setting $g(x) = 0$ on $ℝ \setminus 𝒳$, which modifies $Y$ only on the $ℙ$-null event $\lbrace X \notin 𝒳\rbrace$). (2) For a general random variable $X : (S, ℬ) \to (ℝ, ℬ(ℝ))$, $g : ℝ \to ℝ$ must be Borel measurable (`Measurable g` in Mathlib, satisfied in particular when $g$ is continuous by Bass (2024, Proposition 5.6) or monotone by Bass (2024, Proposition 5.10)), under which $(g \circ X)^{-1}(B) = X^{-1}(g^{-1}(B)) \in ℬ$ for all $B \in ℬ(ℝ)$ (`Measurable.comp`; see Bass (2024, Proposition 5.11) and Davidson (1994, Equation 3.53)). Without Borel measurability of $g$ the claim is false: for $X(\omega) = \omega$ on $([0, 1], ℬ([0, 1]), \lambda)$ and $g = \mathbb{1} _ {V}$ for a non-measurable Vitali set $V \subset [0, 1]$ (Bass (2024, Theorem 4.16)), $\lbrace g(X) = 1\rbrace = V \notin ℬ([0, 1])$. In the special case of Section 2.4 where $X$ is discrete with countable image $X(S) \subset 𝒳$, every function $g : 𝒳 \to ℝ$ is automatically measurable because $(g \circ X)^{-1}(B) = \bigcup _ {\tau \in 𝒳 : g(\tau) \in B}\lbrace X = \tau\rbrace \in ℬ$ is a countable union of measurable events.

**Note.** The second sentence verifies the claim by composing the two functions. Section 2.4 Transformations. Source passage: Ch_02/Ch_02.md, lines 69-69; proof lines 70-70; manuscript p. 24.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L23-L29). Also: [`result_2_4_transformation_random_variable_discrete`](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L31-L38)
