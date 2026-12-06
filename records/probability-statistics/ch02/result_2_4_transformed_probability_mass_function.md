[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Result (2.4 transformed probability mass function)

**Depends on:** Definition 2.4, Result (2.4 transformation of a random variable)

**Regime.** Discrete X with known support points and probability masses, transformed by a function g.

**Delivers.** Probability mass at each transformed support point.

**Statement.**
We are interested in describing the probability mass function for $Y$. Write the support of $X$ as $𝒳=\left\lbrace\tau _ {1}, \tau _ {2}, \ldots\right\rbrace$ and its probability mass function as $\pi _ {X}\left(\tau _ {j}\right)$.

If we apply the transformation to each of $X$ 's support points we obtain $\mu _ {j}=g\left(\tau _ {j}\right)$. If the $\mu _ {j}$ are unique (there are no redundancies) then $Y$ has support $𝒴=\left\lbrace\mu _ {1}, \mu _ {2}, \ldots\right\rbrace$ with probability mass function $\pi _ {Y}\left(\mu _ {j}\right)=\pi _ {X}\left(\tau _ {j}\right)$. The impact of the transformation $X \rightarrow Y$ is to move the support points from $\tau _ {j}$ to $\mu _ {j}$, and the probabilities are maintained.

In general

$$
    \pi _ {Y}\left(\mu _ {i}\right)=\sum _ {j: g\left(\tau _ {j}\right)=g\left(\tau _ {i}\right)} \pi _ {X}\left(\tau _ {j}\right)
$$

The sum looks complicated, but it simply states that the probabilites are summed over all indices for which there is equality among the transformed values.

**Proof.**
If the $\mu _ {j}$ are not unique then some probabilities are combined. Essentially the transformation reduces the number of support points.

As an example suppose that the support of $X$ is $\lbrace-1, 0, 1\rbrace$ and $Y=X^{2}$. Then the support for $Y$ is ${\lbrace0, 1\rbrace}$. Since both $-1$ and ${1}$ are mapped to 1, the probability mass function for $Y$ inherits the sum of these two probabilities. That is, the probability mass function for $Y$ is

$$
    \begin{aligned}
    & \pi _ {Y}(0)=\pi _ {X}(0) \cr
    & \pi _ {Y}(1)=\pi _ {X}(-1)+\pi _ {X}(1) .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion (valid proof of the transformed PMF formula): The printed proof illustrates only a three-point example; to prove the general formula (`PMF.map` in Mathlib; see Bass (2024, Example 3.3)), let $\lbrace\tau _ {j}\rbrace _ {j \in J}$ enumerate the distinct support points of $X$ ($\tau _ {j} \ne \tau _ {k}$ for $j \ne k$ and $ℙ[X \in 𝒳] = \sum _ {j \in J}\pi _ {X}(\tau _ {j}) = 1$). Then $g(𝒳) = \lbrace g(\tau _ {j}) : j \in J\rbrace$ is countable and $\lbrace X \in 𝒳\rbrace \subset \lbrace Y \in g(𝒳)\rbrace$ gives $ℙ[Y \in g(𝒳)] = 1$ by part 4 of Theorem 1.2. For any $y \in ℝ$, decompose $\lbrace Y = y\rbrace = (\lbrace Y = y\rbrace \cap \lbrace X \in 𝒳\rbrace) \sqcup (\lbrace Y = y\rbrace \cap \lbrace X \notin 𝒳\rbrace)$. The second event has probability ${0}$ since $ℙ[X \notin 𝒳] = 0$, while $\lbrace Y = y\rbrace \cap \lbrace X \in 𝒳\rbrace = \bigsqcup _ {j \in J : g(\tau _ {j}) = y}\lbrace X = \tau _ {j}\rbrace$ is a countable disjoint union. By countable additivity (Axiom 3 in Definition 1.2), $\pi _ {Y}(y) = ℙ[Y = y] = \sum _ {j \in J : g(\tau _ {j}) = y}\pi _ {X}(\tau _ {j})$, which equals ${0}$ for $y \notin g(𝒳)$ and specializes at $y = \mu _ {i} = g(\tau _ {i})$ to the displayed formula. Note that when listing the support $𝒴 = g(𝒳)$ of $Y$, duplicate values $\mu _ {i} = \mu _ {k}$ must be deduplicated so each support point of $Y$ is indexed once.

**Note.** Immediately before the general formula, the text explains how coincident images combine their masses and works out the squaring example. Section 2.4 Transformations. Source passage: Ch_02/Ch_02.md, lines 72-74, 86-92; proof lines 76-76, 77-84; manuscript p. 24-25.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L40-L48). Also: [`result_2_4_transformed_probability_mass_toMeasure`](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L50-L56)
