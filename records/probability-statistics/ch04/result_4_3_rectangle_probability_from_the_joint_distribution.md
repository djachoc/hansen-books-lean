[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Result (4.3 rectangle probability from the joint distribution)

**Depends on:** Definition 4.2, Exercise 4.5

**Regime.** Bivariate distribution and a rectangle open on its lower boundaries and closed on its upper boundaries. No moment condition.

**Delivers.** Rectangle probability as a signed sum of four joint distribution values.

**Statement.**
The distribution function satisfies the following relationship

$$
    ℙ[a\lt X \leq b, c\lt Y \leq d]=F(b, d)-F(b, c)-F(a, d)+F(a, c) .
$$

**Proof.** Not proved in source. The book says: "See Exercise 4.5."

**Note (addendum).** Mathematical completion (omitted proof of rectangle formula): Because `Exercise 4.5` is an unsolved exercise (`UNVERIFIED`), supply a complete self-contained proof under $a \le b$ and $c \le d$ in $ℝ$ (cf. Davidson (1994, Example 8.17); note that if $a \gt b$ or $c \gt d$, the event on the left is empty with probability ${0}$, whereas the signed sum on the right can be nonzero). For $a \le b$ and $c \le d$, $\lbrace X \le a\rbrace \subseteq \lbrace X \le b\rbrace$ and $\lbrace Y \le c\rbrace \subseteq \lbrace Y \le d\rbrace$, so the indicator identities $\mathbb{1}\lbrace a \lt X \le b\rbrace = \mathbb{1}\lbrace X \le b\rbrace - \mathbb{1}\lbrace X \le a\rbrace$ and $\mathbb{1}\lbrace c \lt Y \le d\rbrace = \mathbb{1}\lbrace Y \le d\rbrace - \mathbb{1}\lbrace Y \le c\rbrace$ hold pointwise on $\Omega$. Multiplying them gives the exact pointwise identity $\mathbb{1}\lbrace a \lt X \le b, c \lt Y \le d\rbrace = \mathbb{1}\lbrace X \le b, Y \le d\rbrace - \mathbb{1}\lbrace X \le b, Y \le c\rbrace - \mathbb{1}\lbrace X \le a, Y \le d\rbrace + \mathbb{1}\lbrace X \le a, Y \le c\rbrace$ (equivalently, $\lbrace X \le b, Y \le d\rbrace$ partitions into the disjoint union $\lbrace a \lt X \le b, c \lt Y \le d\rbrace \sqcup \lbrace X \le a, c \lt Y \le d\rbrace \sqcup \lbrace a \lt X \le b, Y \le c\rbrace \sqcup \lbrace X \le a, Y \le c\rbrace$). Since every indicator is bounded in $[0, 1]$ and hence integrable, taking expectations by linearity (`Theorem 2.5`) yields $ℙ[a \lt X \le b, c \lt Y \le d] = F(b, d) - F(b, c) - F(a, d) + F(a, c) \ge 0$.

**Note.** The book defers the proof to Exercise 4.5, which is marked UNVERIFIED (an exercise posed without a solution). Section 4.3 Bivariate Distribution Functions. Source passage: Ch_04/Ch_04.md, lines 49-53; manuscript p. 77.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/JointAndConditional.lean#L230-L265)
