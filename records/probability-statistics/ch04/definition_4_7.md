[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Definition 4.7

**Depends on:** Definition 4.1

**Statement.**
**Definition 4.7** If $X$ has a discrete distribution the **conditional distribution function** of $Y$ given $X=x$ is

$$
    F _ {Y \mid X}(y \mid x)=ℙ[Y \leq y \mid X=x]
$$

for any $x$ such that $ℙ[X=x]\gt0$.

**Note (addendum).** Mathematical completion: Although stated in Section 4.8 for discrete $X$, the formula $F _ {Y \mid X}(y \mid x) = \frac{ℙ[Y \le y, X = x]}{ℙ[X = x]}$ (`Definition 1.3`) is well-defined for *any* random variable $Y$ (discrete, continuous, or mixed) at every atom $x \in ℝ$ satisfying $ℙ[X = x] \gt 0$. Because $B \mapsto ℙ(B \mid X = x) := \frac{ℙ(B \cap \lbrace X = x\rbrace)}{ℙ[X = x]}$ (`ProbabilityTheory.cond` in `Mathlib`; `Definition 1.3` and `Definition 1.2`) is a countably additive probability measure on $(\Omega, ℱ)$, $y \mapsto F _ {Y \mid X}(y \mid x)$ automatically satisfies all univariate CDF axioms (`Theorem 2.2`; Bass (2024, Proposition 21.1)): weak monotonicity, right-continuity, $\lim _ {y \to -\infty} F _ {Y \mid X}(y \mid x) = 0$, and $\lim _ {y \to +\infty} F _ {Y \mid X}(y \mid x) = 1$.

**Note.** Section 4.8 Conditional Distribution for Discrete $X$. Source passage: Ch_04/Ch_04.md, lines 342-348; manuscript p. 84.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.
