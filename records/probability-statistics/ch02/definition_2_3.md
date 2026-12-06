[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Definition 2.3

**Depends on:** Definition 2.1, Definition 2.2

**Statement.**
**Definition 2.3** If there is a discrete set $𝒳$ such that $ℙ[X \in 𝒳]=1$ then $X$ is a **discrete random variable**. The smallest set $𝒳$ with this property is the **support** of $X$.

**Note (addendum).** Mathematical completion: Unlike uncountable distributions (where singletons have probability zero so no smallest set of probability ${1}$ exists), a discrete random variable $X$ genuinely admits a unique inclusion-minimal set $𝒳 _ {0}$ satisfying $ℙ[X \in 𝒳 _ {0}] = 1$, namely its set of atoms $𝒳 _ {0} = \lbrace x \in ℝ : ℙ[X = x] \gt 0\rbrace$ (see Bass (2024, Example 3.3) and Davidson (1994, Theorem 7.4)). Indeed, for any probability measure on $(ℝ, ℬ(ℝ))$, $𝒳 _ {0} = \bigcup _ {n=1}^{\infty}\lbrace x \in ℝ : ℙ[X = x] \ge 1/n\rbrace$ is automatically countable since each $\lbrace x : ℙ[X = x] \ge 1/n\rbrace$ has at most $n$ elements by finite additivity; if $𝒳$ is countable with $ℙ[X \in 𝒳] = 1$, countable additivity (Axiom 3 in Definition 1.2) gives $1 = \sum _ {x \in 𝒳}ℙ[X = x] = \sum _ {x \in 𝒳 \cap 𝒳 _ {0}}ℙ[X = x] \le ℙ[X \in 𝒳 _ {0}] \le 1$, while any Borel set $A$ with $ℙ[X \in A] = 1$ must contain $𝒳 _ {0}$ (otherwise $ℙ[X \in A] \le 1 - ℙ[X = x] \lt 1$ for $x \in 𝒳 _ {0} \setminus A$). Note that in topological measure theory (`Measure.support` in Mathlib), the topological support is the closure $\overline{𝒳 _ {0}}$ (the smallest closed set of probability ${1}$), which agrees with $𝒳 _ {0}$ whenever $𝒳 _ {0}$ is closed in $ℝ$ (such as subsets of $ℤ$) but differs when $𝒳 _ {0}$ has external limit points (e.g., $\overline{ℚ} = ℝ$).

**Note.** Section 2.3 Discrete Random Variables. Source passage: Ch_02/Ch_02.md, lines 39-39; manuscript p. 23.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)
