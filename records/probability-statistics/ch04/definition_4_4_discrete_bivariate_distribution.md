[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Definition (4.4 discrete bivariate distribution)

**Depends on:** Definition 4.1

**Statement.**
A pair of random variables is **discrete** if there is a discrete set $𝒮 \subset ℝ^{2}$ such that $ℙ[(X, Y) \in 𝒮]=1$. The set $𝒮$ is the support of $(X, Y)$ and consists of a set of points in $ℝ^{2}$. In many cases the support takes the product form, meaning that the support can be written as $𝒮=𝒳 \times 𝒴$ where $𝒳 \subset ℝ$ and $𝒴 \subset ℝ$ are the supports for $X$ and $Y$. We can write these support points as $\left\lbrace\tau _ {1}^{x}, \tau _ {2}^{x}, \ldots\right\rbrace$ and $\left\lbrace\tau _ {1}^{y}, \tau _ {2}^{y}, \ldots\right\rbrace$.

**Note (addendum).** Mathematical completion: In measure-theoretic probability, a bivariate random vector $(X, Y)$ is discrete if there exists a countable (finite or countably infinite) set $𝒮 \subset ℝ^{2}$ with $ℙ[(X, Y) \in 𝒮] = 1$ (any topologically discrete subset of $ℝ^{2}$ is automatically countable because $ℝ^{2}$ is second-countable). The minimal atomic support $𝒮 _ {+} := \lbrace(x, y) \in ℝ^{2} : ℙ[X = x, Y = y] \gt 0\rbrace = \bigcup _ {n=1}^{\infty}\lbrace(x, y) : ℙ[X = x, Y = y] \ge 1/n\rbrace$ is necessarily countable since each ${1}/n$-level set has at most $n$ elements, and countable additivity (`Definition 1.1`) yields $ℙ[(X, Y) \in A] = \sum _ {(x, y) \in 𝒮 _ {+} \cap A} ℙ[X = x, Y = y]$ for every $A \subseteq ℝ^{2}$.

**Note.** Section 4.4 Probability Mass Function. Source passage: Ch_04/Ch_04.md, lines 77-77; manuscript p. 78.
