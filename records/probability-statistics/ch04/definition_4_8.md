[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Definition 4.8

**Depends on:** Definition 4.7

**Statement.**
**Definition 4.8** If $F _ {Y \mid X}(y \mid x)$ is differentiable with respect to $y$ and $ℙ[X=x]\gt0$ then the **conditional density function** of $Y$ given $X=x$ is

$$
    f _ {Y \mid X}(y \mid x)=\frac{\partial}{\partial y} F _ {Y \mid X}(y \mid x) .
$$

**Note (addendum).** Mathematical completion: For $f _ {Y \mid X}(\cdot \mid x)$ (at $ℙ[X = x] \gt 0$) to be a valid probability density recovering conditional probabilities via $ℙ[Y \in B \mid X = x] = \int _ {B} f _ {Y \mid X}(y \mid x)\thinspace dy$, $y \mapsto F _ {Y \mid X}(y \mid x)$ must be absolutely continuous with respect to Lebesgue measure $\lambda _ {1}$ on $ℝ$ (`Definition 2.9`; Bass (2024, Theorem 14.5)), i.e., $F _ {Y \mid X}(y \mid x) = \int _ {-\infty}^{y} f _ {Y \mid X}(v \mid x)\thinspace dv$ for all $y \in ℝ$ for some nonnegative $f _ {Y \mid X}(\cdot \mid x) \in L^{1}(ℝ)$ with $\int _ {-\infty}^{\infty} f _ {Y \mid X}(y \mid x)\thinspace dy = 1$, in which case $\frac{\partial}{\partial y}F _ {Y \mid X}(y \mid x) = f _ {Y \mid X}(y \mid x)$ holds at every continuity point of $f _ {Y \mid X}(\cdot \mid x)$ and for $\lambda _ {1}$-almost every $y \in ℝ$.

**Note.** Section 4.8 Conditional Distribution for Discrete $X$. Source passage: Ch_04/Ch_04.md, lines 357-361; manuscript p. 84.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.
