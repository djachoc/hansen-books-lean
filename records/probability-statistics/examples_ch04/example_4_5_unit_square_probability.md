[Probability and Statistics: records](../README.md) / [`examples_ch04`](README.md)

### Example (4.5 unit square probability)

**Depends on:** Result (4.5 probabilities from the joint density)

**Statement.**
As an example, take the density $f(x, y)=1$ for $0 \leq x, y \leq 1$. We calculate the probability that $X \leq 1 / 2$ and $Y \leq 1 / 2$. It is

$$
    \begin{aligned}
    ℙ[X \leq 1 / 2, Y \leq 1 / 2] & =\int _ {0}^{1 / 2} \int _ {0}^{1 / 2} f(x, y) d x d y \cr
    & =\int _ {0}^{1 / 2} d x \int _ {0}^{1 / 2} d y \cr
    & =\frac{1}{4} .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Extending $f(x, y) = \mathbb{1} _ {[0, 1]^{2}}(x, y)$ by zero outside $[0, 1]^{2}$ reduces $\int _ {-\infty}^{1/2}\int _ {-\infty}^{1/2} f(x, y)\thinspace dx\thinspace dy$ to $\int _ {0}^{1/2}\int _ {0}^{1/2} 1\thinspace dx\thinspace dy = 1/4$ (with strict vs weak boundary inequalities immaterial since line segments have $\lambda _ {2}$-measure zero). Note also that $F(x, y) = \min(1, \max(0, x))\min(1, \max(0, y))$ fails to be differentiable along the boundary of $[0, 1]^{2}$, illustrating that `Definition 4.3` holds $\lambda _ {2}$-almost everywhere.

**Note.** Section 4.5 Probability Density Function. Source passage: Ch_04/Ch_04.md, lines 151-159; manuscript p. 80.
