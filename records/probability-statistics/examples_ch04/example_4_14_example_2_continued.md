[Probability and Statistics: records](../README.md) / [`examples_ch04`](README.md)

### Example (4.14 Example 2 continued)

**Depends on:** Example (4.10 Example 2 continued), Definition 4.14

**Statement.**
**Example 2**: (continued): The conditional expectation of $Y$ given $X=x$ is

$$
    \begin{aligned}
    𝔼[Y \mid X=x] & =\int _ {0}^{\infty} y f _ {Y \mid X}(y \mid x) d y \cr
    & =\int _ {0}^{\infty} y \frac{\left(x y+y^{2}\right) \exp (-y)}{x+2} d y \cr
    & =\frac{2 x+6}{x+2}.
    \end{aligned}
$$

This conditional expectation function is downward sloping for $x \geq 0$. Thus as $x$ increases the expected value of $Y$ declines.

**Note (addendum).** Mathematical completion: For $x \gt 0$ (where $f _ {X}(x) \gt 0$), substituting $\int _ {0}^{\infty} y^{2} e^{-y}\thinspace dy = 2$ and $\int _ {0}^{\infty} y^{3} e^{-y}\thinspace dy = 6$ (`Theorem A.28`) gives $m(x) = \frac{2x + 6}{x + 2} = 2 + \frac{2}{x + 2}$ (extending continuously to $m(0) = 3$ as $x \downarrow 0$). Differentiating yields $m^{\prime}(x) = -\frac{2}{(x + 2)^{2}} \lt 0$ for all $x \ge 0$, confirming that $m(x)$ is strictly decreasing from ${3}$ toward $\lim _ {x \to \infty} m(x) = 2$.

**Note.** Section 4.14 Conditional Expectation. Source passage: Ch_04/Ch_04.md, lines 822-832; manuscript p. 95.
