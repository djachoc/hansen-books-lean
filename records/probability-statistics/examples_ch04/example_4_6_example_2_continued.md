[Probability and Statistics: records](../README.md) / [`examples_ch04`](README.md)

### Example (4.6 Example 2 continued)

**Depends on:** Example (4.5 Example 2), Definition 4.5

**Statement.**
**Example 2**: (continued). The marginal density of $X$ is

$$
    \begin{aligned}
    f _ {X}(x) & =\int _ {0}^{\infty} \frac{1}{4}(x+y) x y \exp (-x-y) d y \cr
    & =\left(x^{2} \int _ {0}^{\infty} y \exp (-y) d y+x \int _ {0}^{\infty} y^{2} \exp (-y) d y\right) \frac{1}{4} \exp (-x) \cr
    & =\frac{x^{2}+2 x}{4} \exp (-x) .
    \end{aligned}
$$

for $x \geq 0$.

**Note (addendum).** Mathematical completion: Using $\int _ {0}^{\infty} y e^{-y}\thinspace dy = 1$ and $\int _ {0}^{\infty} y^{2} e^{-y}\thinspace dy = 2$ (`Theorem A.28`), the complete marginal density on $ℝ$ is $f _ {X}(x) = \frac{x^{2} + 2x}{4}\exp(-x)\mathbb{1}\lbrace x \ge 0\rbrace$ (vanishing for $x \lt 0$). Because $f(x, y) = f(y, x)$ is symmetric in $(x, y)$, $Y$ has the identical marginal density $f _ {Y}(y) = \frac{y^{2} + 2y}{4}\exp(-y)\mathbb{1}\lbrace y \ge 0\rbrace$, which is used directly in `Example (4.11 Example 2 continued)`.

**Note.** Section 4.6 Marginal Distribution. Source passage: Ch_04/Ch_04.md, lines 230-240; manuscript p. 82.
