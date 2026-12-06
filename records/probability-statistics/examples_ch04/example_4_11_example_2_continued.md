[Probability and Statistics: records](../README.md) / [`examples_ch04`](README.md)

### Example (4.11 Example 2 continued)

**Depends on:** Example (4.10 Example 2 continued), Example (4.6 Example 2 continued), Theorem 4.3, Theorem 4.2

**Statement.**
**Example 2**: (continued). $f _ {Y \mid X}(y \mid x)=\frac{\left(x y+y^{2}\right) \exp (-y)}{x+2}$ and $f _ {Y}(y)=\frac{1}{4}\left(y^{2}+2 y\right) \exp (-y)$. Since these are not equal we deduce that $X$ and $Y$ are not independent. Another way of seeing this is that $f(x, y)=$ $\frac{1}{4}(x+y) x y \exp (-x-y)$ cannot be factored.

**Note (addendum).** Mathematical completion: On $(0, \infty)^{2}$, subtracting the marginal density $f _ {Y}(y) = \frac{1}{4}(y^{2} + 2y)e^{-y}$ (obtained by symmetry from `Example (4.6 Example 2 continued)`) from $f _ {Y \mid X}(y \mid x)$ gives $f _ {Y \mid X}(y \mid x) - f _ {Y}(y) = \frac{y(2 - y)(x - 2)}{4(x + 2)}e^{-y}$, which is nonzero for all $x \ne 2$ and $y \ne 2$ (a set of full $\lambda _ {2}$-measure on $(0, \infty)^{2}$), confirming dependence under the $\lambda _ {2}$-a.e. criterion of `Theorem 4.2` and `Theorem 4.3`; equivalently, $\frac{\partial^{2}}{\partial x \partial y}\log f(x, y) = \frac{\partial^{2}}{\partial x \partial y}\log(x + y) = -\frac{1}{(x + y)^{2}} \lt 0$ everywhere on $(0, \infty)^{2}$, whereas any positive factored density $a(x)b(y)$ has zero mixed log-derivative.

**Note.** Section 4.11 Independence. Source passage: Ch_04/Ch_04.md, lines 622-622; manuscript p. 91.
