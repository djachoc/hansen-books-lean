[Probability and Statistics: records](../README.md) / [`examples_ch04`](README.md)

### Example (4.15 Example 2 continued)

**Depends on:** Example (4.14 Example 2 continued), Theorem 4.13

**Statement.**
**Example 2**: (continued): We calculated that $𝔼[Y]=5 / 2$. Using the law of iterated expectations

$$
    \begin{aligned}
    𝔼[Y] & =\int _ {0}^{\infty} 𝔼[Y \mid X=x] f _ {X}(x) d x \cr
    & =\int _ {0}^{\infty}\left(\frac{2 x+6}{x+2}\right)\left(\frac{x^{2}+2 x}{4} \exp (-x)\right) d x \cr
    & =\int _ {0}^{\infty}\left(\frac{x^{2}+3 x}{2}\right) \exp (-x) d x \cr
    & =\frac{5}{2}
    \end{aligned}
$$

which is the same.

**Note (addendum).** Mathematical completion: The benchmark $𝔼[Y] = \frac{5}{2}$ follows from $𝔼[X] = \frac{5}{2}$ (`Example (4.7 Example 2 continued)`) by symmetry $f(x, y) = f(y, x)$; on $(0, \infty)$, factoring $x^{2} + 2x = x(x + 2)$ cancels $x + 2 \gt 0$, leaving $\frac{1}{4}\int _ {0}^{\infty} (2x^{2} + 6x)e^{-x}\thinspace dx = \frac{1}{2}(2! + 3 \cdot 1!) = \frac{5}{2}$ (`Theorem A.28`).

**Note.** Section 4.15 Law of Iterated Expectations. Source passage: Ch_04/Ch_04.md, lines 886-897; manuscript p. 97.
