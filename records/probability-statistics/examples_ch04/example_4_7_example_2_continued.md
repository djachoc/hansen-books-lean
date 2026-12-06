[Probability and Statistics: records](../README.md) / [`examples_ch04`](README.md)

### Example (4.7 Example 2 continued)

**Depends on:** Example (4.6 Example 2 continued), Result (4.7 expectation using the marginal density)

**Statement.**
**Example 2**: (continued). The expected value of $X$ is

$$
    \begin{aligned}
    𝔼[X] & =\int _ {0}^{\infty} x f _ {X}(x) d x \cr
    & =\int _ {0}^{\infty} x\left(\frac{x^{2}+2 x}{4}\right) \exp (-x) d x \cr
    & =\int _ {0}^{\infty} \frac{x^{3}}{4} \exp (-x) d x+\int _ {0}^{\infty} \frac{x^{2}}{2} \exp (-x) d x \cr
    & =\frac{5}{2} .
    \end{aligned}
$$

The second moment is

$$
    \begin{aligned}
    𝔼\left[X^{2}\right] & =\int _ {0}^{\infty} x^{2} f _ {X}(x) d x \cr
    & =\int _ {0}^{\infty} x^{2}\left(\frac{x^{2}+2 x}{4}\right) \exp (-x) d x \cr
    & =\int _ {0}^{\infty} \frac{x^{4}}{4} \exp (-x) d x+\int _ {0}^{\infty} \frac{x^{3}}{2} \exp (-x) d x \cr
    & =9 .
    \end{aligned}
$$

Its variance is

$$
    \mathop{\mathrm{var}}\nolimits[X]=𝔼\left[X^{2}\right]-(𝔼[X])^{2}=9-\left(\frac{5}{2}\right)^{2}=\frac{11}{4} .
$$

**Note (addendum).** Mathematical completion: Each integral evaluates via $\int _ {0}^{\infty} x^{k} e^{-x}\thinspace dx = k!$ (`Theorem A.28`: ${2}! = 2$, ${3}! = 6$, ${4}! = 24$), giving $𝔼[X] = \frac{6}{4} + \frac{2}{2} = \frac{5}{2}$, $𝔼[X^{2}] = \frac{24}{4} + \frac{6}{2} = 9$, and $\mathop{\mathrm{var}}\nolimits[X] = 9 - \frac{25}{4} = \frac{11}{4}$ (`Theorem 2.6`). By symmetry $f(x, y) = f(y, x)$, $Y$ has the same marginal law as $X$, so $𝔼[Y] = \frac{5}{2}$ and $\mathop{\mathrm{var}}\nolimits[Y] = \frac{11}{4}$ (used in `Example (4.12 Example 2 continued)` and `Example (4.15 Example 2 continued)`).

**Note.** Section 4.7 Bivariate Expectation. Source passage: Ch_04/Ch_04.md, lines 299-325; manuscript p. 83.
