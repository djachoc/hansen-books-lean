[Probability and Statistics: records](../README.md) / [`examples_ch04`](README.md)

### Example (4.16 Example 2 continued)

**Depends on:** Example (4.14 Example 2 continued), Definition 4.15, Result (4.16 conditional variance in terms of conditional moments)

**Statement.**
**Example 2**: (continued): The conditional second moment is

$$
    \begin{aligned}
    𝔼\left[Y^{2} \mid X=x\right] & =\int _ {0}^{\infty} y^{2} f _ {Y \mid X}(y \mid x) d y \cr
    & =\int _ {0}^{\infty} y^{2} \frac{\left(x y+y^{2}\right) \exp (-y)}{x+2} d y \cr
    & =\frac{6 x+24}{x+2} .
    \end{aligned}
$$

The conditional variance is

$$
    \begin{aligned}
    \mathop{\mathrm{var}}\nolimits[Y \mid X=x] & =𝔼\left[Y^{2} \mid X=x\right]-(𝔼[Y \mid X=x])^{2} \cr
    & =\frac{6 x+24}{x+2}-\left(\frac{2 x+6}{x+2}\right)^{2} \cr
    & =\frac{2 x^{2}+12 x+12}{(x+2)^{2}} .
    \end{aligned}
$$

This varies with $x$.

**Note (addendum).** Mathematical completion: For $x \gt 0$, evaluating $\int _ {0}^{\infty} y^{3} e^{-y}\thinspace dy = 3! = 6$ and $\int _ {0}^{\infty} y^{4} e^{-y}\thinspace dy = 4! = 24$ (`Theorem A.28`) yields $𝔼[Y^{2} \mid X = x] = \frac{6x + 24}{x + 2}$, and $\mathop{\mathrm{var}}\nolimits[Y \mid X = x] = \frac{2x^{2} + 12x + 12}{(x + 2)^{2}} = 2 + \frac{4(x + 1)}{(x + 2)^{2}}$ has derivative $-\frac{4x}{(x + 2)^{3}} \lt 0$ for all $x \gt 0$ (strictly decreasing from ${3}$ as $x \downarrow 0$ toward ${2}$ as $x \to \infty$, hence conditionally heteroskedastic under `hansen_2022_econometrics :: Definition 2.4`).

**Note.** Section 4.16 Conditional Variance. Source passage: Ch_04/Ch_04.md, lines 960-980; manuscript p. 98.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
