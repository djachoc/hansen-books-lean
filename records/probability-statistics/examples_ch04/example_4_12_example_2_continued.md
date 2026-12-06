[Probability and Statistics: records](../README.md) / [`examples_ch04`](README.md)

### Example (4.12 Example 2 continued)

**Depends on:** Example (4.5 Example 2), Example (4.7 Example 2 continued), Definition 4.12, Definition 4.13

**Statement.**
**Example 2**: (continued). The cross moment is

$$
    𝔼[X Y]=\int _ {0}^{\infty} \int _ {0}^{\infty} x y \frac{1}{4}(x+y) x y \exp (-x-y) d x d y=6.
$$

The covariance is

$$
    \mathop{\mathrm{cov}}\nolimits(X, Y)=6-\left(\frac{5}{2}\right)^{2}=-\frac{1}{4}
$$

and correlation

$$
    \mathop{\mathrm{corr}}\nolimits(X, Y)=\frac{-\left(\frac{1}{4}\right)}{\sqrt{\frac{11}{4} \times \frac{11}{4}}}=-\frac{1}{11} .
$$

This is a negative correlation, meaning that the two variables co-vary in opposite directions. The magnitude of the correlation, however, is small, indicating that the co-movement is mild.

**Note (addendum).** Mathematical completion: Expanding the integrand on $[0, \infty)^{2}$ and applying Tonelli's theorem (`Theorem A.23`; Bass (2024, Theorem 11.3)) with $\int _ {0}^{\infty} u^{k} e^{-u}\thinspace du = k!$ (`Theorem A.28`) gives $𝔼[XY] = \frac{1}{4}\left(\int _ {0}^{\infty} x^{3} e^{-x}\thinspace dx \int _ {0}^{\infty} y^{2} e^{-y}\thinspace dy + \int _ {0}^{\infty} x^{2} e^{-x}\thinspace dx \int _ {0}^{\infty} y^{3} e^{-y}\thinspace dy\right) = \frac{1}{4}(6 \cdot 2 + 2 \cdot 6) = 6$, and exchangeability $f(x, y) = f(y, x)$ supplies $𝔼[Y] = 𝔼[X] = \frac{5}{2}$ and $\mathop{\mathrm{var}}\nolimits[Y] = \mathop{\mathrm{var}}\nolimits[X] = \frac{11}{4}$.

**Note.** Section 4.12 Covariance and Correlation. Source passage: Ch_04/Ch_04.md, lines 697-715; manuscript p. 92-93.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.
