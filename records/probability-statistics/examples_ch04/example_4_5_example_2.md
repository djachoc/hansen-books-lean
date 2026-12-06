[Probability and Statistics: records](../README.md) / [`examples_ch04`](README.md)

### Example (4.5 Example 2)

**Depends on:** Definition 4.3, Result (4.5 properties of joint densities)

**Statement.**
**Example 2**: $(X, Y)$ are continuously distributed on $ℝ _ {+}^{2}$ with joint density

$$
    f(x, y)=\frac{1}{4}(x+y) x y \exp (-x-y) .
$$

The joint density is displayed in Figure 4.6. We now verify that this is a valid density by checking that it integrates to one. The integral is

$$
    \begin{aligned}
    \int _ {0}^{\infty} \int _ {0}^{\infty} f(x, y) d x d y & =\int _ {0}^{\infty} \int _ {0}^{\infty} \frac{1}{4}(x+y) \exp (-x-y) d x d y \cr
    & =\frac{1}{4}\left(\int _ {0}^{\infty} \mkern0mu \int _ {0}^{\infty} x^{2} y \exp (-x-y) d x d y+\int _ {0}^{\infty} \mkern0mu \int _ {0}^{\infty} x y^{2} \exp (-x-y) d x d y\right) \cr
    & =\frac{1}{4}\left(\int _ {0}^{\infty} y \exp (-y) d y \int _ {0}^{\infty} x^{2} \exp (-x) d x+\int _ {0}^{\infty} y^{2} \exp (-y) d y \int _ {0}^{\infty} x \exp (-x) d x\right) \cr
    & =1 .
    \end{aligned}
$$

Thus $f(x, y)$ is a valid density.

*[Figure 4.6: image not reproduced; see manuscript p. 79.]*
Figure 4.6: Joint Density

**Note (printed slip).** In the normalization display, the first row prints (1/4)(x + y) exp(−x − y) without the factor xy from f(x, y), which is restored in the second row.

**Note (addendum).** Mathematical completion: Implicitly $f(x, y) = 0$ outside $ℝ _ {+}^{2} = [0, \infty)^{2}$, and on $ℝ _ {+}^{2}$ we have $x \ge 0, y \ge 0, \exp(-x - y) \gt 0$, so $f(x, y) \ge 0$ everywhere on $ℝ^{2}$. Because the nonnegative integrands $x^{2} y e^{-x} e^{-y}$ and $x y^{2} e^{-x} e^{-y}$ are Borel-measurable on $[0, \infty)^{2}$, Tonelli's theorem (`Theorem A.23`; Bass (2024, Theorem 11.3)) justifies splitting and factoring the improper double integrals into one-dimensional Gamma integrals $\int _ {0}^{\infty} u^{k} e^{-u}\thinspace du = \Gamma(k + 1) = k!$ (`Theorem A.28`: ${1}! = 1$ for $k = 1$ and ${2}! = 2$ for $k = 2$), giving $\frac{1}{4}(1 \cdot 2 + 2 \cdot 1) = 1$.

**Note.** Section 4.5 Probability Density Function. Source passage: Ch_04/Ch_04.md, lines 108-128; manuscript p. 79-80.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.
