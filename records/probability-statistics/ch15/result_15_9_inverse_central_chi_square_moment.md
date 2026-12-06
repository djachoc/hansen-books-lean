[Probability and Statistics: records](../README.md) / [`ch15`](README.md)

### Result (15.9 inverse central chi-square moment)

**Depends on:** none

**Regime.** Central chi-square density with r > 2 degrees of freedom.

**Delivers.** The inverse first moment equals 1/(r−2).

**Statement.**

$$
    \int _ {0}^{\infty} x^{-1} f _ {r}(x) d x=\frac{1}{r-2} \int _ {0}^{\infty} f _ {r-2}(x) d x=\frac{1}{r-2} .
$$

**Proof.**
The chi-square density satisfies $x^{-1} f _ {r}(x)=(r-2)^{-1} f _ {r-2}(x)$ for $r\gt2$. Thus

$$
    \int _ {0}^{\infty} x^{-1} f _ {r}(x) d x=\frac{1}{r-2} \int _ {0}^{\infty} f _ {r-2}(x) d x=\frac{1}{r-2} .
$$

**Note (addendum).** Mathematical completion: Writing the central $\chi^{2} _ {r}$ density (`Definition (3.16 chi-square distribution)`, equation (3.2)) on $(0, \infty)$ as $f _ {r}(x) = \frac{1}{2^{r/2}\Gamma(r/2)}x^{r/2 - 1}e^{-x/2}$ and applying item 2 of `Theorem A.28` ($\Gamma(r/2) = (\frac{r}{2} - 1)\Gamma(\frac{r}{2} - 1) = \frac{r - 2}{2}\Gamma(\frac{r - 2}{2})$ for $r \gt 2$) gives $x^{-1}f _ {r}(x) = \frac{x^{(r-2)/2 - 1}e^{-x/2}}{2 \cdot 2^{(r-2)/2}\frac{r - 2}{2}\Gamma(\frac{r - 2}{2})} = \frac{1}{r - 2}f _ {r-2}(x)$; integrating over $(0, \infty)$ uses $\int _ {0}^{\infty}f _ {r-2}(x)\thinspace dx = 1$ since $r - 2 \gt 0$ (completing the omitted proof of `Theorem 3.3` and the unnumbered exercise noted in Tsybakov (2009, Theorem 3.3)). Conversely, for $0 \lt r \le 2$, $x^{-1}f _ {r}(x) \ge \frac{e^{-1/2}}{2^{r/2}\Gamma(r/2)}x^{-1}$ on $(0, 1]$, so $\int _ {0}^{\infty}x^{-1}f _ {r}(x)\thinspace dx = +\infty$.

**Note.** The preceding sentence supplies the density identity. The display integrates it over the positive half-line. Here f_r is the central chi-square density with r degrees of freedom. Section 15.9 Technical Proofs. Source passage: Ch_15/Ch_15.md, lines 329-331; proof lines 327-331; manuscript p. 312.

**Note (references).** (1) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch15/ChiSqIdentities.lean#L58-L136). Also: [`result_15_9_inverse_central_chi_square_moment_not_integrable`](../../../lean/Hansen_PSE/Ch15/ChiSqIdentities.lean#L138-L205)
