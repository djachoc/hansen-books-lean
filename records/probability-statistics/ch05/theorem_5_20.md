[Probability and Statistics: records](../README.md) / [`ch05`](README.md)

### Theorem 5.20

**Depends on:** Definition 5.1, Definition (5.2 standard normal distribution function), Theorem 4.13, Theorem A.28

**Regime.** Independent standard normal Z and chi-square Q with r degrees of freedom. No additional moment condition is stated.

**Delivers.** Student t law with r degrees of freedom for the standardized ratio.

**Statement.**
**Theorem 5.20** Let $Z \sim \mathrm{\nobreakspace N}(0,1)$ and $Q \sim \chi _ {r}^{2}$ be independent. Then $T=Z / \sqrt{Q / r} \sim t _ {r}$.

**Referenced equations:**

$$
    f(x \mid r)=\frac{\Gamma\left(\frac{r+1}{2}\right)}{\sqrt{r \pi} \Gamma\left(\frac{r}{2}\right)}\left(1+\frac{x^{2}}{r}\right)^{-\left(\frac{r+1}{2}\right)}, \quad-\infty\lt x\lt\infty, \qquad (3.1)
$$

**Proof.**
Using the law of iterated expectations (Theorem 4.13) the distribution of $Z / \sqrt{Q / r}$ is

$$
    \begin{aligned}
    F(x) & =ℙ\left[\frac{Z}{\sqrt{Q / r}} \leq x\right] \cr
    & =𝔼\left[\mathbb{1}\left\lbrace Z \leq x \sqrt{\frac{Q}{r}}\right\rbrace\right] \cr
    & =𝔼\left[ℙ\left[\left.Z \leq x \sqrt{\frac{Q}{r}} \right\rvert\thinspace Q\right]\right] \cr
    & =𝔼\left[\Phi\left(x \sqrt{\frac{Q}{r}}\right)\right] .
    \end{aligned}
$$

The density is the derivative

$$
    \begin{aligned}
    f(x) & =\frac{d}{d x} 𝔼\left[\Phi\left(x \sqrt{\frac{Q}{r}}\right)\right] \cr
    & =𝔼\left[\frac{d}{d x} \Phi\left(x \sqrt{\frac{Q}{r}}\right)\right] \cr
    & =𝔼\left[\phi\left(x \sqrt{\frac{Q}{r}}\right) \sqrt{\frac{Q}{r}}\right] \cr
    & =\int _ {0}^{\infty}\left(\frac{1}{\sqrt{2 \pi}} \exp \left(-\frac{q x^{2}}{2 r}\right)\right) \sqrt{\frac{q}{r}}\left(\frac{1}{\Gamma\left(\frac{r}{2}\right) 2^{r / 2}} q^{r / 2-1} \exp (-q / 2)\right) d q \cr
    & =\frac{\Gamma\left(\frac{r+1}{2}\right)}{\sqrt{r \pi} \Gamma\left(\frac{r}{2}\right)}\left(1+\frac{x^{2}}{r}\right)^{-\left(\frac{r+1}{2}\right)}
    \end{aligned}
$$

using Theorem A.28.3. This is the student $t$ density (3.1).

**Note (addendum).** Mathematical completion: Holds for every real $r \gt 0$ (`Definition (3.14 Student t distribution)`, `Definition (3.16 chi-square distribution)`; Lütkepohl (2005, Definition (the t and F distributions)); `hansen_2022_econometrics :: Theorem 5.3`; `hansen_2022_econometrics :: Theorem 5.8`). Because $Q \sim \chi _ {r}^{2}$ has Lebesgue density supported on $(0, \infty)$, $ℙ(Q \gt 0) = 1$, so $T = Z/\sqrt{Q/r}$ is almost surely well-defined and $\lbrace Z/\sqrt{Q/r} \le x\rbrace = \lbrace Z \le x\sqrt{Q/r}\rbrace$ up to a $ℙ$-null set; independence $Z \perp Q$ and Tonelli's theorem (Bass (2024, Theorem 11.3); `Theorem A.23`) evaluate $ℙ(Z \le x\sqrt{Q/r} \mid Q) = \Phi(x\sqrt{Q/r})$ almost surely. To justify differentiating under the expectation sign in $\frac{d}{dx}𝔼[\Phi(x\sqrt{Q/r})] = 𝔼[\phi(x\sqrt{Q/r})\sqrt{Q/r}]$ (`Theorem A.22`), note that $0 \lt \phi(u) \le (2\pi)^{-1/2}$ for all $u \in ℝ$ gives the uniform $x$-independent dominating envelope $\vert\phi(x\sqrt{Q/r})\sqrt{Q/r}\vert \le (2\pi r)^{-1/2}Q^{1/2}$, which lies in $ℒ^{1}(ℙ)$ since $𝔼[Q^{1/2}] = \frac{\sqrt{2}\Gamma((r + 1)/2)}{\Gamma(r/2)} \lt \infty$ for all $r \gt 0$; the Mean Value Theorem and Dominated Convergence (`Theorem A.26`) therefore validate the interchange at every $x \in ℝ$, and applying item 3 of `Theorem A.28` with rate $\beta = \frac{1}{2}(1 + x^{2}/r) \gt 0$ and shape $(r + 1)/2 \gt 0$ yields (3.1) (for the multivariate Hotelling $T^{2}$ generalization, see `hansen_2022_econometrics :: Definition (11.17 Hotelling T-squared statistic)` and `hansen_2022_econometrics :: Theorem 11.11`).

**Note.** The chi-square law is introduced in Section 3.16. Section 5.9 Chi-Square, t, F, and Cauchy Distributions. Source passage: Ch_05/Ch_05.md, lines 309-309; proof lines 597-620; manuscript p. 119.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/QuadraticFormsAndRatios.lean#L86-L95). Also: [`theorem_5_20_nat`](../../../lean/Hansen_PSE/Ch05/QuadraticFormsAndRatios.lean#L97-L105)
