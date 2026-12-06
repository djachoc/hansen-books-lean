[Probability and Statistics: records](../README.md) / [`ch05`](README.md)

### Theorem 5.1

**Depends on:** Definition 5.1, Exercise 5.1

**Regime.** Standard normal density on the real line. No moment condition.

**Delivers.** Unit integral of the standard normal density.

**Statement.**
**Theorem 5.1** $\int _ {-\infty}^{\infty} \phi(x) d x=1$.

**Proof.** Not proved in source. The book says: "For the proof see Exercise 5.1."

**Note (addendum).** Mathematical completion (omitted proof of $\int _ {-\infty}^{\infty}\phi(x)\thinspace dx = 1$): Applying the smooth strictly increasing linear substitution $u = x/\sqrt{2}$ ($dx = \sqrt{2}\thinspace du$) on $ℝ$ and invoking the Gaussian integral `Theorem A.27` ($\int _ {-\infty}^{\infty}\exp(-u^{2})\thinspace du = \sqrt{\pi}$) gives $\int _ {-\infty}^{\infty}\phi(x)\thinspace dx = \frac{1}{\sqrt{2\pi}}\int _ {-\infty}^{\infty}\exp(-x^{2}/2)\thinspace dx = \frac{\sqrt{2}}{\sqrt{2\pi}}\int _ {-\infty}^{\infty}\exp(-u^{2})\thinspace du = \frac{1}{\sqrt{\pi}}\sqrt{\pi} = 1$ (`hansen_2022_econometrics :: Definition (5.2 standard normal distribution)`). Directly without `Theorem A.27`, Tonelli's theorem on $ℝ^{2}$ (Bass (2024, Theorem 11.3); `Theorem A.23`) and the polar $C^{\infty}$-diffeomorphism $(r, \theta) \mapsto (r\cos\theta, r\sin\theta)$ from $(0, \infty) \times (0, 2\pi)$ onto $ℝ^{2} \setminus \lbrace[0, \infty) \times \lbrace0\rbrace\rbrace$ (whose complement has two-dimensional Lebesgue measure zero) with Jacobian determinant $r \gt 0$ give $\bigl(\int _ {-\infty}^{\infty}\phi(x)\thinspace dx\bigr)^{2} = \frac{1}{2\pi}\int _ {ℝ^{2}}\exp(-(x^{2} + y^{2})/2)\thinspace dx\thinspace dy = \frac{1}{2\pi}\int _ {0}^{2\pi}\int _ {0}^{\infty}r\exp(-r^{2}/2)\thinspace dr\thinspace d\theta = \lim _ {R \to \infty}[-\exp(-r^{2}/2)] _ {0}^{R} = 1$, and ${\phi \gt 0}$ selects the positive square root.

**Note.** The book defers the proof to Exercise 5.1, which is marked UNVERIFIED (an exercise posed without a solution). Section 5.2 Univariate Normal. Source passage: Ch_05/Ch_05.md, lines 27-27; manuscript p. 113.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/UnivariateNormalAndMills.lean#L60-L64)
