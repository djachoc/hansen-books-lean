[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Definition (2.26 positive and negative half-line integrals)

**Depends on:** Definition 2.7, Definition 2.13

**Statement.**
Define the Riemann-Stieltijes integrals

$$
    \begin{aligned}
    & I _ {1}=\int _ {0}^{\infty} x d F(x)  \qquad (2.8)
    \end{aligned}
$$

$$
    \begin{aligned}
    & I _ {2}=\int _ {-\infty}^{0} x d F(x). \qquad (2.9)
    \end{aligned}
$$

The integral $I _ {1}$ is the integral over the positive real line and the integral $I _ {2}$ is the integral over the negative real line. The number $I _ {1}$ can be 0, positive, or positive infinity. The number $I _ {2}$ can be 0, negative, or negative infinity.

**Note (addendum).** Mathematical completion: Writing both $\int _ {0}^{\infty}x\thinspace dF(x)$ and $\int _ {-\infty}^{0}x\thinspace dF(x)$ with closed endpoint ${0}$ avoids double-counting a point mass $ℙ[X = 0] \gt 0$ only because the integrand $x$ vanishes at ${0}$ ($0\cdot ℙ[X = 0] = 0$; for a general integrand $g(x)$ with $g(0) \ne 0$, one must split into $(0, \infty)$ and $(-\infty, 0]$). In measure theory and Mathlib, $I _ {1}$ and $I _ {2}$ are expressed without endpoint ambiguity via the Borel-measurable positive and negative parts $X^{+} := \max(X, 0) \ge 0$ and $X^{-} := \max(-X, 0) \ge 0$ (Bass (2024, Proposition 5.7), with $X = X^{+} - X^{-}$ and $\vert X\vert = X^{+} + X^{-}$) as $I _ {1} = 𝔼[X^{+}] \in [0, \infty]$ and $I _ {2} = -𝔼[X^{-}] \in [-\infty, 0]$.

**Note.** Section 2.26 Expectation: Mathematical Details. Source passage: Ch_02/Ch_02.md, lines 1363-1377; manuscript p. 52.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.
