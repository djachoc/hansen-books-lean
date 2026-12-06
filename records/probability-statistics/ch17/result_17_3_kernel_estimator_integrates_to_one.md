[Probability and Statistics: records](../README.md) / [`ch17`](README.md)

### Result (17.3 kernel estimator integrates to one)

**Depends on:** Definition (17.3 kernel density estimator), Definition 17.1

**Regime.** Deterministic given the observations, positive bandwidth and a nonnegative kernel of integral one.

**Delivers.** Nonnegativity and unit integral of the estimated density.

**Statement.**
The kernel density estimator (17.2) is a valid density function. Specifically, it is non-negative and integrates to one.

**Referenced equations:**

$$
    \widehat{f}(x)=\frac{1}{n h} \sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) . \qquad (17.2)
$$

**Proof.**
To see the latter point,

$$
    \int _ {-\infty}^{\infty} \widehat{f}(x) d x=\frac{1}{n h} \sum _ {i=1}^{n} \int _ {-\infty}^{\infty} K\left(\frac{X _ {i}-x}{h}\right) d x=\frac{1}{n} \sum _ {i=1}^{n} \int _ {-\infty}^{\infty} K(u) d u=1
$$

where the second equality makes the change-of-variables $u=\left(X _ {i}-x\right) / h$ and the final uses Definition 17.1.3.

**Note (addendum).** Mathematical completion: For any fixed realization $(X _ 1, \dots, X _ n) \in ℝ^n$, $n \ge 1$, and $h \gt 0$, item 1 of `Definition 17.1` ($K(u) \ge 0$ for all $u \in ℝ$) implies $(nh)^{-1}K((X _ i - x)/h) \ge 0$ for each $i = 1, \dots, n$, so $\widehat{f}(x) \ge 0$ for all $x \in ℝ$. Moving $\int _ {-\infty}^\infty$ inside the finite sum $\sum _ {i=1}^n$ holds by finite linearity of the Lebesgue integral (`Theorem A.17` and Bass (2024, Theorem 7.4)). In the change of variables $u = (X _ i - x)/h$ for fixed $X _ i \in ℝ$ and $h \gt 0$, note that $dx = -h\thinspace du$ reverses the orientation of integration: as $x$ ranges from $-\infty$ to $+\infty$, $u$ ranges from $+\infty$ to $-\infty$, so $\frac{1}{h}\int _ {-\infty}^\infty K\negthinspace\left(\frac{X _ i - x}{h}\right)dx = \int _ {+\infty}^{-\infty} K(u)(-du) = \int _ {-\infty}^\infty K(u)\thinspace du = 1$ by Lebesgue translation-dilation invariance with Jacobian $\vert dx/du\vert = h$ and item 3 of `Definition 17.1` (even without requiring symmetry of $K$). Consequently, $\widehat{F}(x) := \int _ {-\infty}^x \widehat{f}(t)\thinspace dt = \frac{1}{n}\sum _ {i=1}^n G\negthinspace\left(\frac{x - X _ i}{h}\right)$ with kernel CDF $G(v) := \int _ {-\infty}^v K(u)\thinspace du$ defines a valid continuous cumulative distribution function on $ℝ$ (`Definition 2.7`; see Li and Racine (2007, Theorem 1.2) for its $n^{-1}$ variance and second-order deficiency properties).

**Note.** The integral calculation immediately follows the claim. Its final equality uses item 3 of Definition 17.1. Section 17.3 Kernel Density Estimator. Source passage: Ch_17/Ch_17.md, lines 92-92; proof lines 93-99; manuscript p. 340.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch17/KernelBasicsAndBiasVariance.lean#L283-L326)
