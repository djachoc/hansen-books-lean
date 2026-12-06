[Probability and Statistics: records](../README.md) / [`ch05`](README.md)

### Result (5.7 product density of independent standard normals)

**Depends on:** Definition 5.1

**Regime.** Independent, identically distributed standard normal coordinates. No additional moment condition is stated.

**Delivers.** Product form and quadratic-form expression for the joint density.

**Statement.**

$$
    \begin{aligned}
    f\left(x _ {1}, \ldots, x _ {m}\right) & =f\left(x _ {1}\right) f\left(x _ {2}\right) \cdots f\left(x _ {m}\right) \cr
    & =\prod _ {i=1}^{m} \frac{1}{\sqrt{2 \pi}} \exp \left(-\frac{x _ {i}^{2}}{2}\right) \cr
    & =\frac{1}{(2 \pi)^{m / 2}} \exp \left(-\frac{1}{2} \sum _ {i=1}^{m} \mkern0mu x _ {i}^{2}\right) \cr
    & =\frac{1}{(2 \pi)^{m / 2}} \exp \left(-\frac{x^{\prime} x}{2}\right) .
    \end{aligned}
$$

**Proof.**
Let $\left\lbrace Z _ {1}, Z _ {2}, \ldots, Z _ {m}\right\rbrace$ be i.i.d. $\mathrm{N}(0,1)$. Since the $Z _ {i}$ are mutually independent the joint density is the product of the marginal densities, equalling

$$
    \begin{aligned}
    f\left(x _ {1}, \ldots, x _ {m}\right) & =f\left(x _ {1}\right) f\left(x _ {2}\right) \cdots f\left(x _ {m}\right) \cr
    & =\prod _ {i=1}^{m} \frac{1}{\sqrt{2 \pi}} \exp \left(-\frac{x _ {i}^{2}}{2}\right) \cr
    & =\frac{1}{(2 \pi)^{m / 2}} \exp \left(-\frac{1}{2} \sum _ {i=1}^{m} \mkern0mu x _ {i}^{2}\right) \cr
    & =\frac{1}{(2 \pi)^{m / 2}} \exp \left(-\frac{x^{\prime} x}{2}\right) .
    \end{aligned}
$$

This is called the multivariate standard normal density.

**Note (addendum).** Mathematical completion: Assumes integer dimension $m \ge 1$ and $x = (x _ {1}, \dots, x _ {m})' \in ℝ^{m}$; in the first line of the display each marginal density $f(x _ {i})$ is $\phi(x _ {i})$ from `Definition 5.1`. By mutual independence of $Z _ {1}, \dots, Z _ {m}$ and Tonelli's theorem on $ℝ^{m}$ (Bass (2024, Theorem 11.3); `Theorem A.23`), the joint law $\bigotimes _ {i=1}^{m}ℙ _ {Z _ {i}}$ is absolutely continuous with respect to $m$-dimensional Lebesgue measure with Radon–Nikodym density $\prod _ {i=1}^{m}\phi(x _ {i}) = (2\pi)^{-m/2}\exp(-x'x/2)$, which integrates to $\prod _ {i=1}^{m}\bigl(\int _ {-\infty}^{\infty}\phi(x _ {i})\thinspace dx _ {i}\bigr) = 1$ by `Theorem 5.1` (`hansen_2022_econometrics :: Definition (5.3 multivariate standard normal distribution)`).

**Note.** The section derives the displayed identity from independence and calls the resulting function the multivariate standard normal density. The proof range includes the complete multiplication. Section 5.7 Multivariate Normal. Source passage: Ch_05/Ch_05.md, lines 199-206; proof lines 197-208; manuscript p. 117.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/MultivariateNormal.lean#L40-L71). Also: [`stdGaussian_eq_withDensity_euclidean`](../../../lean/Hansen_PSE/Ch05/MultivariateNormal.lean#L73-L92)
