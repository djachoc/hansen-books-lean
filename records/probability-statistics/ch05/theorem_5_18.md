[Probability and Statistics: records](../README.md) / [`ch05`](README.md)

### Theorem 5.18

**Depends on:** Definition 5.4, Theorem 3.2

**Regime.** Multivariate standard normal vector with r coordinates. No additional moment condition is stated.

**Delivers.** Central chi-square law with r degrees of freedom for the sum of squares.

**Statement.**
**Theorem 5.18** Let $Z \sim \mathrm{\nobreakspace N}\left(0, 𝑰 _ {r}\right)$ be multivariate standard normal. Then $Z^{\prime} Z \sim \chi _ {r}^{2}$.

**Proof.**
The MGF of $Z^{\prime} Z$ is

$$
    \begin{aligned}
    𝔼\left[\exp \left(t Z^{\prime} Z\right)\right] & =\int _ {ℝ^{r}} \exp \left(t x^{\prime} x\right) \frac{1}{(2 \pi)^{r / 2}} \exp \left(-\frac{x^{\prime} x}{2}\right) d x \cr
    & =\int _ {ℝ^{r}} \frac{1}{(2 \pi)^{r / 2}} \exp \left(-\frac{x^{\prime} x}{2}(1-2 t)\right) d x \cr
    & =(1-2 t)^{-r / 2} \int _ {ℝ^{r}} \frac{1}{(2 \pi)^{r / 2}} \exp \left(-\frac{u^{\prime} u}{2}\right) d u \cr
    & =(1-2 t)^{-r / 2} . \qquad (5.2)
    \end{aligned}
$$

The third equality uses the change of variables $u=(1-2 t)^{1 / 2} x$ and the final equality is the normal probability integral. The MGF (5.2) equals the MGF of $\chi _ {r}^{2}$ from Theorem 3.2. Thus $Z^{\prime} Z \sim \chi _ {r}^{2}$.

**Note (addendum).** Mathematical completion: Assumes integer dimension $r \ge 1$, and the MGF derivation holds specifically on the half-line $t \lt 1/2$ (for $t \ge 1/2$, $1 - 2t \le 0$ and $𝔼[\exp(tZ'Z)] = +\infty$; Gupta and Nagar (1999, Theorem 2.3.13); `hansen_2022_econometrics :: Theorem 5.3`). For every $t \lt 1/2$, $1 - 2t \gt 0$ so $x \mapsto u = (1 - 2t)^{1/2}x$ is a linear $C^{\infty}$ diffeomorphism of $ℝ^{r}$ onto $ℝ^{r}$ with inverse $x = (1 - 2t)^{-1/2}u$ and Jacobian $\vert\det((1 - 2t)^{-1/2}𝑰 _ {r})\vert = (1 - 2t)^{-r/2}$, while $\int _ {ℝ^{r}}(2\pi)^{-r/2}\exp(-u'u/2)\thinspace du = 1$ by `Result (5.7 product density of independent standard normals)` and `Theorem 5.1`. Because $M _ {Z'Z}(t) = (1 - 2t)^{-r/2}$ coincides with the $\chi _ {r}^{2}$ MGF (`Theorem 3.2`) throughout the open neighborhood $(-1/2, 1/2)$ of $t = 0$, `Result (2.23 MGF characterizes the distribution)` yields $Z'Z \sim \chi _ {r}^{2}$. As a key statistical application (`Theorem 6.12`, `Result (6.19 independence of residuals and sample mean)`), for i.i.d. $X _ {1}, \dots, X _ {n} \sim \mathrm{N}(\mu, \sigma^{2})$ ($n \ge 2, \sigma \gt 0$) with $Z _ {i} = (X _ {i} - \mu)/\sigma$, choosing an orthogonal Helmert matrix $𝑯 = [n^{-1/2}𝟏 _ {n},\thinspace 𝑯 _ {2}']' \in ℝ^{n \times n}$ ($𝑯 _ {2}𝟏 _ {n} = 𝟎$, $𝑯 _ {2}𝑯 _ {2}' = 𝑰 _ {n-1}$; Gupta and Nagar (1999, Theorem 3.3.6)) maps $Z \sim \mathrm{N}(𝟎, 𝑰 _ {n})$ to $U = 𝑯Z \sim \mathrm{N}(𝟎, 𝑰 _ {n})$ (`Theorem 5.15`), so $U _ {1} = \sqrt{n}\bar{Z} _ {n} \sim \mathrm{N}(0, 1)$ and $U _ {(2)} = 𝑯 _ {2}Z \sim \mathrm{N}(𝟎, 𝑰 _ {n-1})$ are independent (`Theorem 5.13`) and $(n - 1)s^{2}/\sigma^{2} = Z'(𝑰 _ {n} - \frac{1}{n}𝟏 _ {n}𝟏 _ {n}')Z = U _ {(2)}'U _ {(2)} \sim \chi _ {n-1}^{2}$ is independent of $\bar{X} _ {n}$ (with multivariate Wishart counterpart in `hansen_2022_econometrics :: Theorem 11.10`).

**Note.** Section 5.9 Chi-Square, t, F, and Cauchy Distributions. Source passage: Ch_05/Ch_05.md, lines 305-305; proof lines 564-575; manuscript p. 119.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/QuadraticFormsAndRatios.lean#L25-L48). Also: [`theorem_5_18_multivariate`](../../../lean/Hansen_PSE/Ch05/QuadraticFormsAndRatios.lean#L50-L62)
