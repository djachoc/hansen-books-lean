[Probability and Statistics: records](../README.md) / [`examples_ch08`](README.md)

### Example (Section 8.10 delta method examples)

**Depends on:** Theorem 8.3, Theorem 8.5, Theorem 8.8

**Statement.**
For univariate $X$ with finite variance, $\sqrt{n}\left(\bar{X} _ {n}-\mu\right) \xrightarrow[d]{ } \mathrm{N}\left(0, \sigma^{2}\right)$. The Delta Method implies the following results.

1. $\sqrt{n}\left(\bar{X} _ {n}^{2}-\mu^{2}\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0,(2 \mu)^{2} \sigma^{2}\right)$.
2. $\sqrt{n}\left(\exp \left(\bar{X} _ {n}\right)-\exp (\mu)\right) \xrightarrow[d]{ } \mathrm{N}\left(0, \exp (2 \mu) \sigma^{2}\right)$.
3. For $X\gt0, \sqrt{n}\left(\log \left(\bar{X} _ {n}\right)-\log (\mu)\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, \frac{\sigma^{2}}{\mu^{2}}\right)$.

For bivariate $X$ and $Y$ with finite variances,

$$
    \sqrt{n}\binom{\bar{X} _ {n}-\mu _ {X}}{\bar{Y} _ {n}-\mu _ {Y}} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0, \Sigma) .
$$

The Delta Method implies the following results.

1. $\sqrt{n}\left(\bar{X} _ {n} \bar{Y} _ {n}-\mu _ {X} \mu _ {Y}\right) \xrightarrow[d]{ } \mathrm{N}\left(0, h^{\prime} \Sigma h\right)$ where $h=\binom{\mu _ {Y}}{\mu _ {X}}$.
2. If $\mu _ {Y} \neq 0, \sqrt{n}\left(\frac{\bar{X} _ {n}}{\bar{Y} _ {n}}-\frac{\mu _ {X}}{\mu _ {Y}}\right) \xrightarrow[d]{ } \mathrm{N}\left(0, h^{\prime} \Sigma h\right)$ where $h=\binom{1 / \mu _ {Y}}{-\mu _ {X} / \mu _ {Y}^{2}}$.
3. $\sqrt{n}\left(\bar{X} _ {n}^{2}+\bar{X} _ {n} \bar{Y} _ {n}-\left(\mu _ {X}^{2}+\mu _ {X} \mu _ {Y}\right)\right) \xrightarrow[d]{ } \mathrm{N}\left(0, h^{\prime} \Sigma h\right)$ where $h=\binom{2 \mu _ {X}+\mu _ {Y}}{\mu _ {X}}$.

**Note (addendum).** Mathematical completion: Assume i.i.d. observations $X _ 1, \dots, X _ n$ in the univariate list ($𝔼[X^2] \lt \infty$) and i.i.d. pairs $(X _ 1, Y _ 1), \dots, (X _ n, Y _ n)$ in the bivariate list ($𝔼[X^2] \lt \infty$ and $𝔼[Y^2] \lt \infty$, so $𝔼\Vert(X, Y)\Vert^2 \lt \infty$ in `Theorem 8.5`). In univariate item 1 ($h _ 1(u) = u^2$, $h _ 1^{\prime}(\mu) = 2\mu$), the $\sqrt{n}$-limit degenerates to ${0}$ when $\mu = 0$ (where $n\bar{X} _ n^2 \xrightarrow{d} \sigma^2\chi _ 1^2$; `Result (8.9 scalar delta method)`); in item 2 ($h _ 2(u) = e^u$, $h _ 2^{\prime}(\mu) = e^\mu$), $e^{2\mu}\sigma^2 \gt 0$ whenever $\sigma^2 \gt 0$; in item 3 ($h _ 3(u) = \log u$, $h _ 3^{\prime}(\mu) = 1/\mu$), `Theorem 8.8` asymptotically requires only $\mu = 𝔼[X] \gt 0$ (extending $\log$ Borel-measurably to $ℝ$), whereas the printed condition $X \gt 0$ a.s. additionally guarantees ${\mu \gt 0}$ and $\bar{X} _ n \gt 0$ a.s. for every finite $n \ge 1$. In the bivariate list, note that $h$ denotes the evaluated gradient $𝑯(\mu _ X, \mu _ Y) = \nabla g(\mu _ X, \mu _ Y) \in ℝ^2$ rather than the transformation $g$ itself: for $g _ 1(u, v) = u v$, $\nabla g _ 1 = (v, u)^{\prime}$ gives $h^{\prime}\boldsymbol{\Sigma}h = \mu _ Y^2\sigma _ X^2 + 2\mu _ X\mu _ Y\sigma _ {XY} + \mu _ X^2\sigma _ Y^2$ (degenerate at $\mu _ X = \mu _ Y = 0$); for $g _ 2(u, v) = u/v$ ($\mu _ Y \ne 0$, with $ℙ(\bar{Y} _ n = 0) \to 0$; cf. `hansen_2022_econometrics :: Definition (7.10 plug-in derivative matrix)`), $\nabla g _ 2 = (v^{-1}, -uv^{-2})^{\prime}$ gives $h^{\prime}\boldsymbol{\Sigma}h = \mu _ Y^{-4}(\mu _ Y^2\sigma _ X^2 - 2\mu _ X\mu _ Y\sigma _ {XY} + \mu _ X^2\sigma _ Y^2)$; and for $g _ 3(u, v) = u^2 + u v$, $\nabla g _ 3 = (2u + v, u)^{\prime}$ (degenerate at $\mu _ X = \mu _ Y = 0$).

**Note.** In the bivariate display Σ denotes the covariance matrix of (X,Y), as in the multivariate CLT. Section 8.10 Examples. Source passage: Ch_08/Ch_08.md, lines 248-264; manuscript p. 171-172.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
