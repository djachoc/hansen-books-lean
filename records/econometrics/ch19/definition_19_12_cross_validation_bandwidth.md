[Econometrics: records](../README.md) / [`ch19`](README.md)

### Definition (19.12 cross-validation bandwidth)

**Depends on:** Definition (19.12 cross-validation criterion)

**Statement.**
The cross-validation bandwidth $h _ {\mathrm{cv}}$ is the value which minimizes $\mathrm{CV}(h)$

$$
    h _ {\mathrm{cv}}=\underset{h \geq h _ {\ell}}{\mathop{\mathrm{argmin}}\nolimits} \mathrm{CV}(h) \qquad (19.13)
$$

for some $h _ {\ell}\gt0$. The restriction $h \geq h _ {\ell}$ can be imposed so that $\mathop{\mathrm{CV}}\nolimits(h)$ is not evaluated over unreasonably small bandwidths.

There is not an explicit solution to the minimization problem (19.13), so it must be solved numerically. One method is grid search. Create a grid of values for $h$, e.g. $\left[h _ {1}, h _ {2}, \ldots, h _ {J}\right]$, evaluate $\mathrm{CV}\left(h _ {j}\right)$ for $j=1, \ldots, J$, and set

$$
    h _ {\mathrm{cv}}=\underset{h \in\left[h _ {1}, h _ {2}, \ldots, h _ {J}\right]}{\mathop{\mathrm{argmin}}\nolimits} \mathrm{CV}(h) .
$$

**Note (addendum).** Mathematical completion (attainment and asymptotic optimality of $h _ {\mathrm{cv}}$): When $K$ is continuous with $K(0) \gt 0$ (e.g., Gaussian or Epanechnikov) and $w _ {ii}(h) \lt 1$ for all $h \ge h _ {\ell} \gt 0$, $h \mapsto \mathrm{CV}(h)$ is continuous on $[h _ {\ell}, \infty)$ and converges as $h \to \infty$ to the finite leave-one-out parametric limit ($n^{-1}\sum _ {i=1}^{n}(Y _ {i} - \bar{Y} _ {-i})^{2}w(X _ {i})$ for NW, or the linear OLS PRESS statistic for LL), so $\mathrm{CV}(h)$ extends continuously to the compactified interval $[h _ {\ell}, \infty]$ and always attains at least one global minimum $h _ {\mathrm{cv}} \in [h _ {\ell}, \infty]$ (note $\mathrm{CV}(h)$ is generally non-convex and can have multiple local minima, so golden-section search requires unimodality verification on a diagnostic grid). Beyond unbiased expectation (`Theorem 19.7`), Härdle and Marron (1985, Theorem 1) prove strong asymptotic optimality: if $w \ge 0$ is bounded and compactly supported with $\inf _ {x \in \mathop{\mathrm{supp}}\nolimits(w)} f(x) \gt 0$, $m$ and $f$ are Hölder continuous, $\sup _ {x}𝔼[\vert Y\vert^{k} \mid X = x] \lt \infty$ ($k \ge 1$), $K$ is Hölder continuous, and $h$ is searched over $H _ {n} = [\underline{h} _ {n}, \overline{h} _ {n}]$ with $C^{-1}n^{\delta - 1/d} \le \underline{h} _ {n} \lt \overline{h} _ {n} \le C n^{-\delta}$ (${\delta \gt 0}$), then $\frac{\int(\widehat{m}(x, h _ {\mathrm{cv}}) - m(x))^{2}f(x)w(x)\thinspace dx}{\inf _ {h \in H _ {n}}\int(\widehat{m}(x, h) - m(x))^{2}f(x)w(x)\thinspace dx} \overset{\mathrm{a.s.}\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} 1$ (and likewise for averaged and conditional MISE). Under $C^{2}$ smoothness with $\bar{B} \gt 0$ (`Li and Racine (2007, Theorem 2.3)`; `Härdle, Hall, and Marron (1988, Theorem 1)`), $n^{1/5}h _ {\mathrm{cv}} \xrightarrow{p} (R _ {K}\bar{\sigma}^{2}/(4\bar{B}))^{1/5}$ at $d = 1$, with slow relative convergence rate $(h _ {\mathrm{cv}} - h _ {0})/h _ {0} = O _ {p}(n^{-1/10})$ explaining the notable sample-to-sample variability of $h _ {\mathrm{cv}}$.

**Note.** When $\mathrm{CV}(h)$ is decreasing for large $h$ so that $h _ {\mathrm{cv}} = \infty$, the nonparametric estimator simplifies to its full-sample limit ($\bar{Y}$ for Nadaraya-Watson and full-sample linear OLS $\widehat{\alpha} + \widehat{\beta} x$ for local linear regression). Section 19.12 Cross-Validation Bandwidth Selection. Source passage: Ch_19/Ch_19.md, lines 515-527; manuscript p. 686.

**Note (references).** (1) Härdle, W. and J. S. Marron (1985), "Optimal bandwidth selection in nonparametric regression function estimation," The Annals of Statistics, 13(4), 1465-1481. · [DOI 10.1214/aos/1176349748](https://doi.org/10.1214/aos/1176349748) (2) Härdle, W., P. Hall and J. S. Marron (1988), "How far are automatically chosen regression smoothing parameters from their optimum?" Journal of the American Statistical Association, 83(401), 86-95. · [DOI 10.1080/01621459.1988.10478568](https://doi.org/10.1080/01621459.1988.10478568) (3) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics)
