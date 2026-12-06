[Probability and Statistics: records](../README.md) / [`ch17`](README.md)

### Definition (17.10 derivative roughness estimator)

**Depends on:** Definition (17.10 integrated squared density derivative), Definition (17.3 kernel density estimator), Definition (17.3 common normalized kernels)

**Statement.**
Let $\widehat{f}(x)=\left(n b _ {m}\right)^{-1} \sum _ {i=1}^{n} \phi\left(\left(X _ {i}-x\right) / b _ {m}\right)$ be a kernel density estimator using the Gaussian kernel and bandwidth $b _ {m}$. An estimator of $f^{(2 m)}(x)$ is

$$
    \widehat{f}^{(2 m)}(x)=\frac{1}{n b _ {m}^{2 m+1}} \sum _ {i=1}^{n} \phi^{(2 m)}\left(\frac{X _ {i}-x}{b _ {m}}\right) .
$$

A nonparametric estimator of $S _ {m}$ is

$$
    \widehat{S} _ {m}\left(b _ {m}\right)=\frac{(-1)^{m}}{n} \sum _ {i=1}^{n} \widehat{f}^{(2 m)}\left(X _ {i}\right)=\frac{(-1)^{m}}{n^{2} b _ {m}^{2 m+1}} \sum _ {i=1}^{n} \sum _ {j=1}^{n} \phi^{(2 m)}\left(\frac{X _ {i}-X _ {j}}{b _ {m}}\right) .
$$

**Note (addendum).** Mathematical completion: Requires $n \ge 1$ and $b _ m \gt 0$. Differentiating $\widehat{f}(x) = (n b _ m)^{-1}\sum _ {i=1}^n \phi((X _ i - x)/b _ m)$ ${2}m$ times with respect to $x$ via `Theorem A.9` and `Theorem A.11` produces $(-1/b _ m)^{2m} = +b _ m^{-2m}$ with no sign flip because ${2}m$ is even (whereas odd-order derivative estimators acquire a minus sign), and $\phi^{(2m)}(-u) = \phi^{(2m)}(u)$ makes the double sum symmetric in $(i, j)$ (Jones and Sheather (1991)). Moreover, writing the $\mathrm{N}(0, b _ m^2)$ kernel $b _ m^{-1}\phi((x - y)/b _ m)$ as the Gaussian semigroup convolution $\int _ {-\infty}^\infty \eta^{-1}\phi((x - t)/\eta)\eta^{-1}\phi((y - t)/\eta)\thinspace dt$ of two $\mathrm{N}(0, \eta^2)$ densities with $\eta := b _ m / \sqrt{2}$ (`Theorem 5.15`), differentiating under the integral sign (`Theorem A.22`), and integrating by parts $m$ times (`Theorem A.21` and `Theorem A.23`) yields the exact algebraic identity $\widehat{S} _ m(b _ m) = \int _ {-\infty}^\infty \bigl(\widehat{f} _ {b _ m/\sqrt{2}}^{(m)}(t)\bigr)^2\thinspace dt \gt 0$, proving that $\widehat{S} _ m(b _ m)$ is strictly positive on *every* sample $(X _ 1, \dots, X _ n) \in ℝ^n$ for every integer $m \ge 0$ and every $b _ m \gt 0$.

**Note.** The preceding integration-by-parts identity motivates averaging the estimated even derivative at the sample observations. Section 17.10 Sheather-Jones Bandwidth. Source passage: Ch_17/Ch_17.md, lines 428-438; manuscript p. 347.

**Note (references).** (1) Jones, M. C. and S. J. Sheather (1991): “Using non-stochastic terms to advantage in kernel-based estimation of integrated squared density derivatives,” *Statistics and Probability Letters*, 11, 511-514. · [DOI 10.1016/0167-7152(91)90116-9](https://doi.org/10.1016/0167-7152%2891%2990116-9)
