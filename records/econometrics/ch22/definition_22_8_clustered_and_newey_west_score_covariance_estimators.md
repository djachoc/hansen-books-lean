[Econometrics: records](../README.md) / [`ch22`](README.md)

### Definition (22.8 clustered and Newey-West score covariance estimators)

**Depends on:** Definition (22.8 sandwich covariance matrix estimator)

**Statement.**
For clustered and time-series observations the estimator $\widehat{𝑸}$ is unaltered but the estimator $\widehat{\Omega}$ changes. For clustered samples it is

$$
    \widehat{\Omega}=\frac{1}{n} \sum _ {g=1}^{G}\left(\sum _ {\ell=1}^{n _ {g}} \widehat{\psi} _ {\ell g}\right)\left(\sum _ {\ell=1}^{n _ {g}} \widehat{\psi} _ {\ell g}\right)^{\prime} .
$$

For time-series data the estimator $\widehat{\Omega}$ is unaltered if the scores $\psi _ {i}$ are serially uncorrelated (which occurs when a model is dynamically correctly specified). Otherwise a Newey-West covariance matrix estimator can be used and equals

$$
    \widehat{\Omega}=\sum _ {\ell=-M}^{M}\left(1-\frac{\vert\ell\vert}{M+1}\right) \frac{1}{n} \sum _ {1 \leq t-\ell \leq n} \widehat{\psi} _ {t-\ell} \widehat{\psi} _ {t}^{\prime} .
$$

**Note (addendum).** Mathematical completion: Both estimators preserve finite-sample positive semidefiniteness: the clustered estimator $\widehat{\Omega} _ {\mathrm{cl}} = n^{-1}\sum _ {g=1}^{G}\widehat{s} _ {g}\widehat{s} _ {g}^{\prime}$ ($\widehat{s} _ {g} = \sum _ {\ell=1}^{n _ {g}}\widehat{\psi} _ {\ell g}$, $n = \sum _ {g=1}^{G}n _ {g}$) is a sum of outer products ($\widehat{\Omega} _ {\mathrm{cl}} \ge 0$ for every $G \ge 1$), and the Newey–West Bartlett estimator $\widehat{\Omega} _ {\mathrm{NW}}$ (where for each lag $\ell \in \lbrace-M, \dots, M\rbrace$ the inner sum runs over $t \in \lbrace1, \dots, n\rbrace$ with $1 \le t - \ell \le n$, i.e., $\max(1, 1 + \ell) \le t \le \min(n, n + \ell){}$) satisfies $c^{\prime}\widehat{\Omega} _ {\mathrm{NW}}c = \int _ {-\pi}^{\pi} \frac{1}{2\pi(M+1)}\bigl\vert\frac{\sin((M+1)\omega/2)}{\sin(\omega/2)}\bigr\vert^{2}\bigl\vert n^{-1/2}\sum _ {t=1}^{n}(c^{\prime}\widehat{\psi} _ {t})e^{-i\omega t}\bigr\vert^{2}d\omega \ge 0$ for all $c \in ℝ^{k}$ and integer $M \ge 0$. Consistency of $\widehat{\Omega} _ {\mathrm{cl}}$ for the cluster-sum variance $\lim _ {n\to\infty}n^{-1}\sum _ {g=1}^{G}𝔼[s _ {g}s _ {g}^{\prime}]$ requires independent clusters with $G \to \infty$ and non-dominating cluster sizes (e.g., $(\max _ {1\le g\le G} n _ {g}^{2})/n \to 0$ under uniform $L^{2+\delta}$ score bounds; Hansen and Lee (2019)), while consistency of $\widehat{\Omega} _ {\mathrm{NW}}$ for the long-run score covariance $\sum _ {\ell=-\infty}^{\infty}𝔼[\psi _ {t-\ell}\psi _ {t}^{\prime}]$ under stationary mixing/weakly dependent data requires $M \to \infty$ and $M/n^{1/3} \to 0$ (Newey and West (1987); see also Chapter 14).

**Note.** Section 22.8 Covariance Matrix Estimation. Source passage: Ch_22/Ch_22.md, lines 283-293; manuscript p. 768.

**Note (references).** (1) Hansen, Bruce E. and Seojeong Lee (2019): “Asymptotic Theory for Clustered Samples,” *Journal of Econometrics*, 210, 268-290. · [DOI 10.1016/j.jeconom.2019.02.001](https://doi.org/10.1016/j.jeconom.2019.02.001) (2) Newey, Whitney K. and Kenneth D. West (1987b): “A simple positive semi-definite, heteroskedasticity and autocorrelation consistent covariance matrix,” *Econometrica*, 55, 703-708. · [DOI 10.2307/1913610](https://doi.org/10.2307/1913610)
