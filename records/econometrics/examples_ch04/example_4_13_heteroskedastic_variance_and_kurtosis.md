[Econometrics: records](../README.md) / [`examples_ch04`](README.md)

### Example (4.13 heteroskedastic variance and kurtosis)

**Depends on:** Definition (4.13 homoskedastic covariance matrix estimator), Theorem 4.2

**Statement.**
If the estimator (4.35) is used but the regression error is heteroskedastic it is possible for $\widehat{𝑽} _ {\widehat{\beta}}^{0}$ to be quite biased for the correct covariance matrix $𝑽 _ {\widehat{\beta}}=\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝑫 𝑿\right)\left(𝑿^{\prime} 𝑿\right)^{-1}$. For example, suppose $k=1$ and $\sigma _ {i}^{2}=X _ {i}^{2}$ with $𝔼[X]=0$. The ratio of the true variance of the least squares estimator to the expectation of the variance estimator is

$$
    \frac{𝑽 _ {\widehat{\beta}}}{𝔼\left[\widehat{𝑽} _ {\widehat{\beta}}^{0} \mid 𝑿\right]}=\frac{\sum _ {i=1}^{n} X _ {i}^{4}}{\sigma^{2} \sum _ {i=1}^{n} X _ {i}^{2}} \simeq \frac{𝔼\left[X^{4}\right]}{\left(𝔼\left[X^{2}\right]\right)^{2}} \stackrel{\text { def }}{=} \kappa .
$$

(Notice that we use the fact that $\sigma _ {i}^{2}=X _ {i}^{2}$ implies $\sigma^{2}=𝔼\left[\sigma _ {i}^{2}\right]=𝔼\left[X^{2}\right]$.) The constant $\kappa$ is the standardized fourth moment (or kurtosis) of the regressor $X$ and can be any number greater than one. For example, if $X \sim \mathrm{\nobreakspace N}\left(0, \sigma^{2}\right)$ then $\kappa=3$, so the true variance $𝑽 _ {\widehat{\beta}}$ is three times larger than the expected homoskedastic estimator $\widehat{𝑽} _ {\widehat{\beta}}^{0}$. But $\kappa$ can be much larger. Take, for example, the variable *wage* in the CPS data set. It satisfies $\kappa=30$ so that if the conditional variance equals $\sigma _ {i}^{2}=X _ {i}^{2}$ then the true variance $𝑽 _ {\widehat{\beta}}$ is 30 times larger than the expected homoskedastic estimator $\widehat{𝑽} _ {\widehat{\beta}}^{0}$. While this is an extreme case the point is that the classic covariance matrix estimator (4.35) may be quite biased when the homoskedasticity assumption fails.

**Referenced equations:**

$$
    \widehat{𝑽} _ {\widehat{\beta}}^{0}=\left(𝑿^{\prime} 𝑿\right)^{-1} s^{2} . \qquad (4.35)
$$

**Note (addendum).** The first equality in the displayed ratio is only approximate. By (4.35) the expectation in the denominator equals (X′X)⁻¹ E[s² &#124; X], and under the example's heteroskedasticity E[s² &#124; X] = (n − k)⁻¹ Σ (1 − h_ii) σ_i² (from (4.30)), which is not σ²; the display writes σ² in its place. The large-sample conclusion that the ratio is approximately κ is unaffected.

**Note (addendum).** Mathematical completion: Assume i.i.d. draws (`Assumption 4.1`, `Assumption 4.2`) with $n \ge 2$, $k = 1$, $𝔼[X _ {i}] = 0$, $0 \lt 𝔼[X _ {i}^{4}] \lt \infty$ (so $0 \lt 𝔼[X _ {i}^{2}] \lt \infty$ and $\kappa := 𝔼[X^{4}]/(𝔼[X^{2}])^{2} \lt \infty$), and $\sigma _ {i}^{2} = X _ {i}^{2}$ (note Cauchy–Schwarz $(𝔼[X^{2}])^{2} \le 𝔼[X^{4}]$ implies ${\kappa \ge 1}$, with $\kappa = 1$ achieved by symmetric Rademacher $X \in \lbrace\pm 1\rbrace$ and ${\kappa \gt 1}$ whenever $X^{2}$ is nondegenerate). Beyond the finite-sample denominator approximation noted in the addendum, on $\lbrace\sum _ {i=1}^{n}X _ {i}^{2} \gt 0\rbrace$ the exact ratio is $\frac{𝑽 _ {\widehat{\beta}}}{𝔼[\widehat{𝑽} _ {\widehat{\beta}}^{0} \mid 𝑿]} = \frac{(n - 1)\sum _ {i=1}^{n}X _ {i}^{4}}{(\sum _ {i=1}^{n}X _ {i}^{2})^{2} - \sum _ {i=1}^{n}X _ {i}^{4}} = \frac{(1 - n^{-1})(n^{-1}\sum _ {i=1}^{n}X _ {i}^{4})}{(n^{-1}\sum _ {i=1}^{n}X _ {i}^{2})^{2} - n^{-2}\sum _ {i=1}^{n}X _ {i}^{4}} \xrightarrow{p} \frac{𝔼[X^{4}]}{(𝔼[X^{2}])^{2}} = \kappa$ as $n \to \infty$ by `Theorem 6.1` (WLLN) and `Theorem 6.6` (CMT), and for $X \sim \mathrm{N}(0, \sigma^{2})$, item 3 of `Theorem 5.1` gives $𝔼[X^{4}] = 3\sigma^{4}$ so $\kappa = 3$.

**Note.** Section 4.13 Covariance Matrix Estimation Under Homoskedasticity. Source passage: Ch_04/Ch_04.md, lines 815-821; manuscript p. 113.
