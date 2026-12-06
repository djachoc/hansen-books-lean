[Econometrics: records](../README.md) / [`ch15`](README.md)

### Definition (15.9 VAR least squares estimator)

**Depends on:** Definition (15.8 VAR multivariate regression notation)

**Statement.**
From Chapter 11 the systems estimator of a multivariate regression is least squares. The estimator can be written as

$$
    \widehat{𝑨}=\left(\sum _ {t=1}^{n} X _ {t} X _ {t}^{\prime}\right)^{-1}\left(\sum _ {t=1}^{n} X _ {t} Y _ {t}^{\prime}\right) .
$$

Alternatively, the coefficient estimator for the $j^{t h}$ equation is

$$
    \widehat{a} _ {j}=\left(\sum _ {t=1}^{n} X _ {t} X _ {t}^{\prime}\right)^{-1}\left(\sum _ {t=1}^{n} X _ {t} Y _ {j t}\right) .
$$

The least squares residual vector is $\widehat{e} _ {t}=Y _ {t}-\widehat{𝑨}^{\prime} X _ {t}$. The estimator of the covariance matrix is

$$
    \widehat{\Sigma}=\frac{1}{n} \sum _ {t=1}^{n} \widehat{e} _ {t} \widehat{e} _ {t}^{\prime} . \qquad (15.8)
$$

**Referenced equations:**

$$
    Y _ {t}=𝑨^{\prime} X _ {t}+e _ {t} . \qquad (15.5)
$$

$$
    \Sigma=𝔼\left[e _ {t} e _ {t}^{\prime}\right] . \qquad (15.6)
$$

**Note (addendum).** Mathematical completion: Computing $\widehat{𝑨}$ over $t = 1, \dots, n$ requires observing $p$ pre-sample initial vectors $(Y _ {1-p}, \dots, Y _ 0)$ together with $(Y _ 1, \dots, Y _ n)$ ($n + p$ total time periods) and requires nonsingularity of $𝑿^{\prime}𝑿 = \sum _ {t=1}^n X _ t X _ t^{\prime} \gt 0$ ($\mathop{\mathrm{rank}}\nolimits(𝑿) = mp + 1$, necessitating $n \ge mp + 1$). The residual covariance $\widehat{\Sigma} = \frac{1}{n}\widehat{𝑬}^{\prime}\widehat{𝑬}$ ($\widehat{𝑬} = (𝑰 _ n - 𝑷 _ {𝑿})𝒀$) is always symmetric positive semidefinite ($\widehat{\Sigma} \ge 0$), and strictly positive definite ($\widehat{\Sigma} \gt 0$, required for $\mathop{\mathrm{logdet}}\nolimits\widehat{\Sigma}$ in AIC and $\mathop{\mathrm{chol}}\nolimits(\widehat{\Sigma})$ in OIRFs) iff $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑬}) = m$, which requires $n - (mp + 1) \ge m$, i.e., $n \ge m(p + 1) + 1$. Because every equation shares the identical design matrix $𝑿$, equation-by-equation OLS coincides identically in every finite sample with systems GLS / SUR for *any* positive definite ${\Sigma \gt 0}$ and with the conditional Gaussian MLE: $(\Sigma^{-1} \otimes 𝑿^{\prime}𝑿)^{-1}(\Sigma^{-1} \otimes 𝑿^{\prime})\mathop{\mathrm{vec}}\nolimits(𝒀) = (𝑰 _ m \otimes (𝑿^{\prime}𝑿)^{-1}𝑿^{\prime})\mathop{\mathrm{vec}}\nolimits(𝒀) = \mathop{\mathrm{vec}}\nolimits(\widehat{𝑨})$ by Kronecker mixed-product inversion (`Theorem A.7`, Zyskind (1967, Theorem 1), Lütkepohl (2005, Proposition 3.4)). Unlike classical strictly exogenous regression, however, lagged dependent regressors violate $𝔼[e _ t \mid 𝑿] = 0$, inducing a nonzero finite-sample bias $𝔼[\widehat{𝑨}] - 𝑨 = O(n^{-1})$ (Pope (1990, Theorem 2) for a $\mathop{\mathrm{VAR}}\nolimits(1)$ with operator norm $\Vert 𝑨 _ 1\Vert \lt 1$).

**Note.** VAR models can be estimated in Stata using the `var` command; degrees-of-freedom adjustments to $\widehat{\Sigma}$ may be used, though there is no established finite-sample justification. Section 15.9 Estimation. Source passage: Ch_15/Ch_15.md, lines 314-330; manuscript p. 518-519.

**Note (references).** (1) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1) (2) Pope, A. L. (1990). "Biases of estimators in multivariate non-Gaussian autoregressions." Journal of Time Series Analysis 11(3), 249–258. · [DOI 10.1111/j.1467-9892.1990.tb00056.x](https://doi.org/10.1111/j.1467-9892.1990.tb00056.x) (3) Zyskind, G. (1967). "On canonical forms, non-negative covariance matrices and best and simple least squares linear estimators in linear models." The Annals of Mathematical Statistics, 38(4), 1092–1109. · [DOI 10.1214/aoms/1177698779](https://doi.org/10.1214/aoms/1177698779)
