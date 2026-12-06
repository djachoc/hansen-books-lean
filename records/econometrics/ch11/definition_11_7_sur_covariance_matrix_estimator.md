[Econometrics: records](../README.md) / [`ch11`](README.md)

### Definition (11.7 SUR covariance matrix estimator)

**Depends on:** Definition (11.7 SUR and iterated SUR estimators)

**Statement.**
An appropriate estimator of the variance of $\widehat{\beta} _ {\text {sur }}$ is

$$
    \widehat{𝑽} _ {\widehat{\beta}}=\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \widehat{\Sigma}^{-1} \bar{X} _ {i}\right)^{-1} .
$$

**Note (addendum).** Mathematical completion: Well-posedness requires $\widehat{\Sigma} \gt 0$ and $\mathop{\mathrm{rank}}\nolimits(\overline{𝑿}) = \bar{k}$, under which $\widehat{𝑽} _ {\widehat{\beta}} = (\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\widehat{\Sigma}^{-1}\bar{X} _ {i})^{-1} \gt 0$ is symmetric positive definite. Note that $n\widehat{𝑽} _ {\widehat{\beta}}$ consistently estimates the asymptotic variance of $\sqrt{n}(\widehat{\beta} _ {\mathrm{sur}} - \beta)$ *only* under conditional homoskedasticity (11.8); when $𝔼[e _ {i} \mid X _ {i}] = 0$ holds with conditional heteroskedasticity, valid SUR inference requires the heteroskedasticity-robust sandwich estimator $(\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\widehat{\Sigma}^{-1}\bar{X} _ {i})^{-1}(\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\widehat{\Sigma}^{-1}\widehat{e} _ {i}\widehat{e} _ {i}^{\prime}\widehat{\Sigma}^{-1}\bar{X} _ {i})(\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\widehat{\Sigma}^{-1}\bar{X} _ {i})^{-1}$.

**Note.** Section 11.7 Seemingly Unrelated Regression. Source passage: Ch_11/Ch_11.md, lines 532-536; manuscript p. 315.
