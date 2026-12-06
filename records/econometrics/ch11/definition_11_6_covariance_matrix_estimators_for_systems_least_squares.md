[Econometrics: records](../README.md) / [`ch11`](README.md)

### Definition (11.6 covariance matrix estimators for systems least squares)

**Depends on:** Definition (11.2 multivariate regression with common regressors), Definition (11.3 systems residual vector and error covariance estimator)

**Statement.**
From the finite sample and asymptotic theory we can construct appropriate estimators for the variance of $\widehat{\beta}$. In the general case we have

$$
    \widehat{𝑽} _ {\widehat{\beta}}=\left(\overline{𝑿}^{\prime} \overline{𝑿}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \widehat{e} _ {i} \widehat{e} _ {i}^{\prime} \bar{X} _ {i}\right)\left(\overline{𝑿}^{\prime} \overline{𝑿}\right)^{-1} .
$$

Under conditional homoskedasticity (11.8) an appropriate estimator is

$$
    \widehat{𝑽} _ {\widehat{\beta}}^{0}=\left(\overline{𝑿}^{\prime} \overline{𝑿}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \widehat{\Sigma} \bar{X} _ {i}\right)\left(\overline{𝑿}^{\prime} \overline{𝑿}\right)^{-1} .
$$

When the regressors are common then these estimators equal

$$
    \widehat{𝑽} _ {\widehat{\beta}}=\left(𝑰 _ {m} \otimes\left(𝑿^{\prime} 𝑿\right)^{-1}\right)\left(\sum _ {i=1}^{n}\left(\widehat{e} _ {i} \widehat{e} _ {i}^{\prime} \otimes X _ {i} X _ {i}^{\prime}\right)\right)\left(𝑰 _ {m} \otimes\left(𝑿^{\prime} 𝑿\right)^{-1}\right)
$$

and $\widehat{𝑽} _ {\widehat{\beta}}^{0}=\widehat{\Sigma} \otimes\left(𝑿^{\prime} 𝑿\right)^{-1}$, respectively.

**Referenced equations:**

$$
    \widehat{\Sigma}=\frac{1}{n} \sum _ {i=1}^{n} \widehat{e} _ {i} \widehat{e} _ {i}^{\prime} . \qquad (11.5)
$$

$$
    𝔼\left[e e^{\prime} \mid X\right]=\Sigma \qquad (11.8)
$$

**Note (addendum).** Mathematical completion: On the nonsingular-design event $\lbrace\overline{𝑿}^{\prime}\overline{𝑿} \gt 0\rbrace$, both $\widehat{𝑽} _ {\widehat{\beta}} \ge 0$ and $\widehat{𝑽} _ {\widehat{\beta}}^{0} \ge 0$ are symmetric positive semidefinite because $\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\widehat{e} _ {i}\widehat{e} _ {i}^{\prime}\bar{X} _ {i} \ge 0$ and $\widehat{\Sigma} = \frac{1}{n}\sum _ {i=1}^{n}\widehat{e} _ {i}\widehat{e} _ {i}^{\prime} \ge 0$. Under common regressors ($\bar{X} _ {i} = 𝑰 _ {m} \otimes X _ {i}^{\prime}$, $𝑿^{\prime}𝑿 \gt 0$), `Theorem A.7` parts 2, 4, and 7 yield $\overline{𝑿}^{\prime}\overline{𝑿} = 𝑰 _ {m} \otimes (𝑿^{\prime}𝑿)$, $\bar{X} _ {i}^{\prime}\widehat{e} _ {i}\widehat{e} _ {i}^{\prime}\bar{X} _ {i} = \widehat{e} _ {i}\widehat{e} _ {i}^{\prime} \otimes X _ {i}X _ {i}^{\prime}$, and $\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\widehat{\Sigma}\bar{X} _ {i} = \widehat{\Sigma} \otimes (𝑿^{\prime}𝑿)$, so $(𝑰 _ {m} \otimes (𝑿^{\prime}𝑿)^{-1})(\widehat{\Sigma} \otimes 𝑿^{\prime}𝑿)(𝑰 _ {m} \otimes (𝑿^{\prime}𝑿)^{-1}) = \widehat{\Sigma} \otimes (𝑿^{\prime}𝑿)^{-1}$. Following `Definition (7.8 exact and asymptotic covariance notation)`, $\widehat{𝑽} _ {\widehat{\beta}}$ estimates the finite-sample covariance $\mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]$ ($O _ {p}(n^{-1}){}$), whereas $n\widehat{𝑽} _ {\widehat{\beta}}$ estimates the asymptotic covariance $𝑽 _ {\beta}$.

**Note.** Section 11.6 Covariance Matrix Estimation. Source passage: Ch_11/Ch_11.md, lines 390-408; manuscript p. 312-313.
