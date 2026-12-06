[Econometrics: records](../README.md) / [`examples_ch29`](README.md)

### Example (Section 29.7 Illustrating Ridge Regression)

**Depends on:** Definition (29.5 group-penalized ridge regression), Definition (29.5 cross-validation ridge estimator), Definition (29.6 ridge covariance matrix estimators)

**Statement.**
*[Figure 29.2: image not reproduced; see manuscript p. 929.]*
Figure 29.2: Least Squares and Ridge Regression Estimates of the Return to Experience

To illustrate ridge regression we use the CPS dataset with the sample of Asian men with a college education (16 years of education or more) to estimate the experience profile. We consider a fifth-order polynomial in experience for the conditional mean of log wages. We start by standardizing the regressors. We first center experience at its mean, create powers up to order five, and then standardized each to have mean zero and variance one. We estimate the polynomial regression by least squares and by ridge regression, the latter shrinking the five coefficients on experience but not the intercept.

We calculate the ridge parameter by cross-validation. The cross-validation function is displayed in Figure 29.2(a) over the interval [0,60]. Since we have standardized the regressors to have zero mean and unit variance the ridge parameter is scaled comparably with sample size, which in this application is $n=875$. The cross-validation function is uniquely minimized at $\lambda=19$. I use this value of $\lambda$ for the following ridge regression estimation.

Figure 29.2(b) displays the estimated experience profiles. Least squares is displayed by dashes and ridge regression by the solid line. The ridge regression estimate is smoother and more compelling. The grey shaded region are 95\% normal confidence bands centered at the ridge regression estimate, calculated using the HC3 covariance matrix estimator (29.10).

**Referenced equations:**

$$
    \widetilde{V} _ {\widehat{\beta}}=\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \widetilde{e} _ {i}(\lambda)^{2}\right)\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1} \qquad (29.10)
$$

**Note (addendum).** Mathematical completion: Because the five standardized polynomial experience regressors $\widetilde{𝑿} \in ℝ^{n \times 5}$ ($n = 875$) are centered to zero sample mean ($𝟏 _ {n}^{\prime}\widetilde{𝑿} = 𝟎$) and unit sample variance ($n^{-1}\widetilde{𝑿} _ {j}^{\prime}\widetilde{𝑿} _ {j} = 1$, so $\mathop{\mathrm{tr}}\nolimits(\widetilde{𝑿}^{\prime}\widetilde{𝑿}) = 5n = 4375$) while the intercept is unpenalized ($\Lambda = \mathop{\mathrm{diag}}\nolimits(0, \lambda 𝑰 _ {5}){}$), the augmented Gram matrix $\bigl[\substack{n\cr 𝟎}\mkern4mu \substack{𝟎^{\prime}\cr \widetilde{𝑿}^{\prime}\widetilde{𝑿} + \lambda 𝑰 _ {5}}\bigr]$ is block-diagonal: thus $\widehat{\beta} _ {0}(\lambda) = \bar{Y}$ for every ${\lambda \ge 0}$, $\widehat{\beta} _ {\mathrm{slope}}(\lambda) = (\widetilde{𝑿}^{\prime}\widetilde{𝑿} + \lambda 𝑰 _ {5})^{-1}\widetilde{𝑿}^{\prime}𝒀$, and the leave-one-out leverage in `Theorem 29.1` equals $h _ {ii}(\lambda) = n^{-1} + \widetilde{X} _ {i}^{\prime}(\widetilde{𝑿}^{\prime}\widetilde{𝑿} + \lambda 𝑰 _ {5})^{-1}\widetilde{X} _ {i} \lt 1$ for all ${\lambda \gt 0}$. Note that the plotted $95{\char"25}$ normal bands using $\widetilde{V} _ {\widehat{\beta}}$ (29.10) at $\lambda _ {\mathrm{cv}} = 19$ ($\lambda _ {\mathrm{cv}}/n \approx 0.0217$) are pointwise $\text{fixed-}\lambda$ confidence intervals for the pseudo-true ridge expectation $𝔼[\widehat{m} _ {\mathrm{ridge}}(x) \mid 𝑿]$, omitting both shrinkage bias $-\lambda(\widetilde{𝑿}^{\prime}\widetilde{𝑿} + \lambda 𝑰 _ {5})^{-1}\beta _ {\mathrm{slope}}$ and post-CV randomness in $\lambda _ {\mathrm{cv}}$.

**Note.** Section 29.7 Illustrating Ridge Regression. Source passage: Ch_29/Ch_29.md, lines 300-307; manuscript p. 929-930.
