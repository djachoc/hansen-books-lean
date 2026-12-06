[Econometrics: records](../README.md) / [`ch12`](README.md)

### Definition (12.18 homoskedastic and heteroskedasticity-robust 2SLS covariance matrix estimators)

**Depends on:** Definition (12.12 projection-matrix and fitted-value representations of 2SLS)

**Statement.**
Estimation of the asymptotic covariance matrix $𝑽 _ {\beta}$ is done using similar techniques as for least squares estimation. The estimator is constructed by replacing the population moment matrices by sample counterparts. Thus

$$
    \widehat{𝑽} _ {\beta}=\left(\widehat{𝑸} _ {X Z} \widehat{𝑸} _ {Z Z}^{-1} \widehat{𝑸} _ {Z X}\right)^{-1}\left(\widehat{𝑸} _ {X Z} \widehat{𝑸} _ {Z Z}^{-1} \widehat{\Omega} \widehat{𝑸} _ {Z Z}^{-1} \widehat{𝑸} _ {Z X}\right)\left(\widehat{𝑸} _ {X Z} \widehat{𝑸} _ {Z Z}^{-1} \widehat{𝑸} _ {Z X}\right)^{-1} \qquad (12.40)
$$

where

$$
    \begin{aligned}
    \widehat{𝑸} _ {Z Z} & =\frac{1}{n} \sum _ {i=1}^{n} Z _ {i} Z _ {i}^{\prime}=\frac{1}{n} 𝒁^{\prime} 𝒁 \cr
    \widehat{𝑸} _ {X Z} & =\frac{1}{n} \sum _ {i=1}^{n} X _ {i} Z _ {i}^{\prime}=\frac{1}{n} 𝑿^{\prime} 𝒁 \cr
    \widehat{\Omega} & =\frac{1}{n} \sum _ {i=1}^{n} Z _ {i} Z _ {i}^{\prime} \widehat{e} _ {i}^{2} \cr
    \widehat{e} _ {i} & =Y _ {i}-X _ {i}^{\prime} \widehat{\beta} _ {2 \mathrm{sls}} .
    \end{aligned}
$$

The homoskedastic covariance matrix can be estimated by

$$
    \begin{aligned}
    \widehat{𝑽} _ {\beta}^{0} & =\left(\widehat{𝑸} _ {X Z} \widehat{𝑸} _ {Z Z}^{-1} \widehat{𝑸} _ {Z X}\right)^{-1} \widehat{\sigma}^{2} \cr
    \widehat{\sigma}^{2} & =\frac{1}{n} \sum _ {i=1}^{n} \widehat{e} _ {i}^{2} .
    \end{aligned}
$$

Standard errors for the coefficients are obtained as the square roots of the diagonal elements of $n^{-1} \widehat{𝑽} _ {\beta}$. Confidence intervals, t-tests, and Wald tests may all be constructed from the coefficient and covariance matrix estimates exactly as for least squares regression.

**Note (addendum).** Mathematical completion: In (12.40) and the residual definition $\widehat{e} _ {i} = Y _ {i} - X _ {i}^{\prime}\widehat{\beta} _ {2\mathrm{sls}}$, note that $Y _ {i}$ denotes $Y _ {1i}$. Finite-sample positive semidefiniteness and invertibility properties are immediate for Lean 4: whenever $\widehat{𝑸} _ {ZZ} = n^{-1}𝒁^{\prime}𝒁 \gt 0$ and $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑸} _ {ZX}) = k$ (the exact event on which $\widehat{\beta} _ {2\mathrm{sls}}$ exists), $\widehat{\Omega} = n^{-1}\sum _ {i=1}^{n}\widehat{e} _ {i}^{2}Z _ {i}Z _ {i}^{\prime} \ge 0$ is a sum of symmetric rank-at-most-1 positive semidefinite matrices, so $\widehat{𝑽} _ {\beta} \ge 0$ and $\widehat{𝑽} _ {\beta}^{0} \ge 0$ always hold, ensuring all diagonal entries are nonnegative and standard errors $s(\widehat{\beta} _ {2\mathrm{sls},j}) := (n^{-1}[\widehat{𝑽} _ {\beta}] _ {jj})^{1/2} \ge 0$ are real. Strict positive definiteness $\widehat{𝑽} _ {\beta} \gt 0$ (required for Wald inversion in `Definition (12.21 Wald statistic for 2SLS)`) holds if and only if $\mathop{\mathrm{rank}}\nolimits\big(\widehat{𝑸} _ {XZ}\widehat{𝑸} _ {ZZ}^{-1}𝒁^{\prime}\mathop{\mathrm{diag}}\nolimits(\widehat{e} _ {1}, \dots, \widehat{e} _ {n})\big) = k$ (requiring at least $k$ non-zero residuals $\widehat{e} _ {i} \neq 0$). Note also that under conditional heteroskedasticity ($𝔼[ZZ^{\prime}e^{2}] \neq 𝔼[e^{2}]𝑸 _ {ZZ}$), $𝑽 _ {\beta}^{0} := (𝑸 _ {XZ}𝑸 _ {ZZ}^{-1}𝑸 _ {ZX})^{-1}𝔼[e^{2}]$ generally differs from the true asymptotic covariance $𝑽 _ {\beta}$ of `Theorem 12.2`, rendering $\widehat{𝑽} _ {\beta}^{0}$ inconsistent for $\mathop{\mathrm{avar}}\nolimits[\sqrt{n}(\widehat{\beta} _ {2\mathrm{sls}} - \beta)]$.

**Note.** Defines the heteroskedasticity-robust 2SLS covariance estimator $\widehat{𝑽} _ \beta$ in (12.40), the homoskedastic estimator $\widehat{𝑽} _ \beta^0$, and 2SLS standard errors using structural residuals $\widehat{e} _ i = Y _ i - X _ i'\widehat{\beta} _ {2\mathrm{sls}}$. Section 12.18 Covariance Matrix Estimation. Source passage: Ch_12/Ch_12.md, lines 1126-1152; manuscript p. 355.
