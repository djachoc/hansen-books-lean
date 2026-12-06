[Econometrics: records](../README.md) / [`ch14`](README.md)

### Procedure (14.46 fixed design residual bootstrap)

**Depends on:** Definition (14.30 least squares estimator of AR(p) model), Definition (14.40 linear time series regression model and OLS estimator)

**Statement.**
**Fixed Design Residual Bootstrap**

1. Write the sample as $\left\lbrace Y _ {t}, X _ {t}, \widehat{e} _ {t}\right\rbrace$ where $X _ {t}=\left(Y _ {t-1}, \ldots, Y _ {t-p}\right)^{\prime}$ contains the lagged values used in estimation and $\widehat{e} _ {t}$ are the residuals.
2. Fix the regressors $X _ {t}$ at their sample values.
3. Simulate i.i.d. draws $e _ {t}^{\ast}$ from the empirical distribution of the residuals $\left\lbrace\widehat{e} _ {1}, \ldots, \widehat{e} _ {n}\right\rbrace$.
4. Set $Y _ {t}^{\ast}=X _ {t}^{\prime} \widehat{\beta}+e _ {t}^{\ast}$.

This construction is similar to the pairwise bootstrap but imposes an i.i.d. error. It is therefore only valid when the errors are i.i.d. (and thus excludes heteroskedasticity).

**Note (printed slip).** Step 1 defines $X _ {t}=(Y _ {t-1},\ldots,Y _ {t-p})^{\prime}$ without an intercept while Step 4 writes $Y _ {t}^{\ast}=X _ {t}^{\prime}\widehat{\beta}+e _ {t}^{\ast}$ using $\widehat{\beta}$ for the estimated regression coefficient vector (include ${1}$ in $X _ {t}$ if an intercept was estimated).

**Note (addendum).** Mathematical completion: Holding $X _ 1, \dots, X _ n$ fixed at their realized sample paths (note that in autoregressions $X _ t = (1, Y _ {t-1}, \dots, Y _ {t-p})'$ is NOT updated recursively from $Y _ {t-1}^\ast$, treating dynamic lags as static fixed regressors) and drawing $e _ t^\ast$ i.i.d. from centered residuals $\widetilde{e} _ t = \widehat{e} _ t - \bar{\widehat{e}}$ gives exact conditional mean $𝔼^\ast[\widehat{\beta}^\ast \mid \text{data}] = \widehat{\beta}$ and conditional covariance $\mathop{\mathrm{var}}\nolimits^\ast[\sqrt{n}(\widehat{\beta}^\ast - \widehat{\beta}) \mid \text{data}] = \widehat{𝑸}^{-1}\big(\frac{1}{n}\sum _ {s=1}^n \widetilde{e} _ s^2\big) \xrightarrow{p} 𝑸^{-1}\sigma^2$. Consequently, first-order asymptotic validity holds ONLY when $(X _ t e _ t)$ is a conditionally homoskedastic MDS ($\Sigma = \sigma^2𝑸$, `Theorem 14.31`); under conditional heteroskedasticity ($\Sigma \ne \sigma^2𝑸$, e.g. ARCH/GARCH) or serial correlation in $e _ t$, the fixed-design i.i.d. residual bootstrap converges to the wrong covariance matrix $𝑸^{-1}\sigma^2$ and is inconsistent (Gonçalves and Kilian (2004, Section 3)).

**Note.** Section 14.46 Bootstrap for Time Series. Source passage: Ch_14/Ch_14.md, lines 2157-2164; manuscript p. 498.

**Note (references).** (1) Gonçalves, Sílvia and Lutz Kilian (2004): “Bootstrapping autoregressions with conditional heteroskedasticity of unknown form,” *Journal of Econometrics*, 123, 89-120. · [DOI 10.1016/j.jeconom.2003.10.030](https://doi.org/10.1016/j.jeconom.2003.10.030)
