[Econometrics: records](../README.md) / [`ch04`](README.md)

### Definition (4.18 adjusted R-squared)

**Depends on:** Definition (4.18 regression R-squared)

**Statement.**
However, $\widehat{\sigma}^{2}$ and $\widehat{\sigma} _ {Y}^{2}$ are biased. Theil (1961) proposed replacing these by the unbiased versions $s^{2}$ and $\widetilde{\sigma} _ {Y}^{2}=(n-1)^{-1} \sum _ {i=1}^{n}\left(Y _ {i}-\bar{Y}\right)^{2}$ yielding what is known as **R-bar-squared** or **adjusted R-squared**:

$$
    \bar{R}^{2}=1-\frac{s^{2}}{\widetilde{\sigma} _ {Y}^{2}}=1-\frac{(n-1)^{-1} \sum _ {i=1}^{n} \widehat{e} _ {i}^{2}}{(n-k)^{-1} \sum _ {i=1}^{n}\left(Y _ {i}-\bar{Y}\right)^{2}} .
$$

**Note (printed slip).** The last expression in the display for R-bar-squared prints (n − 1)⁻¹ multiplying the sum of squared residuals in the numerator and (n − k)⁻¹ multiplying Σ (Y_i − Ȳ)² in the denominator. Since s² = (n − k)⁻¹ Σ ê_i² by (4.31) and the unbiased variance of Y uses (n − 1)⁻¹, the two factors are interchanged: read (n − k)⁻¹ in the numerator and (n − 1)⁻¹ in the denominator.

**Note (addendum).** Mathematical completion: Correcting the transposed degree-of-freedom factors noted in the printed slip gives $\bar{R}^{2} = 1 - \frac{s^{2}}{\widetilde{\sigma} _ {Y}^{2}} = 1 - \frac{(n - k)^{-1}\sum _ {i=1}^{n}\widehat{e} _ {i}^{2}}{(n - 1)^{-1}\sum _ {i=1}^{n}(Y _ {i} - \bar{Y})^{2}} = 1 - \frac{n - 1}{n - k}(1 - R^{2})$, which requires $n \gt k \ge 1$, $n \ge 2$, and $\sum _ {i=1}^{n}(Y _ {i} - \bar{Y})^{2} \gt 0$. Note that even under `Assumption 4.1`, `Assumption 4.2`, and `Assumption 4.3` where $𝔼[s^{2}] = \sigma^{2}$ and $𝔼[\widetilde{\sigma} _ {Y}^{2}] = \sigma _ {Y}^{2}$, $\bar{R}^{2}$ is **not** an unbiased estimator of $\rho^{2} = 1 - \sigma^{2}/\sigma _ {Y}^{2}$ because expectation does not commute with the nonlinear ratio $s^{2}/\widetilde{\sigma} _ {Y}^{2}$; moreover, $\bar{R}^{2} \lt 0$ occurs even with an intercept whenever $R^{2} \lt \frac{k - 1}{n - 1}$.

**Note.** Section 4.18 Measures of Fit. Source passage: Ch_04/Ch_04.md, lines 1229-1233; manuscript p. 121.

**Note (references).** (1) Theil, Henri (1961): *Economic Forecasts and Policy*, North Holland. · [ISBN 978-0-7204-3128-5](https://books.google.com/books?id=7XgnAQAAMAAJ) (1965 printing of the second edition)
