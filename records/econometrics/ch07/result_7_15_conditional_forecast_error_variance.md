[Econometrics: records](../README.md) / [`ch07`](README.md)

### Result (7.15 conditional forecast error variance)

**Depends on:** Definition (7.15 point forecast and forecast error)

**Regime.** Out-of-sample observation, conditional mean regression and independence of the new error from the in-sample estimator.

**Delivers.** Conditional forecast error variance decomposed into innovation variance and estimation variance.

**Statement.**

$$
    \begin{aligned}
    𝔼\left[\widehat{e} _ {n+1}^{2} \mid X _ {n+1}=x\right] & =𝔼\left[e _ {n+1}^{2}-2 x^{\prime}(\widehat{\beta}-\beta) e _ {n+1}+x^{\prime}(\widehat{\beta}-\beta)(\widehat{\beta}-\beta)^{\prime} x \mid X _ {n+1}=x\right] \cr
    & =𝔼\left[e _ {n+1}^{2} \mid X _ {n+1}=x\right]+x^{\prime} 𝔼\left[(\widehat{\beta}-\beta)(\widehat{\beta}-\beta)^{\prime}\right] x \cr
    & =\sigma^{2}(x)+x^{\prime} 𝑽 _ {\widehat{\beta}} x . \qquad (7.36)
    \end{aligned}
$$

**Proof.**
The forecast error is $\widehat{e} _ {n+1}=Y _ {n+1}-\widehat{m}(x)=e _ {n+1}-x^{\prime}(\widehat{\beta}-\beta)$.
As the out-of-sample error $e _ {n+1}$ is independent of the in-sample estimator $\widehat{\beta}$ this has conditional variance

**Note (addendum).** Mathematical completion: Clarify the conditioning $\sigma$-field in (7.36): in (7.9) and Section 7.8, $𝑽 _ {\widehat{\beta}} = \mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]$ is a $\sigma(𝑿)$-measurable random matrix rather than the unconditional matrix $𝔼[(\widehat{\beta} - \beta)(\widehat{\beta} - \beta)']$ (which need not even be finite without inverse-moment bounds on $𝑿'𝑿$). Assuming $\lbrace(Y _ {i}, X _ {i})\rbrace _ {i=1}^{n}$ and $(Y _ {n+1}, X _ {n+1})$ are mutually independent with $𝔼[e _ {i} \mid X _ {i}] = 0$ a.s., $𝔼[e _ {i}^{2} \mid X _ {i}] = \sigma^{2}(X _ {i}) \lt \infty$, and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, conditioning on *both* the in-sample design $𝑿$ and $X _ {n+1} = x$ gives $𝔼[(\widehat{\beta} - \beta)e _ {n+1} \mid 𝑿, X _ {n+1} = x] = 𝔼[\widehat{\beta} - \beta \mid 𝑿]\thinspace 𝔼[e _ {n+1} \mid X _ {n+1} = x] = 0$ and $𝔼[(\widehat{\beta} - \beta)(\widehat{\beta} - \beta)' \mid 𝑿, X _ {n+1} = x] = 𝑽 _ {\widehat{\beta}}$, establishing the exact conditional identity $𝔼[\widehat{e} _ {n+1}^{2} \mid 𝑿, X _ {n+1} = x] = \sigma^{2}(x) + x'𝑽 _ {\widehat{\beta}}x$ (whereas conditioning on $X _ {n+1} = x$ alone yields $\sigma^{2}(x) + x'𝔼[𝑽 _ {\widehat{\beta}}]x$ when $𝔼\Vert 𝑽 _ {\widehat{\beta}}\Vert _ {F} \lt \infty$).

**Note.** The forecast-error identity and the independence justification immediately precede the variance calculation. The statement contains the three-line calculation. Section 7.15 Forecast Intervals. Source passage: Ch_07/Ch_07.md, lines 1075-1081; proof lines 1072-1073; manuscript p. 184.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/DeltaWaldAndLeverage.lean#L1818-L1873). Also: [`result_7_15_conditional_forecast_error_variance_random`](../../../lean/Hansen_METRICS/Ch07/DeltaWaldAndLeverage.lean#L1738-L1816), [`result_7_15_conditional_forecast_error_variance`](../../../lean/Hansen_METRICS/Ch07/DeltaWaldAndLeverage.lean#L1094-L1736)
