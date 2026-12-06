[Econometrics: records](../README.md) / [`ch07`](README.md)

### Definition (7.15 point forecast and forecast error)

**Depends on:** Definition (7.1 linear projection coefficient)

**Statement.**
Suppose we are given a value of the regressor vector $X _ {n+1}$ for an individual outside the sample and we want to forecast (guess) $Y _ {n+1}$ for this individual. This is equivalent to forecasting $Y _ {n+1}$ given $X _ {n+1}=x$ which will generally be a function of $x$. A reasonable forecasting rule is the conditional expectation $m(x)$ as it is the mean-square minimizing forecast. A point forecast is the estimated conditional expectation $\widehat{m}(x)=x^{\prime} \widehat{\beta}$. We would also like a measure of uncertainty for the forecast.

The forecast error is $\widehat{e} _ {n+1}=Y _ {n+1}-\widehat{m}(x)=e _ {n+1}-x^{\prime}(\widehat{\beta}-\beta)$.

**Note (addendum).** Mathematical completion: Formally, $(Y _ {n+1}, X _ {n+1})$ is an out-of-sample pair on $(\Omega, ℱ, ℙ)$ independent of the estimation sample $\lbrace(Y _ {i}, X _ {i})\rbrace _ {i=1}^{n}$ and satisfying the linear CEF model $Y _ {n+1} = X _ {n+1}'\beta + e _ {n+1}$ with $𝔼[e _ {n+1} \mid X _ {n+1}] = 0$ a.s. and $𝔼[Y _ {n+1}^{2}] \lt \infty$, under which $m(x) = 𝔼[Y _ {n+1} \mid X _ {n+1} = x] = x'\beta$ uniquely minimizes conditional mean-squared forecast error $𝔼[(Y _ {n+1} - g(X _ {n+1}))^{2} \mid X _ {n+1}]$ (`Theorem 2.7`), and on $\lbrace X _ {n+1} = x\rbrace$ the plug-in forecast error decomposes as $\widehat{e} _ {n+1} = Y _ {n+1} - x'\widehat{\beta} = e _ {n+1} - x'(\widehat{\beta} - \beta)$.

**Note.** Section 7.15 Forecast Intervals. Source passage: Ch_07/Ch_07.md, lines 1070-1072; manuscript p. 183.
