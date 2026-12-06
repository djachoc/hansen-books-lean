[Econometrics: records](../README.md) / [`examples_ch14`](README.md)

### Example (14.44 Phillips curve and stock price Granger causality tests)

**Depends on:** Example (Section 14.43 Illustration), Definition (14.44 Granger causality), Procedure (14.44 Wald or F test for Granger causality)

**Statement.**
For example, in the results presented in Table 14.3 the F statistic for the hypothesis $\beta _ {1}=\cdots=\beta _ {4}=0$ using the Newey-West covariance matrix is $\mathrm{F}=6.98$ with a p-value of 0.000. This is statistically significant at any conventional level so we can conclude that the unemployment rate has a predictively causal impact on inflation.

Granger causality should not be interpreted structurally outside the context of an economic model. For example consider the regression of GDP growth rates $Y _ {t}$ on stock price growth rates $R _ {t}$. We use the quarterly series from FRED-QD, estimating an AR-DL specification with two lags

$$
    Y _ {t}=\underset{(0.09)}{0.22} Y _ {t-1}+\underset{(0.10)}{0.14} Y _ {t-2}+\underset{(0.01)}{0.03} R _ {t-1}+\underset{(0.01)}{0.01} R _ {t-2} .
$$

The coefficients on the lagged stock price growth rates are small in magnitude but the first lag appears statistically significant. The F statistic for exclusion of $\left(R _ {t-1}, R _ {t-2}\right)$ is $F=9.3$ with a p-value of 0.0002, which is highly significant. We can therefore reject the hypothesis of no Granger causality and deduce that stock prices Granger-cause GDP growth. We should be wary of concluding that this is structurally causal - that stock market movements cause output fluctuations. A more reasonable explanation from economic theory is that stock prices are forward-looking measures of expected future profits. When corporate profits are forecasted to rise the value of corporate stock rises, bidding up stock prices. Thus stock prices move in advance of actual economic activity but are not necessarily structurally causal.

**Note (addendum).** Mathematical completion: Note one subtle specification detail in the stock-price $\mathop{\text{AR-DL}}\nolimits(2, 2)$ display $Y _ t = 0.22 Y _ {t-1} + 0.14 Y _ {t-2} + 0.03 R _ {t-1} + 0.01 R _ {t-2}$: an intercept $\widehat{\alpha} _ 0$ is included in the underlying estimation (omitted from the display for brevity, since quarterly U.S. real GDP growth $Y _ t$ has positive sample mean $\approx 0.65{\char"25}$), and the exclusion test of $(R _ {t-1}, R _ {t-2})$ tests $q = 2$ restrictions ($W = 2F = 18.6$, $ℙ(\chi _ 2^2 \ge 18.6) = e^{-9.3} \approx 0.00009$, matching the reported $F$-distribution $p$-value ${0.0002}$). Formally, forward-looking asset pricing illustrates why predictive measurability $𝔼[Y _ t \mid Y _ {t-1}, \dots, R _ {t-1}, \dots] \ne 𝔼[Y _ t \mid Y _ {t-1}, \dots]$ does not imply structural interventional causality in a potential-outcomes / structural-VAR sense when $R _ {t-1}$ aggregates latent news shocks $\nu _ {t-1}$ about future productivity $Y _ t$.

**Note.** Section 14.44 Granger Causality. Source passage: Ch_14/Ch_14.md, lines 2062-2070; manuscript p. 496.
