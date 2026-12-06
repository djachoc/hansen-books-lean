[Econometrics: records](../README.md) / [`examples_ch14`](README.md)

### Example (Section 14.39 Illustrations)

**Depends on:** Definition (14.3 differences and growth rates), Definition (14.24 AR(2) process and companion VAR(1) form), Definition (14.30 least squares estimator of AR(p) model), Definition (14.34 covariance matrix estimators for AR(p)), Definition (14.35 HAC and Newey-West covariance matrix estimators), Procedure (14.36 test for no serial correlation), Definition (14.38 AIC for autoregressive order selection)

**Statement.**
We illustrate autoregressive estimation with three empirical examples using U.S. quarterly time series from the FRED-QD data file.

The first example is real GDP growth rates (growth rate of *gdpc1*). We estimate autoregressive models of order 0 through 4 using the sample from 1980-2017 ${ }^{8}$. This is a commonly estimated model in applied macroeconomic practice and is the empirical version of the Samuelson multiplier-accelerator model discussed in Section 14.24. The coefficient estimates, conventional (heteroskedasticity-robust) standard errors, Newey-West (with $M=5$ ) standard errors, and AIC, are displayed in Table 14.1. This sample has 152 observations. The model selected by the AIC criterion is the AR(2). The estimated model has positive and small values for the first two autoregressive coefficients. This means that quarterly output growth rates are positively correlated from quarter to quarter, but only mildly so, and most of the correlation is captured by the first lag. The coefficients of this model are in the real section of Figure 14.6, meaning that the dynamics of the estimated model do not display oscillations. The coefficients of the estimated AR(4) model are nearly identical to the AR(2) model. The conventional and Newey-West standard errors are somewhat different from one another for the AR(0) and AR(4) models, but are nearly identical to one another for the AR(1) and AR(2) models

Table 14.1: U.S. GDP AR Models
| &nbsp; | AR(0) | AR(1) | AR(2) | AR(3) | AR(4) |
| :--- | :--- | :--- | :--- | :--- | :--- |
| $\alpha _ {0}$ | 0.65 | 0.40 | 0.34 | 0.34 | 0.34 |
| &nbsp; | (0.06) | (0.08) | (0.10) | (0.10) | (0.11) |
| &nbsp; | [0.09] | [0.08] | [0.09] | [0.09] | [0.09] |
| $\alpha _ {1}$ | &nbsp; | 0.39 | 0.34 | 0.33 | 0.34 |
| &nbsp; | &nbsp; | (0.09) | (0.10) | (0.10) | (0.10) |
| &nbsp; | &nbsp; | [0.10] | [0.10] | [0.10] | [0.10] |
| $\alpha _ {2}$ | &nbsp; | &nbsp; | 0.14 | 0.13 | 0.13 |
| &nbsp; | &nbsp; | &nbsp; | (0.11) | (0.13) | (0.14) |
| &nbsp; | &nbsp; | &nbsp; | [0.10] | [0.10] | [0.11] |
| $\alpha _ {3}$ | &nbsp; | &nbsp; | &nbsp; | 0.02 | 0.03 |
| &nbsp; | &nbsp; | &nbsp; | &nbsp; | (0.11) | (0.12) |
| &nbsp; | &nbsp; | &nbsp; | &nbsp; | [0.07] | [0.09] |
| $\alpha _ {4}$ | &nbsp; | &nbsp; | &nbsp; | &nbsp; | -0.02 |
| &nbsp; | &nbsp; | &nbsp; | &nbsp; | &nbsp; | (0.12) |
| &nbsp; | &nbsp; | &nbsp; | &nbsp; | &nbsp; | [0.13] |
| AIC | 329 | 306 | 305 | 307 | 309 |


1. Standard errors robust to heteroskedasticity in parenthesis.
2. Newey-West standard errors in square brackets, with $M=5$.

Our second example is real non-durables consumption growth rates $C _ {t}$ (growth rate of *pcndx*). This is motivated by an influential paper by Robert Hall (1978) who argued that the permanent income hypothesis implies that changes in consumption should be unpredictable (martingale differences). To test this model Hall (1978) estimated an AR(4) model. Our estimated regression using the full sample $(n=231)$ is reported in the following equation.

$$
    \widehat{C _ {t}}=\underset{(0.07)}{0.15} C _ {t-1}+\underset{(0.07)}{0.11} C _ {t-2}+\underset{(0.07)}{0.13} C _ {t-3}+\underset{(0.08)}{0.02} C _ {t-4}+\underset{(0.09)}{0.35} .
$$

Here, we report heteroskedasticity-robust standard errors. Hall's hypothesis is that all autoregressive coefficients should be zero. We test this joint hypothesis with an $F$ statistic and find $\mathrm{F}=3.32$ with a p-value of $p=0.012$. This is significant at the 5\% level and close to the 1\% level. The first three autoregressive coefficients appear to be positive, but small, indicating positive serial correlation. This evidence is (mildly) inconsistent with Hall's hypothesis. We report heteroskedasticity-robust standard errors (not Newey-West standard errors) since the purpose was to test the hypothesis of no serial correlation.

Table 14.2: U.S. Inflation AR Models
| &nbsp; | AR(1) | AR(2) | AR(3) | AR(4) | AR(5) |
| :--- | :--- | :--- | :--- | :--- | :--- |
| $\alpha _ {0}$ | 0.004 | 0.003 | 0.003 | 0.003 | 0.003 |
| &nbsp; | (0.034) | (0.032) | (0.032) | (0.032) | (0.032) |
| &nbsp; | [0.023] | [0.028] | [0.029] | [0.031] | [0.032] |
| $\alpha _ {1}$ | -0.26 | -0.36 | -0.36 | -0.36 | -0.37 |
| &nbsp; | (0.08) | (0.07) | (0.07) | (0.07) | (0.07) |
| &nbsp; | [0.05] | [0.07] | [0.07] | [0.07] | [0.07] |
| $\alpha _ {2}$ | &nbsp; | -0.36 | -0.37 | -0.42 | -0.43 |
| &nbsp; | &nbsp; | (0.07) | (0.06) | (0.06) | (0.06) |
| &nbsp; | &nbsp; | [0.06] | [0.05] | [0.07] | [0.07] |
| $\alpha _ {3}$ | &nbsp; | &nbsp; | -0.00 | -0.06 | -0.08 |
| &nbsp; | &nbsp; | &nbsp; | (0.09) | (0.10) | (0.11) |
| &nbsp; | &nbsp; | &nbsp; | [0.09] | [0.12] | [0.13] |
| $\alpha _ {4}$ | &nbsp; | &nbsp; | &nbsp; | -0.16 | -0.18 |
| &nbsp; | &nbsp; | &nbsp; | &nbsp; | (0.08) | (0.08) |
| &nbsp; | &nbsp; | &nbsp; | &nbsp; | [0.09] | [0.09] |
| $\alpha _ {5}$ | &nbsp; | &nbsp; | &nbsp; | &nbsp; | -0.04 |
| &nbsp; | &nbsp; | &nbsp; | &nbsp; | &nbsp; | (0.07) |
| &nbsp; | &nbsp; | &nbsp; | &nbsp; | &nbsp; | [0.06] |
| AIC | 342 | 312 | 314 | 310 | 312 |


1. Standard errors robust to heteroskedasticity in parenthesis.
2. Newey-West standard errors in square brackets, with $M=5$.

The third example is the first difference of CPI inflation (first difference of growth rate of *cpiaucsl*). This is motivated by Stock and Watson (2007) who examined forecasting models for inflation rates. We estimate autoregressive models of order 1 through 8 using the full sample $(n=226)$; we report models 1 through 5 in Table 14.2. The model with the lowest AIC is the AR(4). All four estimated autoregressive coefficients are negative, most particularly the first two. The two sets of standard errors are quite similar for the AR(4) model. There are meaningful differences only for the lower order AR models.

**Note (addendum).** Mathematical completion: Verify the dynamic stability and test algebra in the three empirical examples: (1) *U.S. real GDP growth* $\mathop{\mathrm{AR}}\nolimits(2)$ ($\widehat{\alpha} _ 1 = 0.34$, $\widehat{\alpha} _ 2 = 0.14$): checking `Theorem 14.22`, $\widehat{\alpha} _ 1 + \widehat{\alpha} _ 2 = 0.48 \lt 1$, $\widehat{\alpha} _ 2 - \widehat{\alpha} _ 1 = -0.20 \lt 1$, and $\widehat{\alpha} _ 2 = 0.14 \gt -1$, with positive discriminant $\Delta = 0.34^2 + 4(0.14) = 0.6756 \gt 0$ giving real companion eigenvalues $\frac{0.34 \pm \sqrt{0.6756}}{2} \approx (0.581, -0.241) \in (-1, 1)$ (confirming non-oscillatory decay) and estimated unconditional mean $\frac{\widehat{\alpha} _ 0}{1 - \widehat{\alpha} _ 1 - \widehat{\alpha} _ 2} = \frac{0.34}{0.52} \approx 0.654$, matching the $\mathop{\mathrm{AR}}\nolimits(0)$ sample mean ${0.65}$. (2) *Hall (1978) consumption* $\mathop{\mathrm{AR}}\nolimits(4)$ *test*: Under Hall's martingale-difference null $ℍ _ 0 : 𝔼[C _ t - \alpha _ 0 \mid ℱ _ {t-1}] = 0$, `Theorem 14.33` justifies the heteroskedasticity-robust $F$-version $F = W/4 = 3.32$ ($W = 13.28$), whose $\chi _ 4^2/4$ (or $F _ {4, 226}$) right-tail $p$-value is ${0.010}\text{–}{0.012}$. (3) *CPI inflation change* $\mathop{\mathrm{AR}}\nolimits(4)$ ($\widehat{\alpha} _ 1 = -0.36, \widehat{\alpha} _ 2 = -0.42, \widehat{\alpha} _ 3 = -0.06, \widehat{\alpha} _ 4 = -0.16$): $\widehat{\alpha}(1) = 1 - (-0.36 - 0.42 - 0.06 - 0.16) = 2.00 \gt 0$, and all four companion eigenvalues have moduli $\approx (0.713, 0.713, 0.561, 0.561) \lt 1$, confirming causal stationarity (`Theorem 14.23`).

**Note.** Section 14.39 Illustrations. Source passage: Ch_14/Ch_14.md, lines 1679-1742; manuscript p. 487-489.

**Note (references).** (1) Hall, Robert E. (1978): “Stochastic implications of the life cycle-permanent income hypothesis: theory and evidence,” *Journal of Political Economy*, 86, 971-987. · [DOI 10.1086/260724](https://doi.org/10.1086/260724) (2) Stock, James H. and Mark W. Watson (2007): “Why has U.S. inflation become harder to forecast?,” *Journal of Money, Credit and Banking*, 39, 3-33. · [DOI 10.1111/j.1538-4616.2007.00014.x](https://doi.org/10.1111/j.1538-4616.2007.00014.x)
