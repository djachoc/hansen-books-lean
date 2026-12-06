[Econometrics: records](../README.md) / [`examples_ch16`](README.md)

### Example (16.20 VECM estimation on US Treasury interest rates)

**Depends on:** Definition (16.18 VECM trend specifications), Theorem 16.21, Example (16.17 US Treasury interest rate spread and error correction)

**Statement.**
We illustrate with the two interest rate series already introduced. AIC selection on levels VARs selects a VAR(8); we report here a VAR(4) as it yields similar results. This implies a VECM with 3 dynamic lags. Since interest rates are not a trended series we use Trend Model 2. The estimated model is reported in Tables 16.4 and 16.5.

Table 16.4: VECM Cointegrating Vector
| &nbsp; | $\beta$ | s.e. |
| :--- | :--- | :--- |
| 3-Month | 1 | &nbsp; |
| 10-Year | -1.01 | 0.07 |
| Intercept | 1.58 | 0.46 |

Table 16.5: Vector Error Correction Model
| &nbsp; | ${\Delta 3}$-Month ${\rule{0pt}{1ex}} _ {t}$ | ${\Delta 10}$-Year ${\rule{0pt}{1ex}} _ {t}$ |
| :--- | :--- | :--- |
| $Z _ {t-1}$ | -0.09 <br> (0.04) | 0.07 <br> (0.03) |
| ${\Delta 3}$-Month ${\rule{0pt}{1ex}} _ {t-1}$ | 0.37 <br> (0.08) | 0.04 <br> (0.06) |
| ${\Delta 3}$-Month ${\rule{0pt}{1ex}} _ {t-2}$ | -0.20 <br> (0.08) | -0.08 <br> (0.06) |
| ${\Delta 3}$-Month ${\rule{0pt}{1ex}} _ {t-3}$ | 0.28 <br> (0.08) | 0.07 <br> (0.06) |
| ${\Delta 10}$-Year ${\rule{0pt}{1ex}} _ {t-1}$ | 0.06 <br> (0.07) | 0.21 <br> (0.08) |
| ${\Delta 10}$-Year ${\rule{0pt}{1ex}} _ {t-2}$ | -0.19 <br> (0.12) | -0.09 <br> (0.08) |
| ${\Delta 10}$-Year ${\rule{0pt}{1ex}} _ {t-3}$ | 0.10 <br> (0.12) | 0.06 <br> (0.08) |

Table 16.4 reports the estimated cointegrating vector $\beta$. The coefficient on the 3-month interest rate is normalized to one. The estimated coefficient on the 10-year rate is near -1 and the estimated intercept is about 1.6. The latter means that the 3-month rate is on average 1.6 percentage points below the 10-year rate. The coefficients of the estimated VECM are reported in Table 16.5, one column for each variable. The first reported coefficient is $\widehat{\alpha}$, the error-correction term. The coefficient for the 3-month rate is negative and that for the 10-year rate is positive and they are of similar magnitude. Thus when the 3-month rate exceeds the 10-year rate by more than the typical 1.6, the 3-month rate tends to fall and the 10-year rate tends to rise, moving the two rates closer to the cointegrating relation. The following six coefficients are the dynamic coefficients of the VECM. We can see that each variable tends to respond mostly to its own lagged changes. The 3-month interest rate has considerably larger coefficients than the 10-year rate indicating that it has stronger serial correlation. The varying signs of the coefficients reveal complicated dynamics..

In Stata use the command `vec` to estimate a VECM with given cointegrating rank $r$ and VAR order $p$.

**Referenced equations:**

$$
    \Delta Y _ {t}=\alpha \beta^{\prime} Y _ {t-1}+\Gamma _ {1} \Delta Y _ {t-1}+\cdots+\Gamma _ {p-1} \Delta Y _ {t-p+1}+a+e _ {t} . \qquad (16.23)
$$

**Note (addendum).** Mathematical completion: Under Trend Model 2, $\Delta Y _ {t} = \alpha(\beta^{\prime}Y _ {t-1} + \mu) + \sum _ {j=1}^{3}\Gamma _ {j}\Delta Y _ {t-j} + e _ {t}$ (`Definition (16.18 VECM trend specifications)`), normalizing the first entry of $\beta$ to ${1}$ gives $\widehat{\beta}^{\prime}Y _ {t-1} + \widehat{\mu} = R _ {3m,t-1} - 1.01\thinspace R _ {10y,t-1} + 1.58$, so at the steady-state attractor ($𝔼[\Delta Y _ {t}] = 0 \implies 𝔼[\beta^{\prime}Y _ {t-1} + \mu] = 0$), $𝔼[R _ {3m,t}] = 1.01\thinspace 𝔼[R _ {10y,t}] - 1.58$ (if $\beta _ {2} = -1$, the average term premium $𝔼[R _ {10y,t} - R _ {3m,t}] = 1.58$ percentage points). By Johansen (1995, Theorem 13.3 and Theorem 13.5) (Lütkepohl (2005, Proposition 7.4)), the normalized restricted-cointegrating parameters $(\widehat{\beta} _ {2}, \widehat{\mu}) = (-1.01, 1.58)$ converge at rate $O _ {p}(n^{-1})$ to a *zero-mean mixed-normal* distribution, so the expectations hypothesis slope restriction $\beta _ {2} = -1$ can be tested directly by the standard normal $t$-statistic $t = (-1.01 - (-1))/0.07 = -0.14$ ($p \approx 0.89$, strongly consistent with a one-for-one spread!), while the adjustment speeds $\widehat{\alpha} = (-0.09, 0.07)^{\prime}$ and short-run $\widehat{\Gamma} _ {1}, \widehat{\Gamma} _ {2}, \widehat{\Gamma} _ {3}$ converge at rate $O _ {p}(n^{-1/2})$ to a normal limit (`Theorem 16.21`), showing both short and long rates actively error-correct ($t = -0.09/0.04 = -2.25$ and $t = 0.07/0.03 = 2.33$; neither variable is weakly exogenous in the sense of Johansen (1992), which would correspond to $\alpha _ {1} = 0$ or $\alpha _ {2} = 0$).

**Note.** Reports Johansen VECM maximum likelihood estimates (Trend Model 2, 3 dynamic lags) for 3-month and 10-year U.S. Treasury rates in Tables 16.4 and 16.5, together with the Stata `vec` command. Section 16.20 VECM Estimation. Source passage: Ch_16/Ch_16.md, lines 1203-1223, 1235-1235; manuscript p. 586-588.

**Note (references).** (1) Johansen, Soren (1995): *Likelihood-Based Inference in Cointegrated Vector Auto-Regressive Models*, Oxford University Press. · [DOI 10.1093/0198774508.001.0001](https://doi.org/10.1093/0198774508.001.0001) (2) Johansen, Søren (1992): “Cointegration in partial systems and the efficiency of single-equation analysis,” *Journal of Econometrics*, 52, 389-402. · [DOI 10.1016/0304-4076(92)90019-n](https://doi.org/10.1016/0304-4076%2892%2990019-n) (3) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)
