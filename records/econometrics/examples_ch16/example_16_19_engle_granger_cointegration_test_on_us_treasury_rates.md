[Econometrics: records](../README.md) / [`examples_ch16`](README.md)

### Example (16.19 Engle-Granger cointegration test on US Treasury rates)

**Depends on:** Definition (16.19 cointegrating regression and Engle-Granger statistic), Theorem 16.19, Theorem 16.20, Procedure (16.19 Engle-Granger cointegration test), Example (16.17 US Treasury interest rate spread and error correction)

**Statement.**
Theorem 16.19 shows that the estimator converges at the superconsistent $O _ {p}\left(n^{-1}\right)$ rate. This was discovered by Stock (1987) and the asymptotic distribution derived by Park and Phillips (1988). The asymptotic distribution is non-standard due to the serial correlation terms. Take our empirical example. A least squares regression of the 3-month interest rate on the 10-year interest rate yields the estimated equation $\widehat{Y} _ {1 t}=1.03 Y _ {2 t}-1.71$.

Under $ℍ _ {0}, Z _ {t}=\beta^{\prime} Y _ {t}$ is $I(1)$ yet under $ℍ _ {1} Z _ {t}$ is $I(0)$. When $\beta$ is known $ℍ _ {0}$ can be tested by appying a univariate ADF test on $Z _ {t}$. Take the interest rate example. We already conjectured that the interest rate spread is stationary which is the same as the hypothesis that $\beta=1$ is the cointegrating coefficient. Using this value we computed $\mathrm{ADF}=-4.0$ with an asymptotic p-value less than 0.01 . Hence we are able to reject the null hypothesis of a unit root in the spread, or equivalently reject the null hypothesis of no cointegration.

To illustrate, take the interest rate application. These variables are non-trended so we use model (16.21) with the "Intercept" critical values. The least squares residuals are $\widehat{u} _ {1 t}=\widehat{Y} _ {1 t}-1.03 Y _ {2 t}-1.7$. Applying an ADF test with $p=8$ we obtain $\mathrm{EG}=-4.0$. This is smaller than the 1\% asymptotic critical value of -3.9 from Table 16.3. We therefore reject the hypothesis of no cointegration, supporting the hypothesis that the pair are cointegrated.

**Referenced equations:**

$$
    Y _ {1 t}=\mu+\beta^{\prime} Y _ {2 t}+u _ {1 t} \qquad (16.21)
$$

**Note (printed slip).** The residual formula prints $\widehat{u} _ {1t} = \widehat{Y} _ {1t} - 1.03 Y _ {2t} - 1.7$; since the fitted regression reported earlier in Section 16.19 is $\widehat{Y} _ {1t} = 1.03 Y _ {2t} - 1.71$, the residual is $\widehat{u} _ {1t} = Y _ {1t} - \widehat{Y} _ {1t} = Y _ {1t} - 1.03 Y _ {2t} + 1.71$.

**Note (addendum).** Mathematical completion: Notice why `Example (16.19 Engle-Granger cointegration test on US Treasury rates)` intentionally omits OLS standard errors on $\widehat{Y} _ {1t} = 1.03\thinspace Y _ {2t} - 1.71$: by `Theorem 16.19`, although $\widehat{\beta} = 1.03$ is $O _ {p}(n^{-1})$ super-consistent, its limiting distribution $(\int _ {0}^{1}B _ {2}^{\ast}B _ {2}^{\ast\prime})^{-1}(\int _ {0}^{1}B _ {2}^{\ast}\thinspace dB _ {1} + \Sigma _ {21} + \Lambda _ {21})$ suffers from non-pivotal endogeneity ($\Omega _ {21} \ne 0$) and serial-correlation ($\Sigma _ {21} + \Lambda _ {21} \ne 0$) bias, invalidating classical OLS $t$-tests of $ℍ _ {0} : \beta = 1$ (unlike the Johansen VECM MLE in `Example (16.20 VECM estimation on US Treasury interest rates)`, where $\widehat{\beta} _ {2} = -1.01$ has a valid mixed-normal standard error ${0.07}$!). Also verify the lag-order convention: $\mathrm{EG} _ {p}$ with $p = 8$ fits an $\mathop{\mathrm{AR}}\nolimits(8)$ to $\widehat{u} _ {1t}$ without intercept (`Definition (16.19 cointegrating regression and Engle-Granger statistic)`), i.e., ${7}$ lagged differences $\Delta\widehat{u} _ {1,t-1}, \dots, \Delta\widehat{u} _ {1,t-7}$, and compares $\mathrm{EG} _ {8} = -4.0$ against the "Intercept", $m = 2$, $1{\char"25}$ critical value $-3.89$ (rounded to $-3.9$ in text) of Table 16.3.

**Note.** Estimates the bivariate cointegrating regression for 3-month and 10-year U.S. Treasury interest rates and applies both the known-spread ADF test and the Engle-Granger residual test ($\mathrm{EG} = -4.0$, rejecting no cointegration at the $1{\char"25}$ level). Section 16.19 Cointegrating Regression. Source passage: Ch_16/Ch_16.md, lines 1121-1121, 1134-1134, 1179-1179; manuscript p. 584-586.

**Note (references).** (1) Park, Joon Y. and Peter C. B. Phillips (1988): “Statistical inference in regressions with integrated processes: Part 1,” *Econometric Theory*, 4, 468-497. · [DOI 10.1017/s0266466600013402](https://doi.org/10.1017/s0266466600013402) (2) Stock, James H. (1987): “Asymptotic properties of least squares estimators of cointegrating vectors,” *Econometrica,* 55, 1035-1056. · [DOI 10.2307/1911260](https://doi.org/10.2307/1911260)
