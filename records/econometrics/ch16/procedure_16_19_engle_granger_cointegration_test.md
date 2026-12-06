[Econometrics: records](../README.md) / [`ch16`](README.md)

### Procedure (16.19 Engle-Granger cointegration test)

**Depends on:** Theorem 16.14, Definition (16.18 VECM trend specifications), Definition (16.19 cointegrating regression and Engle-Granger statistic), Theorem 16.20

**Statement.**
Table 16.3: Engle-Granger Cointegration Test Critical Values
| &nbsp; | Intercept | &nbsp; | &nbsp; | Trend | &nbsp; | &nbsp; |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| &nbsp; | $m=2$ | $m=3$ | $m=4$ | $m=2$ | $m=3$ | $m=4$ |
| 0.01\% | -5.07 | -5.44 | -5.81 | -5.52 | -5.82 | -6.12 |
| 0.1\% | -4.54 | -4.93 | -5.28 | -4.96 | -5.28 | -5.60 |
| 1\% | -3.89 | -4.29 | -4.64 | -4.33 | -4.66 | -4.97 |
| 2\% | -3.67 | -4.07 | -4.42 | -3.97 | -4.44 | -4.74 |
| 3\% | -3.53 | -3.93 | -4.28 | -3.86 | -4.30 | -4.61 |
| 4\% | -3.42 | -3.82 | -4.18 | -3.78 | -4.20 | -4.51 |
| 5\% | -3.34 | -3.74 | -4.09 | -3.65 | -4.12 | -4.42 |
| 7\% | -3.20 | -3.61 | -3.96 | -3.50 | -3.98 | -4.29 |
| 10\% | -3.04 | -3.45 | -3.81 | -3.48 | -3.83 | -4.14 |
| 15\% | -2.85 | -3.26 | -3.62 | -3.31 | -3.65 | -3.96 |
| 20\% | -2.70 | -3.11 | -3.47 | -3.16 | -3.50 | -3.81 |
| 30\% | -2.45 | -2.86 | -3.23 | -2.92 | -3.26 | -3.57 |
| 50\% | -2.05 | -2.47 | -2.83 | -2.54 | -2.87 | -3.18 |
| 70\% | -1.65 | -2.08 | -2.45 | -2.16 | -2.49 | -2.80 |
| 90\% | -1.00 | -1.48 | -1.88 | -1.60 | -1.94 | -2.25 |
| 99\% | 0.09 | -0.44 | -0.94 | -0.69 | -1.05 | -1.41 |

Source: Calculated by simulation from one million replications of samples of size $n=10,000$.

The asymptotic critical values ${ }^{17}$ are displayed in Table 16.3. The EG test is one-sided, so rejections occur when the test statistic is less than (more negative than) the critical value. The critical values are a function of the number of variables $m$ and the detrending method.

Let's summarize the Engle-Granger cointegration test: The null hypothesis is that the series are not cointegrated, or equivalently that the equilibrium error is $I(1)$. The alternative hypothesis is cointegration. The regression (16.21) or (16.22) is estimated by least squares to obtain the residual. The ADF test is applied to this residual. This is done by fitting an AR(p) model and testing that the sum of the autoregressive coefficients equal one. Critical values are taken from Table 16.3 according to the trend specification (discussed below) and the number of variables $m$. If the t-statistic is smaller than the appropriate critical value, the null hypothesis of no cointegration is rejected in favor of the hypothesis of cointegrationd. Otherwise, the hypothesis of no cointegration is not rejected.

An important question is which trend model to fit. If the observations are untrended then the intercept regression (16.21) should be fit and the "Intercept" critical values used. If the observations are trended and no constraints are imposed then the trend regression (16.22) should be fit and the "Trend" critical values used. A complication arises in the case of Model 3, which allows the observations to be trended but the trend is excluded from the cointegrating regression. In this cases there are two options. One is to treat the situation as Model 4: estimate regression (16.22) and use the associated critical values. The other option is to estimate (16.21) since the linear trend is not in the cointegrating relationship. In this case the appropriate critical values are from the "Trend" section of the table, but with the row corresponding to $m-1$. This is because one of the unit root processes in regression (16.22) is dominated by a linear trend. For example, if there are $m=3$ variables in the system and (16.21) is estimated, then use the critical values for "Trend" and $m=2$. If there are $m=2$ variables then use the "Case 3" ADF critical values from Table 16.1.

**Referenced equations:**

$$
    Y _ {1 t}=\mu+\beta^{\prime} Y _ {2 t}+u _ {1 t} \qquad (16.21)
$$

$$
    Y _ {1 t}=\mu+\theta t+\beta^{\prime} Y _ {2 t}+u _ {1 t} \qquad (16.22)
$$

**Note (printed slip).** In the Model 3 critical-value rule, the text prints 'with the row corresponding to $m - 1$'; in Table 16.3 the number of variables indexes columns rather than rows, so read 'with the column corresponding to $m - 1$'.

**Note (addendum).** Mathematical completion: Three theoretical properties govern `Procedure (16.19 Engle-Granger cointegration test)`: (1) *Mathematical proof of the* $m - 1$ *critical-value rule under Trend Model 3* (Hansen (1992c) / West (1988)): Suppose $\Delta Y _ {t} = \gamma + u _ {t}$ under $ℍ _ {0} : r = 0$ with nonzero drift $\gamma = (\gamma _ {1}, \gamma _ {2}^{\prime})^{\prime} \ne 0$ ($\gamma _ {2} \ne 0$; if $\gamma _ {2} = 0$ and $\gamma _ {1} \ne 0$, $\widehat{u} _ {1t}$ contains a deterministic trend and $\mathrm{EG} _ {p}$ diverges to ${0}$), and (16.21) is estimated without a time trend. Rotate $Y _ {2t} \in ℝ^{m-1}$ by an orthogonal matrix $𝑸 \in O(m - 1)$ whose last column is $\gamma _ {2}/\Vert\gamma _ {2}\Vert$, so the $(m - 1)$-th rotated regressor satisfies $Z _ {m-1,t} = \Vert\gamma _ {2}\Vert t + O _ {p}(t^{1/2})$ while the first $m - 2$ rotated regressors $(Z _ {1t}, \dots, Z _ {m-2,t})^{\prime}$ have *zero* drift! Under heterogeneous scaling $\mathop{\mathrm{diag}}\nolimits(n^{-1/2}𝑰 _ {m-2}, n^{-1})$, $Z _ {m-1,t}/n \xrightarrow{p} \Vert\gamma _ {2}\Vert r$ acts asymptotically like a deterministic linear trend regressor $r$ (detrending $Y _ {1t}$ and $Z _ {1t}, \dots, Z _ {m-2,t}$ into $W^{\ast\ast}$!), leaving only $(m - 2)$ stochastic $I(1)$ regressors—which is the exact `Theorem 16.20` Trend distribution for $(m - 1)$ total variables (and for $m = 2$, $m - 2 = 0$ stochastic regressors leaves `Theorem 16.14` Case 3)! (2) *Calibration note on Table 16.3*: In the "Trend", $m = 2$ column of Table 16.3, the exact asymptotic $5{\char"25}$ and $10{\char"25}$ quantiles of `Theorem 16.20` are $-3.78$ and $-3.50$ (MacKinnon (1996, 2010); Phillips and Ouliaris (1990, Table IIc)), which appear shifted one row up at $4{\char"25}$ ($-3.78$) and $7{\char"25}$ ($-3.50$) in the printed table. (3) *Limitations relative to Johansen's system test*: Unlike `Definition (16.21 VECM rank likelihood ratio trace statistic)`, $\mathrm{EG} _ {p}$ depends in finite samples (and asymptotically if $\widetilde{\beta} _ {1} = 0$ under $ℍ _ {1}$) on which coordinate is chosen as $Y _ {1t}$, and tests only $r = 0$ vs $r \ge 1$ without identifying $r$ when $m \ge 3$.

**Note.** Provides asymptotic critical values (Table 16.3) and step-by-step implementation and trend-selection rules for the left-tailed Engle-Granger test of $ℍ _ 0: r = 0$. Section 16.19 Cointegrating Regression. Source passage: Ch_16/Ch_16.md, lines 1150-1177; manuscript p. 585-586.

**Note (references).** (1) Hansen, Bruce E. (1992): “Efficient estimation and testing of cointegrating vectors in the presence of deterministic trends,” *Journal of Econometrics*, 53, 87-121. · [DOI 10.1016/0304-4076(92)90081-2](https://doi.org/10.1016/0304-4076%2892%2990081-2) (2) MacKinnon, James G. (1996): “Numerical distribution functions for unit root and cointegration tests,” *Journal of Applied Econometrics*, 11, 601-618. · [DOI 10.1002/(sici)1099-1255(199611)11:6<601::aid-jae417>3.0.co;2-t](https://doi.org/10.1002/%28sici%291099-1255%28199611%2911:6%3C601::aid-jae417%3E3.0.co;2-t) (3) MacKinnon, James G. (2010): “Critical values for cointegration tests,” Queen's Economics Department Working Paper 1227, Queen's University. · No DOI, ISBN or JSTOR identifier found. (4) Phillips, Peter C. B. and Sam Ouliaris (1990): “Asymptotic properties of residual based tests for cointegration,” *Econometrica*, 58, 165-193. · [DOI 10.2307/2938339](https://doi.org/10.2307/2938339) (5) West, Kenneth D. (1988): “Asymptotic normality, when regressors have a unit root,” *Econometrica*, 56, 1397-1417. · [DOI 10.2307/1913104](https://doi.org/10.2307/1913104)
