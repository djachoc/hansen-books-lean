[Econometrics: records](../README.md) / [`examples_ch25`](README.md)

### Example (Section 25.10 Application)

**Depends on:** Definition (25.3 probit model), Definition (25.3 logit model), Definition (25.5 binary choice log-likelihood and MLE), Definition (25.8 logit and probit covariance matrix estimators), Definition (25.9 average marginal effect and estimators)

**Statement.**
We illustrate with an application to the probability of marriage using the cps09mar dataset. We use the subsample of men with ages up to ${35}(n=9137)$. We include as regressors an individual's age, education, and indicators for Black, Asian, Hispanic, and three regions. We estimate linear logit and linear probit models, calculate coefficients and average marginal effects, and report robust standard errors. The results are reported in Table 25.1.

Reading the tables you will see that the logit and probit coefficient estimates all have the same signs but the logit coefficients are larger in magnitude. We see that the probability of marriage is increasing in age, is lower for Black individuals, and varies across geographic regions. The coefficients themselves are difficult to intepret so it is better to focus on the estimated marginal effects. Doing so, we see that the logit and probit estimates are essentially identical. This is a common finding in empirical applications when both provide good approximations to the response probability. Examining the coefficients further we see that the probability of marriage increases about 4.5\% for each year of age. The point estimate of the impact of education is 0.3\% per year of education, which is a small magnitude. Black men are married with a reduced probability of 15\% relative to the omitted category (men who are not Black, Asian, nor Hispanic). The estimated marginal effects for Asian and Hispanic men are small (1\% and -2\%, respectively) relative to the omitted category. Comparing regions we see that marriage rates are about 6-8\% higher in the Midwest, South, and West relative to the NorthEast (the omitted category). Equivalently, men in the NorthEast have a reduced probability of about 7\% relative to the rest of the country.

Two messages from this application are that the choice of logit versus probit is unimportant and that it is better to focus on marginal effects than coefficients. A hidden message is that (as for all econometric applications) model specification is critically important. The estimates in Table 25.1 are for men with ages 19-35. This choice was made so that the response probability would be well modeled with a single linear term in age. If instead the estimates were calculated on the full sample (and still using a linear specification) then the estimated marginal effect of age would have been 1\% per year rather than 4.5\%, a large mis-estimate of the effect of age on marriage probability.

Table 25.1: Binary Choice Regressions for Marriage
| &nbsp; | Logit | &nbsp; | Probit | &nbsp; |
| :--- | :---: | :---: | :---: | :---: |
| &nbsp; | Coefficient | AME | Coefficient | AME |
| age | 0.217 | 0.044 | 0.132 | 0.045 |
| &nbsp; | (0.006) | (0.001) | (0.003) | (0.001) |
| education | 0.014 | 0.003 | 0.009 | 0.003 |
| &nbsp; | (0.010) | (0.002) | (0.006) | (0.002) |
| Black | -0.767 | -0.156 | -0.454 | -0.153 |
| &nbsp; | (0.092) | (0.018) | (0.054) | (0.018) |
| Asian | 0.033 | 0.007 | 0.025 | 0.008 |
| &nbsp; | (0.103) | (0.021) | (0.063) | (0.021) |
| Hispanic | -0.084 | -0.017 | -0.048 | -0.017 |
| &nbsp; | (0.063) | (0.013) | (0.038) | (0.013) |
| MidWest | 0.272 | 0.056 | 0.165 | 0.056 |
| &nbsp; | (0.074) | (0.011) | (0.045) | (0.015) |
| South | 0.338 | 0.069 | 0.203 | 0.069 |
| &nbsp; | (0.070) | (0.014) | (0.043) | (0.014) |
| West | 0.383 | 0.078 | 0.228 | 0.077 |
| &nbsp; | (0.072) | (0.015) | (0.044) | (0.015) |
| Intercept | -6.45 | &nbsp; | -3.93 | &nbsp; |
| &nbsp; | (0.21) | &nbsp; | (0.12) | &nbsp; |

**Note (addendum).** Mathematical completion: Two numerical cross-checks illuminate Table 25.1: (1) Across all eight non-intercept regressors (and the intercept $-6.45 / -3.93 = 1.641$), the logit-to-probit coefficient ratios $\widehat{\beta} _ {j}^{\mathrm{logit}} / \widehat{\beta} _ {j}^{\mathrm{probit}}$ lie in $[1.56, 1.75]$ (e.g., $\mathit{age}$: ${0.217}/0.132 = 1.644$; $\mathit{Black}$: $-0.767/(-0.454) = 1.689$; $\mathit{West}$: ${0.383}/0.228 = 1.680$), sitting between the zero-index density ratio $\phi(0)/\Lambda^{\prime}(0) = 4/\sqrt{2\pi} \approx 1.596$ and the latent standard-deviation ratio $\pi/\sqrt{3} \approx 1.814$ (`Result (25.4 scale non-identification and identified parameters)`). (2) Dividing each reported $\widehat{\mathrm{AME}} _ {j}$ by $\widehat{\beta} _ {j}$ yields a nearly constant factor $\bar{g} _ {n}^{\mathrm{logit}} = n^{-1}\sum _ {i=1}^{n}\Lambda^{\prime}(X _ {i}^{\prime}\widehat{\beta}^{\mathrm{logit}}) \approx 0.203$ for logit (${0.044}/0.217 = 0.203$, $-0.156/(-0.767) = 0.203$, ${0.078}/0.383 = 0.204$) and $\bar{g} _ {n}^{\mathrm{probit}} = n^{-1}\sum _ {i=1}^{n}\phi(X _ {i}^{\prime}\widehat{\beta}^{\mathrm{probit}}) \approx 0.339$ for probit (${0.045}/0.132 = 0.341$, $-0.153/(-0.454) = 0.337$, ${0.077}/0.228 = 0.338$), confirming that Table 25.1 evaluates $\widehat{\mathrm{AME}} = \widehat{\beta}\bar{g} _ {n}$ from `Definition (25.9 average marginal effect and estimators)` even for the binary indicator variables (note also that the Logit AME standard error `(0.011)` on `MidWest` is slightly smaller than `0.074 * 0.204 = 0.0151` and Probit's `(0.015)`, likely a digit slip for `(0.015)`).

**Note.** Section 25.10 Application. Source passage: Ch_25/Ch_25.md, lines 470-474, 486-507; manuscript p. 821-822.
