[Econometrics: records](../README.md) / [`examples_ch17`](README.md)

### Example (17.27 two-way fixed effects estimates of firm investment equation)

**Depends on:** Example (17.4 pooled regression of firm investment equation), Definition (17.27 two-way error component model and two-way within estimator)

**Statement.**
To illustrate, the fourth column of Table 17.2 presents fixed effects estimates of the investment equation, augmented to included year dummy indicators, and is thus a two-way fixed effects model. In this example the coefficient estimates and standard errors are not greatly affected by the inclusion of the year dummy variables.

**Note (addendum).** Mathematical completion: On the $1970\text{--}1991$ Compustat panel (`Example (17.2 Compustat firm investment panel Invest1993)`), regressing $I _ {i t}$ on once-lagged regressors restricts estimation to ${21}$ years ($1971\text{--}1991$), so adding year fixed effects introduces $T - 1 = 20$ year indicators that absorb aggregate business-cycle, interest-rate, and tax-policy shocks $v _ {t}$ common to all firms in year $t$. Comparing column 4 to column 3 of Table 17.2, $\widehat{\beta} _ {\mathrm{twfe}} = (0.0020, -0.0153, 0.0488)^{\prime}$ is within ${0.35}$ standard errors of one-way $\widehat{\beta} _ {\mathrm{fe}} = (0.0017, -0.0139, 0.0491)^{\prime}$, indicating that aggregate macro time effects have modest covariance with within-firm deviations $(\dot{Q} _ {i,t-1}, \dot{D} _ {i,t-1}, \dot{CF} _ {i,t-1})$ while crucially purging common macro shocks $v _ {t}$ that would otherwise induce cross-firm error correlation $\mathop{\mathrm{cov}}\nolimits(e _ {it}, e _ {jt}) = \sigma _ {v}^{2} \gt 0$ and invalidate one-way firm-clustered standard errors.

**Note.** Section 17.27 Two-Way Error Components. Source passage: Ch_17/Ch_17.md, lines 1414-1414; manuscript p. 631.
