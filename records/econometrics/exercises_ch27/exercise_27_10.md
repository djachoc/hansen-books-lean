[Econometrics: records](../README.md) / [`exercises_ch27`](README.md)

### Exercise 27.10

**Depends on:** Definition (27.5 Tobit maximum likelihood estimator), Definition (27.7 censored least absolute deviations estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 27.10 Take the `cps09mar` dataset and the subsample of individuals with at least 12 years of education. Create *wage*=*earnings*/(*hours*$\times$*weeks*) and *lwage*=log(*wage*).

(a) Estimate a linear regression of *lwage* on *education* and *education*^2. Interpret the results.
(b) Suppose the wage data had been capped about &#8203;\$30/hour. Create a variable *cwage* which is *lwage* capped at 3.4. Estimate a linear regression of *cwage* on *education* and *education*^2. How would you interpret these results if you were unaware that the dependent variable was capped?
(c) Suppose you try and fix the problem by omitting the capped observations. Estimate the regression on the subsample of observations for which *cwage* is less than 3.4.
(d) Estimate a Tobit regression of *cwage* on *education* and *education*^2 with upper censoring at 3.4.
(e) Estimate the same regression using CLAD. You may need to impose an upper censoring of 3.3.
(f) Interpret and explain the differences between your results in (a)-(e).

**Note (addendum).** Mathematical completion (problem hypotheses): Include an intercept alongside $\mathit{education}$ and $\mathit{education}^{2}$ in all specifications; in parts (d)–(e), upper censoring $Y = \min(Y^{\ast}, c)$ at $c = 3.4$ (or $c = 3.3$) maps to the lower-censored-at-zero estimators of `Definition (27.5 Tobit maximum likelihood estimator)` and `Definition (27.7 censored least absolute deviations estimator)` via the reflection $c - Y = \max(c - Y^{\ast}, 0)$, and CLAD identification in part (e) requires the uncensored regressor matrix $𝔼[\mathbb{1}\lbrace X'\beta \lt c\rbrace XX']$ to have full rank ${3}$ across observed education levels.

**Note.** Section 27.13 Exercises. Source passage: Ch_27/Ch_27.md, lines 652-659; manuscript p. 868-869.
