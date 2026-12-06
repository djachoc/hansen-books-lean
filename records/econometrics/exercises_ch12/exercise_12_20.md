[Econometrics: records](../README.md) / [`exercises_ch12`](README.md)

### Exercise 12.20

**Depends on:** Definition (12.12 two-stage least squares estimator), Definition (12.12 projection-matrix and fitted-value representations of 2SLS)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.20** The model is $Y=X^{\prime} \beta+e$ with $𝔼[Z e]=0$. An economist wants to obtain the 2SLS estimates and standard errors for $\beta$. He uses the following steps

- Regresses $X$ on $Z$, obtains the predicted values $\widehat{X}$.
- Regresses $Y$ on $\widehat{X}$, obtains the coefficient estimate $\widehat{\beta}$ and standard error $s(\widehat{\beta})$ from this regression.

Is this correct? Does this produce the 2SLS estimates and standard errors?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume an i.i.d. sample $(Y _ {i}, X _ {i}, Z _ {i}) _ {i=1}^{n}$ satisfying `Assumption 12.2` with finite-sample $𝒁^{\prime}𝒁 \gt 0$ and $\mathop{\mathrm{rank}}\nolimits(𝒁^{\prime}𝑿) = k$ so both least-squares steps are uniquely defined.

**Note.** Examines two-step OLS computation of 2SLS point estimates and standard errors analyzed in Result (12.18 invalidity of second-stage OLS residuals and standard errors in 2SLS). Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3618-3623; manuscript p. 411.
