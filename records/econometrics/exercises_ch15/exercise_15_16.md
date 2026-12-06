[Econometrics: records](../README.md) / [`exercises_ch15`](README.md)

### Exercise 15.16

**Depends on:** Definition (15.9 VAR least squares estimator), Definition (15.12 Akaike information criterion for VAR lag selection), Definition (15.18 orthogonalized shocks and Cholesky recursive structure), Definition (15.19 orthogonalized and cumulative orthogonalized impulse response functions), Definition (15.20 orthogonalized impulse response estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 15.16** Take the monthly series *permit* (building permits), *houst* (housing starts), and *realln* (real estate loans) from FRED-MD. The listed ordering is motivated by transaction timing. A developer is required to obtain a building permit before they start building a house (the latter is known as a "housing start"). A real estate loan is obtained when the house is purchased.

(a) Transform *realln* into growth rates (first difference of logs).
(b) Select an appropriate lag order for the three-variable system by comparing the AIC of VARs of order 1 through 8.
(c) Estimate the VAR model and plot the impulse response functions of housing starts with respect to the three shocks.
(d) Interpret your findings.

**Note (addendum).** Mathematical completion (problem hypotheses): In part (a), assume $\mathit{realln} _ t \gt 0$ for all $t$, and in part (b) compute $\mathop{\mathrm{AIC}}\nolimits(p)$ for all $p \in \lbrace1, \dots, 8\rbrace$ over the identical effective sample conditioning on the maximum lag $\bar{p} = 8$ with $\widehat{\Sigma}(p) \gt 0$ (`Definition (15.12 Akaike information criterion for VAR lag selection)`).

**Note.** Section 15.32 Exercises. Source passage: Ch_15/Ch_15.md, lines 1328-1333; manuscript p. 547.
