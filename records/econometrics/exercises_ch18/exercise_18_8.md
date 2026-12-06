[Econometrics: records](../README.md) / [`exercises_ch18`](README.md)

### Exercise 18.8

**Depends on:** Example (Section 18.7 Do Blue Laws Affect Liquor Sales)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 18.8 Use the datafile BMN2016 on the textbook webpage. The authors report results for liquor sales. The data file contains the same information for beer and wine sales. For either beer or wine sales, estimate diff-in-diff models similar to (18.7) and (18.8) and interpret your results. Some relevant variables are *id* (state identification), *year*, *unempw* (unemployment rate). For beer the relevant variables are *logbeer* (log of beer sales), *beeronsun* (number of hours of allowed on-premise sales), *beeroffsun* (number of hours of allowed off-premise sales), *beerOnOutflows*, *beerOffOutflows*. For wine the variables have similar names.

**Referenced equations:**

$$
    \begin{aligned}
    Y _ {i t}= & \underset{(0.003)}{0.011} \mathit{OnHours} _ {i t}+\underset{(0.003)}{0.003} \mathit{OffHours} _ {i t}-\underset{(0.004)}{0.013} UR _ {i t} \cr
    & +\underset{(0.008)}{0.029} \mathit{OnOutFlows} _ {i t}-\underset{(0.010)}{0.000} \mathit{OffOutFlows} _ {i t}+u _ {i}+v _ {t}+\varepsilon _ {i t} .
    \end{aligned}
    \qquad (18.7)
$$

$$
    \begin{aligned}
    Y _ {i t}= & \underset{(0.002)}{0.000} \mathit{OnHours} _ {i t}+\underset{(0.002)}{0.002} \mathit{OffHours} _ {i t}-\underset{(0.004)}{0.015} UR _ {i t} \cr
    & +\underset{(0.005)}{0.005} \mathit{OnOutFlows} _ {i t}-\underset{(0.005)}{0.005} \mathit{OffOutFlows} _ {i t}+t w _ {i}+u _ {i}+v _ {t}+\varepsilon _ {i t} .
    \end{aligned}
    \qquad (18.8)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Because `BMN2016` is an unbalanced state-year panel with logarithmic outcomes, estimating the analogues of (18.7) and (18.8) requires strictly positive per-capita beer/wine sales on the estimation sample, omitting one year dummy in the (18.7) specification and *two* year dummies in the state-trend specification (18.8) to prevent collinearity with $(u _ {i}, t w _ {i})$, retaining states with $T _ {i} \ge 3$ observed years for positive within-detrended variation in (18.8), and clustering standard errors by state (`id`).

**Note.** Section 18.10 Exercises. Source passage: Ch_18/Ch_18.md, lines 411-411; manuscript p. 669.
