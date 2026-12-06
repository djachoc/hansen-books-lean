[Econometrics: records](../README.md) / [`exercises_ch14`](README.md)

### Exercise 14.22

**Depends on:** Definition (14.3 differences and growth rates), Definition (14.34 covariance matrix estimators for AR(p)), Definition (14.35 HAC and Newey-West covariance matrix estimators), Definition (14.41 static distributed lag and AR-DL models), Definition (14.44 Granger causality), Procedure (14.44 Wald or F test for Granger causality)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.22** Take the quarterly series *gdpc1* (real GDP) and *houst* (housing starts) from `FRED-QD`. "Housing starts" are the number of new houses on which construction is started.

(a) Transform the real GDP series into its one quarter growth rate.
(b) Estimate a distributed lag regression of GDP growth on housing starts. Use lags 1 through 4. Which standard error method is appropriate?
(c) Estimate an autoregressive distributed lag regression of GDP growth on housing starts. Use lags 1 through 2 for GDP growth and 1 through 4 for housing starts.
(d) Test the hypothesis that housing starts does not Granger cause GDP growth.
(e) Interpret your results.

**Note.** Section 14.48 Exercises. Source passage: Ch_14/Ch_14.md, lines 2826-2832; manuscript p. 511.
