[Econometrics: records](../README.md) / [`exercises_ch14`](README.md)

### Exercise 14.19

**Depends on:** Definition (14.3 differences and growth rates), Definition (14.23 random walk and explosive AR(1) processes), Definition (14.30 least squares estimator of AR(p) model), Definition (14.34 covariance matrix estimators for AR(p)), Procedure (14.36 test for no serial correlation)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.19** Take the quarterly series *oilpricex* (real price of crude oil) from `FRED-QD`.

(a) Transform the series by taking first differences.
(b) Estimate an AR(4) model. Report using heteroskedastic-consistent standard errors.
(c) Test the hypothesis that the real oil prices is a random walk by testing that the four AR coefficients jointly equal zero.
(d) Interpret the coefficient estimates and test result.

**Note (addendum).** Mathematical completion (problem hypotheses): In part (c), testing $\alpha _ 1 = \alpha _ 2 = \alpha _ 3 = \alpha _ 4 = 0$ in the $\mathop{\mathrm{AR}}\nolimits(4)$ model with intercept for $\Delta \mathit{oilpricex} _ t$ tests the uncorrelated-increment / martingale-difference implication of a random walk (possibly with drift $\alpha _ 0$), under the regularity conditions of `Theorem 14.30` and `Theorem 14.33` applied to the first-differenced series.

**Note.** Section 14.48 Exercises. Source passage: Ch_14/Ch_14.md, lines 2805-2810; manuscript p. 510.
