[Econometrics: records](../README.md) / [`exercises_ch09`](README.md)

### Exercise 9.28

**Depends on:** Definition (9.9 Wald statistic), Definition (9.14 F statistic), Definition (9.7 asymptotic p-value), Example (Section 4.19 Empirical Example)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 9.28** Using the `cps09mar` dataset and the subsample of non-Hispanic Black individuals (race code = 2) test the hypothesis that marriage status does not affect mean wages.

(a) Take the regression reported in Table 4.1. Which variables will need to be omitted to estimate a regression for this subsample?

(b) Express the hypothesis "marriage status does not affect mean wages" as a restriction on the coefficients. How many restrictions is this?

(c) Find the Wald (or F) statistic for this hypothesis. What is the appropriate distribution for the test statistic? Calculate the p-value of the test.

(d) What do you conclude?

**Note (printed slip).** Part (a) refers to “the regression reported in Table 4.1”; the wage regression with the marriage indicators is Table 4.2 (Section 4.19).

**Note (addendum).** Mathematical completion (problem hypotheses): Assume that on the $\mathit{race} = 2$ subsample, after dropping regressors invariant or collinear within that single race category, the remaining design matrix has full column rank and satisfies `Assumption 7.2` and `Assumption 7.4` conditional on the subpopulation.

**Note.** Section 9.24 Exercises. Source passage: Ch_09/Ch_09.md, lines 1311-1319; manuscript p. 256.
