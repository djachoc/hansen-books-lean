[Econometrics: records](../README.md) / [`exercises_ch29`](README.md)

### Exercise 29.9

**Depends on:** Definition (29.8 Lasso estimator), Definition (29.9 K-fold CV and 1se rule for Lasso)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 29.9** Take the cpsmar09 dataset and the subsample of Asian women $(n=1149)$. Estimate a Lasso linear regression of log(wage) on the following variables: *education*; dummies for *education* equalling 12, 13, 14, 15, 16, 18, and 20; *experience/40* in powers from 1 to 9; dummies for marriage categories married, divorced, separated, widowed, never married; dummies for the four regions; dummy for union membership. Report the estimated model and coefficients.

**Note (addendum).** Mathematical completion (problem hypotheses): Because the listed regressors include exhaustive dummy sets for all five marital categories and all four geographic regions, including an unpenalized intercept introduces exact collinearity among the unpenalized/dummy columns (which penalized Lasso handles, unlike OLS, but requires fixing whether an unpenalized intercept is included or reference categories are omitted); replicability also requires specifying regressor standardization (mean zero, unit variance), the number of CV folds $K$, the penalty selection rule (`lambda.min` vs `1se`), and the random-number seed for the $K$-fold partition.

**Note.** Section 29.24 Exercises. Source passage: Ch_29/Ch_29.md, lines 1269-1269; manuscript p. 956.
