[Econometrics: records](../README.md) / [`exercises_ch20`](README.md)

### Exercise 20.11

**Depends on:** Definition (20.1 series least squares estimator), Definition (20.2 polynomial regression model), Definition (20.18 conditional variance and HC3 standard error), Definition (20.20 pointwise confidence interval)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.11** Take the cps09mar dataset (full sample).

(a) Estimate a $6{ }^{\text {th }}$ order polynomial regression of $\log$ (wage) on education. To reduce the ill-conditioned problem first rescale education to lie in the interval [0, 1].
(b) Plot the estimated regression function along with $95 {\char"25}$ pointwise confidence intervals.

**Note (addendum).** Mathematical completion (problem hypotheses): In `cps09mar`, `education` is recorded on a finite discrete set of attainment categories; full column rank of the $6^{\text{th}}$-order polynomial design matrix ($K = 7$) requires at least ${7}$ distinct observed values of `education` in the sample (`Definition (20.2 polynomial regression model)`), and plotting $\widehat{m} _ {7}(x)$ with HC3 pointwise intervals (20.33) in original education years requires mapping grid points $x$ through the same min-max affine transformation $u = (x - \text{educ} _ {\min})/(\text{educ} _ {\max} - \text{educ} _ {\min})$ used in estimation.

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1457-1460; manuscript p. 744.
