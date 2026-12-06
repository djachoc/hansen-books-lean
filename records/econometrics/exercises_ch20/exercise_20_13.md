[Econometrics: records](../README.md) / [`exercises_ch20`](README.md)

### Exercise 20.13

**Depends on:** Definition (20.1 series least squares estimator), Definition (20.5 spline regression model and sieve basis), Definition (20.17 cross-validation criterion), Definition (20.18 conditional variance and HC3 standard error), Definition (20.20 pointwise confidence interval)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.13** Take the cps09mar dataset (full sample).

(a) Estimate quadratic spline regressions of $\log$ (wage) on experience. Estimate four models: (1) no knots (a quadratic); (2) one knot at 20 years; (3) two knots at 20 and 40; (4) four knots at 10, 20, 30, \& 40. Plot the four estimates. Intrepret your findings.
(b) Compare the four splines models using either cross-validation or AIC. Which is the preferred specification?
(c) For your selected specification plot the estimated regression function along with 95\% pointwise confidence intervals. Intrepret your findings.
(d) If you also estimated a polynomial specification do you prefer the polynomial or the quadratic spline estimates?

**Note (addendum).** Mathematical completion (problem hypotheses): Under `Definition (20.5 spline regression model and sieve basis)`, the four quadratic spline specifications ($p = 2$, $N \in \lbrace0, 1, 2, 4\rbrace$) have dimensions $K = 3 + N \in \lbrace3, 4, 5, 7\rbrace$; if comparing via AIC rather than $\mathop{\mathrm{CV}}\nolimits(K)$ in (20.32), use `Definition (28.2 linear regression BIC AIC and CV)` with each model's respective parameter count $K \in \lbrace3, 4, 5, 7\rbrace$.

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1467-1472; manuscript p. 744.
