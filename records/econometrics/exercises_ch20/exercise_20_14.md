[Econometrics: records](../README.md) / [`exercises_ch20`](README.md)

### Exercise 20.14

**Depends on:** Definition (20.1 series least squares estimator), Definition (20.5 spline regression model and sieve basis), Definition (20.17 cross-validation criterion), Definition (20.18 conditional variance and HC3 standard error), Definition (20.20 pointwise confidence interval)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.14** Take the cps09mar dataset (full sample).

(a) Estimate quadratic spline regressions of $\log$ (wage) on education. Estimate four models: (1) no knots (a quadratic); (2) one knot at 10 years; (3) three knots at 5, 10, and 15; (4) four knots at 4, 8, 12, \& 16. Plot the four estimates. Intrepret your findings.
(b) Compare the four splines models using either cross-validation or AIC. Which is the preferred specification?
(c) For your selected specification plot the estimated regression function along with 95\% pointwise confidence intervals. Intrepret your findings.

(d) If you also estimated a polynomial specification do you prefer the polynomial or the quadratic spline estimates?

**Note (addendum).** Mathematical completion (problem hypotheses): Because `education` in `cps09mar` is discrete, verify for each knot set—especially specification (4) with knots ${\lbrace4, 8, 12, 16\rbrace}$ ($K = 7$)—that the observed discrete support values of `education` render the truncated-power columns $(1, x, x^{2}, (x - \tau _ {1}) _ {+}^{2}, \dots, (x - \tau _ {N}) _ {+}^{2})$ linearly independent on every leave-one-out subsample ($h _ {Kii} \lt 1$; e.g., if `education` has at most one distinct observed value strictly above ${16}$, $(x - 16) _ {+}^{2}$ can become collinear or unit-leverage if a single observation lies at the top category); for AIC use `Definition (28.2 linear regression BIC AIC and CV)`.

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1474-1480; manuscript p. 744.
