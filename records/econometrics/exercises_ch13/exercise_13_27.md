[Econometrics: records](../README.md) / [`exercises_ch13`](README.md)

### Exercise 13.27

**Depends on:** Definition (13.8 efficient GMM estimator), Definition (13.10 two-step GMM and weight matrix estimators), Definition (13.12 GMM covariance matrix estimators and standard errors), Definition (13.21 GMM overidentification statistic), Exercise 12.22

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.27** Continuation of Exercise 12.22, based on the empirical work reported in Acemoglu, Johnson, and Robinson (2001).

(a) Re-estimate the model estimated in part (j) by efficient GMM. Use the 2SLS estimates as the first-step for the weight matrix and then calculate the GMM estimator using this weight matrix without further iteration. Report the estimates and standard errors.

(b) Calculate and report the $J$ statistic for overidentification.
(c) Compare the GMM and 2SLS estimates. Discuss your findings.

**Note (addendum).** Mathematical completion (problem hypotheses): In part (a), "the model estimated in part (j)" refers to the overidentified structural specification of `Exercise 12.22` part (i) (instrumenting *risk* with both $\log(\mathit{mortality})$ and $[\log(\mathit{mortality})]^{2}$, evaluated for instrument strength in part (j)); specify whether the uncentered covariance estimator (13.8) (Stata's *ivregress gmm* default) or centered estimator (13.9) (*center* option) is used for the two-step weight matrix, covariance matrix (13.10)/(13.11), and $J$ statistic.

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1233-1238; manuscript p. 441-442.

**Note (references).** (1) Acemoglu, Daron, Simon Johnson, James A. Robinson (2001): “The Colonial Origins of Comparative Development: An Empirical Investigation,” *American Economic Review*, 91, 1369-1401. · [DOI 10.1257/aer.91.5.1369](https://doi.org/10.1257/aer.91.5.1369)
