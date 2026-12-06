[Econometrics: records](../README.md) / [`examples_ch12`](README.md)

### Example (12.31 Card Sargan overidentification tests)

**Depends on:** Example (Section 12.6 College Proximity), Theorem 12.16

**Statement.**
We illustrate the methods with the Card college proximity example. We have estimated two overidentified models by 2SLS in columns 4 \& 5 of Table 12.1. In each case the number of overidentifying restrictions is 1. We report the Sargan statistic and its asymptotic p-value (calculated using the $\chi _ {1}^{2}$ distribution) in the table. Both p-values (0.37 and 0.47) are far from significant indicating that there is no evidence that the models are misspecified.

**Note (addendum).** Mathematical completion: Two methodological observations apply to the Sargan entries in `Table 12.1`: (1) In `Section 12.42`, Columns 4–6 of `Table 12.1` are estimated with heteroskedasticity-robust standard errors (`, r`), whereas the classical Sargan statistic (12.67) requires conditional homoskedasticity $𝔼[e^{2} \mid Z] = \sigma^{2}$ (`Theorem 12.16`); under conditional heteroskedasticity, valid overidentification testing uses either Hansen's two-step GMM $J$ statistic (`Theorem 13.14`) or the recentered pairs-bootstrap Sargan $p$-value $p^{\ast}$ (`Procedure (12.33 recentered bootstrap Sargan overidentification test)`). (2) In Column 6 (LIML), the reported overidentification statistic ${0.82}$ ($p = 0.37$) is the Anderson and Rubin (1950, Theorem 4) likelihood-ratio statistic $n(\widehat{\kappa} - 1)$, which is first-order asymptotically equivalent to Sargan's $S = 0.82$ under homoskedasticity (`Result (12.19 asymptotic equivalence of LIML and 2SLS)`).

**Note.** Section 12.31 OverIdentification Tests. Source passage: Ch_12/Ch_12.md, lines 2254-2254; manuscript p. 378.

**Note (references).** (1) Anderson, Theodore W. and Herman Rubin (1950): “The asymptotic properties of estimates of the parameters of a single equation in a complete system of stochastic equations,” *The Annals of Mathematical Statistics*, 21, 570-582. · [DOI 10.1214/aoms/1177729752](https://doi.org/10.1214/aoms/1177729752)
