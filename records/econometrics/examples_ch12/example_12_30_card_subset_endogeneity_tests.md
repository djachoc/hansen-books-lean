[Econometrics: records](../README.md) / [`examples_ch12`](README.md)

### Example (12.30 Card subset endogeneity tests)

**Depends on:** Example (Section 12.6 College Proximity), Definition (12.30 subset endogeneity Durbin-Wu-Hausman test)

**Statement.**
In Stata, the command `estat endogenous` (adding the variable name to specify which variable to test for exogeneity) after `ivregress` without a robust covariance option reports the $F$ version of this statistic as "Wu-Hausman F". For example, in the Card proximity example using the four instruments *public*, *private*, *age*, and *age*${}^{2}$, if we estimate the equation by 2SLS with a non-robust covariance matrix and then compute the endogeneity test for *education* we find $F=272$ with a p-value of 0.0000, but if we compute the test for *experience* and its square we find $F=2.98$ with a p-value of 0.051. In this model, the assumption of exogeneity with homogenous coefficients is rejected for *education* but the result for *experience* is unclear.

**Note (addendum).** Mathematical completion: Notice why the subset Wu–Hausman $F$ statistic testing exogeneity of `education` alone ($F = 272$, $p = 0.0000$) is vastly larger than the endogeneity test in `Example (12.29 Card control function endogeneity test)` ($F = 5.7$) where `experience` was treated as exogenous: in the four-instrument specification $Z _ {2} = (\mathit{public}, \mathit{private}, \mathit{age}, \mathit{age}^{2})^{\prime}$, augmenting the instrument set with `education` under $ℍ _ {0}$ makes both $\mathit{age}$ and $\mathit{education}$ exogenous instruments simultaneously, which determines $\mathit{experience} = \mathit{age} - \mathit{education} - 6$ *without error* in the first stage (`Example (12.9 Card college proximity IV and reduced form estimates)`) and forces `education` to match the much lower OLS-like slope! Also note that Stata's non-robust `estat endogenous` uses the homoskedastic DWH variance difference (`Definition (12.30 subset endogeneity Durbin-Wu-Hausman test)`); with `, r` specified, Stata reports Wooldridge's (1995) heteroskedasticity-robust regression score/Wald test.

**Note.** Section 12.30 Subset Endogeneity Tests. Source passage: Ch_12/Ch_12.md, lines 2185-2185; manuscript p. 376.

**Note (references).** (1) Wooldridge, Jeffrey M. (1995): “Score diagnostics for linear models estimated by two stage least squares,” in *Advances in Econometrics and Quantitative Economics: Essays in Honor of Professor C. R. Rao*, G. S. Maddala, Peter C. B. Phillips, and T. N. Srinivasan (editors), 66-87. Blackwell. · [ISBN 1-55786-382-2](https://openlibrary.org/isbn/1557863822)
