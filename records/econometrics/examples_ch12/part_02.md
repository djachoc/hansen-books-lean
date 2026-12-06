[Econometrics: records](../README.md) / [`examples_ch12`](../examples_ch12.md) / part 2 of 2

### Example (12.13 Card college proximity LIML estimates)

**Depends on:** Example (Section 12.6 College Proximity), Definition (12.13 limited information maximum likelihood estimator)

**Statement.**
Returning to the Card college proximity example we now present the LIML estimates of the equation with the two instruments (public, private). They are reported in the final column of Table 12.1. They are quite similar to the 2SLS estimates.

The LIML estimator may be calculated in Stata using the `ivregress liml` command.

**Note (addendum).** Mathematical completion: Quantitatively, the close agreement between 2SLS(a) ($\widehat{\beta} _ {2\mathrm{sls},\mathit{edu}} = 0.161$, s.e. ${0.040}$) and LIML ($\widehat{\beta} _ {\mathrm{liml},\mathit{edu}} = 0.164$, s.e. ${0.042}$) in `Table 12.1` reflects both strong identification ($\mathrm{F} = 13.87$, single overidentifying restriction $\ell - k = 1$) and tiny eigenvalue excess $\widehat{\mu} = \widehat{\kappa} - 1$: from `Table 12.1`, the Anderson–Rubin / Sargan statistic is $n\widehat{\mu} \approx 0.82$ on $n = 3{,}010$ observations, so $\widehat{\kappa} \approx 1 + 0.82/3010 \approx 1.00027$, making the k-class shift $-\widehat{\mu}𝑴 _ {𝒁}$ in `Result (12.19 asymptotic equivalence of LIML and 2SLS)` negligible.

**Note.** Section 12.13 Limited Information Maximum Likelihood. Source passage: Ch_12/Ch_12.md, lines 905-907; manuscript p. 349.

---

### Example (12.20 Card return to experience delta method estimates)

**Depends on:** Example (Section 12.6 College Proximity), Theorem 12.5

**Statement.**
For example, let's take the parameter estimates from the fifth column of Table 12.1, which are the 2SLS estimates with three endogenous regressors and four excluded instruments. Suppose we are interested in the return to experience, which depends on the level of experience. The estimated return at experience $=10$ is $0.047-0.032 \times 2 \times 10 / 100=0.041$ and its standard error is 0.003. This implies a 4\% increase in wages per year of experience and is precisely estimated. Or suppose we are interested in the level of experience at which the function maximizes. The estimate is $50 \times 0.047 / 0.032=73$. This has a standard error of 249 . The large standard error implies that the estimate (73 years of experience) is without precision and is thus uninformative.

**Note (addendum).** Mathematical completion: Writing the quadratic log-wage profile in experience as $m(x; \beta) := \beta _ {\mathrm{exp}}x + \beta _ {\mathrm{exp}^{2}}(x^{2}/100)$ with 2SLS(b) point estimates $(\widehat{\beta} _ {\mathrm{exp}}, \widehat{\beta} _ {\mathrm{exp}^{2}}) = (0.047, -0.032)$ from `Table 12.1` Column 5, both delta-method calculations (`Theorem 12.5`) follow explicitly: (1) The marginal return at $x = 10$ is the *linear* functional $r _ {1}(\beta) = \frac{\partial m}{\partial x}(10; \beta) = \beta _ {\mathrm{exp}} + 0.2\beta _ {\mathrm{exp}^{2}} = 0.047 + 0.2(-0.032) = 0.0406 \approx 0.041$, whose constant gradient $(1, 0.2)^{\prime}$ exploits strong negative covariance between $\widehat{\beta} _ {\mathrm{exp}}$ and $\widehat{\beta} _ {\mathrm{exp}^{2}}$ to achieve a tight standard error of ${0.003}$ even though the individual standard errors are ${0.025}$ and ${0.127}$! (2) Assuming strict concavity $\beta _ {\mathrm{exp}^{2}} \lt 0$, the maximizing experience level solves $\beta _ {\mathrm{exp}} + \frac{2}{100}\beta _ {\mathrm{exp}^{2}}x^{\ast} = 0$, giving the nonlinear ratio $r _ {2}(\beta) = -\frac{50\beta _ {\mathrm{exp}}}{\beta _ {\mathrm{exp}^{2}}}$, estimated at $-50(0.047)/(-0.032) = 73.4375 \approx 73$. Its Jacobian with respect to $(\beta _ {\mathrm{exp}}, \beta _ {\mathrm{exp}^{2}})$ is $\big(-\frac{50}{\beta _ {\mathrm{exp}^{2}}}, \frac{50\beta _ {\mathrm{exp}}}{\beta _ {\mathrm{exp}^{2}}^{2}}\big)^{\prime} \approx (1562.5, 2294.9)^{\prime}$ at the point estimates; because $\widehat{\beta} _ {\mathrm{exp}^{2}} = -0.032$ is within ${0.25}$ standard errors of ${0}$ (near violation of the open-domain condition $\beta _ {\mathrm{exp}^{2}} \neq 0$ in `Assumption 7.3`), dividing by $\widehat{\beta} _ {\mathrm{exp}^{2}}^{2} \approx 0.00102$ inflates the delta-method standard error to ${249}$ (where weak-denominator ratio inference via Fieller (1954, Section 3) produces an unbounded confidence region).

**Note.** Section 12.20 Functions of Parameters. Source passage: Ch_12/Ch_12.md, lines 1315-1315; manuscript p. 358.

**Note (references).** (1) Fieller, Edgar C. (1954): “Some problems in interval estimation,” *Journal of the Royal Statistical Society: Series B*, 16, 175-185. · [DOI 10.1111/j.2517-6161.1954.tb00159.x](https://doi.org/10.1111/j.2517-6161.1954.tb00159.x)

---

### Example (12.21 Card joint Wald test for experience effects)

**Depends on:** Example (Section 12.6 College Proximity), Theorem 12.6

**Statement.**
To illustrate, once again let's take the parameter estimates from the fifth column of Table 12.1 and again consider the return to experience which is determined by the coefficients on experience and experience ${ }^{2}$ / 100. Neither coefficient is statisticially significant at the 5\% level and it is unclear if the overall effect is statistically significant. We can assess this by testing the joint hypothesis that both coefficients are zero. The Wald statistic for this hypothesis is $W=244$ which is highly significant with an asymptotic p-value of 0.0000. Thus by examining the joint test in contrast to the individual tests is quite clear that experience has a non-zero effect.

**Note (addendum).** Mathematical completion: In `Table 12.1` Column 5, the individual $t$-ratios on `experience` (${0.047}/0.025 = 1.88$) and `experience^2/100` ($-0.032/0.127 = -0.25$) both fail 5% significance ($\vert t\vert \lt 1.96$), yet the 2-d.f. joint Wald statistic (`Theorem 12.6`) is $W = 244$ ($\chi _ {2}^{2}$ $p$-value $= e^{-244/2} \approx 10^{-53}$)! Geometrically, because the first-stage predictions of $\mathit{exp}$ and $\mathit{exp}^{2}/100$ from $(\mathit{age}, \mathit{age}^{2}/100)$ are strongly positively correlated over the young-men age range in NLSYM, the ${2 \times 2}$ submatrix $[\widehat{𝑽} _ {\beta}] _ {(\mathrm{exp}, \mathrm{exp}^{2})}$ has strong *negative* off-diagonal correlation: its confidence ellipse is a narrow diagonal sliver that crosses both coordinate axes (explaining the wide marginal standard errors) while lying far from the origin $(0, 0)$ (consistent with `Example (12.20 Card return to experience delta method estimates)`, where $\widehat{\beta} _ {\mathrm{exp}} + 0.2\widehat{\beta} _ {\mathrm{exp}^{2}} = 0.041$ has $t = 0.041/0.003 \approx 13.7$, so $W \ge 13.7^{2} \approx 187$ by Cauchy–Schwarz!).

**Note.** Section 12.21 Hypothesis Tests. Source passage: Ch_12/Ch_12.md, lines 1331-1331; manuscript p. 359.

---

### Example (12.24 Card Black men subsample bootstrap standard error instability)

**Depends on:** Example (Section 12.6 College Proximity), Result (12.24 failure of bootstrap 2SLS standard errors under fewer than two overidentifying restrictions)

**Statement.**
To illustrate let us return to the basic Card IV wage regression from column 2 of Table 12.1 which uses college as an instrument for education. We estimate this equation for the subsample of Black men which has $n=703$ observations, and focus on the coefficient for the return to education. The coefficient estimate is reported in Table 12.3, along with asymptotic, jackknife, and two bootstrap standard errors each calculated with 10,000 bootstrap replications.

Table 12.3: Instrumental Variable Return to Education for Black Men
| Estimate | 0.11 |
| :--- | :--- |
| Asymptotic s.e. | (0.11) |
| Jackknife s.e. | (0.11) |
| Bootstrap s.e. (standard) | (1.42) |
| Bootstrap s.e. (repeat) | (4.79) |


The bootstrap standard errors are an order of magnitude larger than the asymptotic standard errors, and vary substantially across the bootstrap runs despite using 10,000 bootstrap replications. This indicates moment failure and unreliability of the bootstrap standard errors.

**Note (addendum).** Mathematical completion: On the $n = 703$ Black men subsample, the model is just-identified ($\ell _ {2} = k _ {2} = 1$, so $\ell _ {2} - k _ {2} = 0 \lt 2$), where `Theorem 12.7` (Kinal (1980, Theorem 1)) shows that under Gaussianity $\widehat{\beta} _ {\mathrm{iv}}$ has *neither* a finite variance *nor* even a finite mean! Moreover, because the subsample first stage is substantially weaker than in the full sample, a non-trivial fraction of the $B = 10{,}000$ bootstrap draws produce near-zero partialled-out sample covariances $\widetilde{𝒛} _ {2}^{\ast\prime}𝒙 _ {2}^{\ast} \approx 0$ and gigantic outlier draws $\widehat{\beta} _ {\mathrm{iv}}^{\ast(b)}$ (`Result (12.24 failure of bootstrap 2SLS standard errors under fewer than two overidentifying restrictions)`). Because the squared Cauchy-like bootstrap draws follow an infinite-mean Pareto(${1}/2$)-type tail, Khinchin's WLLN (`Theorem 6.1`) fails for $B^{-1}\sum _ {b=1}^{B}(\widehat{\beta} _ {\mathrm{iv}}^{\ast(b)} - \bar{\beta} _ {\mathrm{iv}}^{\ast})^{2}$ as $B \to \infty$, explaining why two independent $10{,}000$-draw runs yield wildly discrepant bootstrap standard errors (${1.42}$ versus ${4.79}$) compared to the analytical (${0.11}$) and delete-1 jackknife (${0.11}$) standard errors.

**Note.** Reports Table 12.3 showing severe instability of 10,000-replication bootstrap standard errors (1.42 and 4.79 versus 0.11 asymptotic s.e.) for just-identified IV on the $n = 703$ Black men subsample. Section 12.24 The Peril of Bootstrap 2SLS Standard Errors. Source passage: Ch_12/Ch_12.md, lines 1513-1524; manuscript p. 363.

**Note (references).** (1) Kinal, Terrence W. (1980): “The existence of moments of k-class estimators,” *Econometrica*, 48, 241-249. · [DOI 10.2307/1912027](https://doi.org/10.2307/1912027)

---

### Example (12.26 Barro inflation expectations and expectation errors)

**Depends on:** Definition (12.26 generated regressors model and two-step OLS estimator)

**Statement.**
The examples which motivated Pagan (1984) and Murphy and Topel (1985) emerged from the macroeconomics literature, in particular the work of Barro (1977) which examined the impact of inflation expectations and expectation errors on economic output. Let $\pi$ denote realized inflation and $Z$ be variables available to economic agents. A model of inflation expectations sets $W=𝔼[\pi \mid Z]=\gamma^{\prime} Z$ and a model of expectation error sets $W=\pi-𝔼[\pi \mid Z]=\pi-\gamma^{\prime} Z$. Since expectations and errors are not observed they are replaced in applications with the fitted values $\widehat{W} _ {i}=\widehat{\gamma}^{\prime} Z _ {i}$ and residuals $\widehat{W} _ {i}=\pi _ {i}-\widehat{\gamma}^{\prime} Z _ {i}$ where $\widehat{\gamma}$ is the coefficient from a regression of $\pi$ on $Z$.

**Note (addendum).** Mathematical completion: Mapping Barro's (1977) two specifications onto Sections 12.26–12.27 highlights a sharp contrast first proved by Pagan (1984, Theorems 3 and 7): (1) In the *anticipated-inflation* specification $Y _ {i} = (\gamma^{\prime}Z _ {i})\beta + v _ {i}$ estimated by regressing $Y _ {i}$ on $\widehat{W} _ {i} = \widehat{\gamma}^{\prime}Z _ {i}$ (`Theorem 12.11`), whenever ${\beta \neq 0}$ first-stage estimation error $(\gamma - \widehat{\gamma})^{\prime}Z _ {i}\beta$ inflates the asymptotic variance so naive second-step OLS standard errors are inconsistent and must be replaced by the 2SLS formula using $\widehat{e} _ {i} = Y _ {i} - \pi _ {i}\widehat{\beta}$. (2) In the pure *unanticipated-inflation* (expectation-error) specification $Y _ {i} = (\pi _ {i} - \gamma^{\prime}Z _ {i})\alpha + \nu _ {i}$ with $𝔼[Z _ {i}\nu _ {i}] = 0$ and $𝔼[Z _ {i}u _ {i}] = 0$ (`Theorem 12.12` with $\beta = 0$), regressing $Y _ {i}$ on $\widehat{u} _ {i} = \pi _ {i} - \widehat{\gamma}^{\prime}Z _ {i}$ satisfies $\sqrt{n}(\widehat{\alpha} - \alpha) = (n^{-1}\widehat{𝒖}^{\prime}\widehat{𝒖})^{-1}(n^{-1/2}𝒖^{\prime}\boldsymbol{\nu}) + o _ {p}(1)$ because $n^{-1/2}(\widehat{𝒖} - 𝒖)^{\prime}\boldsymbol{\nu} = -(n^{-1}𝒖^{\prime}𝒁)(n^{-1}𝒁^{\prime}𝒁)^{-1}(n^{-1/2}𝒁^{\prime}\boldsymbol{\nu}) = o _ {p}(1)\cdot O _ {p}(1) = o _ {p}(1)$—so unadjusted second-step OLS standard errors on $\widehat{u} _ {i}$ *are* asymptotically valid without generated-regressor correction! (When *both* $\widehat{W} _ {i}$ and $\widehat{u} _ {i}$ enter jointly as in `Definition (12.27 expectation-error generated regressor model and joint OLS estimator)`, $\widehat{\alpha}$ retains its unadjusted variance $𝑽 _ {\alpha\alpha}$ while $\widehat{\beta}$ requires the composite residual $e _ {i} = Y _ {i} - \pi _ {i}\beta$ whenever $\alpha \neq \beta$.)

**Note.** Section 12.26 Generated Regressors. Source passage: Ch_12/Ch_12.md, lines 1581-1581; manuscript p. 364.

**Note (references).** (1) Barro, Robert J. (1977): “Unanticipated money growth and unemployment in the United States,” *American Economic Review*, 67, 101-115. · [JSTOR: 1807224](https://www.jstor.org/stable/1807224) (2) Murphy, Kevin M. and Robert H. Topel (1985): “Estimation and inference in two-step econometric models,” *Journal of Business and Economic Statistics*, 3, 370-379. · [DOI 10.1080/07350015.1985.10509471](https://doi.org/10.1080/07350015.1985.10509471) (3) Pagan, Adrian (1984): “Econometric issues in the analysis of regressions with generated regressors,” *International Economic Review*, 25, 221-247. · [DOI 10.2307/2648877](https://doi.org/10.2307/2648877)

---

### Example (12.29 Card control function endogeneity test)

**Depends on:** Example (Section 12.6 College Proximity), Definition (12.29 control function Wald and F endogeneity tests), Theorem 12.14

**Statement.**
We illustrate using the Card proximity example using the two instruments public and private. We first estimate the reduced form for education, obtain the residual, and then estimate the control function regression. The residual has a coefficient -0.088 with a standard error of 0.037 and a t-statistic of 2.4. Since the latter exceeds the 5\% critical value (its p-value is 0.017) we reject exogeneity. This means that the 2SLS estimates are statistically different from the least squares estimates of the structural equation and supports our decision to treat education as an endogenous variable. (Alternatively, the $F$ statistic is $2.4^{2}=5.7$ with the same p-value).

**Note (addendum).** Mathematical completion: Checking the arithmetic from (12.63) (`Theorem 12.14`): $\widehat{\alpha} = -0.088$ with robust standard error ${0.037}$ gives $\vert t\vert = 0.088/0.037 \approx 2.378 \approx 2.4$, $W = t^{2} \approx 5.66 \approx 5.7$, and two-sided normal $p$-value $2(1 - \Phi(2.378)) \approx 0.0174 \approx 0.017$. Moreover, the *negative* sign of $\widehat{\alpha} = -0.088 \lt 0$ is algebraically tied to $\widehat{\beta} _ {\mathrm{ols},\mathit{edu}} = 0.074 \lt \widehat{\beta} _ {2\mathrm{sls},\mathit{edu}} = 0.161$ (`Table 12.1`): by the FWL identity in `Result (12.29 Durbin-Wu-Hausman endogeneity statistic and equivalence to control function Wald statistic)`, for $k _ {2} = 1$, $\widehat{\beta} _ {\mathrm{ols},\mathit{edu}} - \widehat{\beta} _ {2\mathrm{sls},\mathit{edu}} = \frac{\widehat{𝒖} _ {2}^{\prime}\widehat{𝒖} _ {2}}{𝒙 _ {2}^{\prime}𝑴 _ {1}𝒙 _ {2}}\widehat{\alpha}$! Indeed, since $𝒙 _ {2}^{\prime}𝑴 _ {1}𝒙 _ {2} = 𝒙 _ {2}^{\prime}𝑷 _ {2}𝒙 _ {2} + \widehat{𝒖} _ {2}^{\prime}\widehat{𝒖} _ {2}$ where the partial $R^{2}$ of `education` on `(public, private)` is tiny ($1 - \frac{\widehat{𝒖} _ {2}^{\prime}\widehat{𝒖} _ {2}}{𝒙 _ {2}^{\prime}𝑴 _ {1}𝒙 _ {2}} \approx \frac{2 \times 13.87}{3010} \approx 0.009$), we have $\widehat{\beta} _ {\mathrm{ols},\mathit{edu}} - \widehat{\beta} _ {2\mathrm{sls},\mathit{edu}} \approx 0.991 \times (-0.088) = -0.087 = 0.074 - 0.161$ to three decimal places! Note also that under heterogeneous returns to schooling (`Section 12.34`), rejecting $ℍ _ {0} : \alpha = 0$ can reflect $\mathrm{LATE} \neq \beta _ {\mathrm{ols}}^{\ast}$ rather than classical omitted-variable correlation in a constant-effect model.

**Note.** Section 12.29 Endogeneity Tests. Source passage: Ch_12/Ch_12.md, lines 2086-2086; manuscript p. 374.

---

### Example (12.30 Card subset endogeneity tests)

**Depends on:** Example (Section 12.6 College Proximity), Definition (12.30 subset endogeneity Durbin-Wu-Hausman test)

**Statement.**
In Stata, the command `estat endogenous` (adding the variable name to specify which variable to test for exogeneity) after `ivregress` without a robust covariance option reports the $F$ version of this statistic as "Wu-Hausman F". For example, in the Card proximity example using the four instruments *public*, *private*, *age*, and *age*${}^{2}$, if we estimate the equation by 2SLS with a non-robust covariance matrix and then compute the endogeneity test for *education* we find $F=272$ with a p-value of 0.0000, but if we compute the test for *experience* and its square we find $F=2.98$ with a p-value of 0.051. In this model, the assumption of exogeneity with homogenous coefficients is rejected for *education* but the result for *experience* is unclear.

**Note (addendum).** Mathematical completion: Notice why the subset Wu–Hausman $F$ statistic testing exogeneity of `education` alone ($F = 272$, $p = 0.0000$) is vastly larger than the endogeneity test in `Example (12.29 Card control function endogeneity test)` ($F = 5.7$) where `experience` was treated as exogenous: in the four-instrument specification $Z _ {2} = (\mathit{public}, \mathit{private}, \mathit{age}, \mathit{age}^{2})^{\prime}$, augmenting the instrument set with `education` under $ℍ _ {0}$ makes both $\mathit{age}$ and $\mathit{education}$ exogenous instruments simultaneously, which determines $\mathit{experience} = \mathit{age} - \mathit{education} - 6$ *without error* in the first stage (`Example (12.9 Card college proximity IV and reduced form estimates)`) and forces `education` to match the much lower OLS-like slope! Also note that Stata's non-robust `estat endogenous` uses the homoskedastic DWH variance difference (`Definition (12.30 subset endogeneity Durbin-Wu-Hausman test)`); with `, r` specified, Stata reports Wooldridge's (1995) heteroskedasticity-robust regression score/Wald test.

**Note.** Section 12.30 Subset Endogeneity Tests. Source passage: Ch_12/Ch_12.md, lines 2185-2185; manuscript p. 376.

**Note (references).** (1) Wooldridge, Jeffrey M. (1995): “Score diagnostics for linear models estimated by two stage least squares,” in *Advances in Econometrics and Quantitative Economics: Essays in Honor of Professor C. R. Rao*, G. S. Maddala, Peter C. B. Phillips, and T. N. Srinivasan (editors), 66-87. Blackwell. · [ISBN 1-55786-382-2](https://openlibrary.org/isbn/1557863822)

---

### Example (12.31 Card public versus private single-instrument IV comparison)

**Depends on:** Example (Section 12.6 College Proximity), Definition (12.31 overidentification restriction)

**Statement.**
For example, take the 2SLS estimates in the fourth column of Table 12.1 which use *public* and *private* as instruments for *education*. Suppose we instead estimate by IV using just *public* as an instrument and then repeat using *private*. The IV coefficient for *education* in the first case is 0.16 and in the second case 0.27. These appear to be quite different. However, the second estimate has a large standard error (0.16) so the difference may be sampling variation. An overidentification test addresses this question.

**Note (addendum).** Mathematical completion: When $\ell - k = 1$ with $k _ {2} = 1$ and $\ell _ {2} = 2$ (`public` and `private`), testing the single overidentifying restriction $𝔼[Z e] = 0$ (`Theorem 12.16`) is algebraically and asymptotically equivalent (under conditional homoskedasticity and full-rank relevance of each instrument) to a Hausman-type Wald test of equality between the two single-instrument IV limits $\mathop{\mathrm{plim}}\nolimits\widehat{\beta} _ {\mathrm{iv},\mathit{public}} = \mathop{\mathrm{plim}}\nolimits\widehat{\beta} _ {\mathrm{iv},\mathit{private}}$ (${0.16}$ versus ${0.27}$, Newey (1985, Section 3))! Because `private` is a very weak single instrument ($\widehat{\gamma} _ {\mathit{private}} = 0.123$, s.e. ${0.101}$, individual $t = 1.22$ in `Table 12.2` Column 6, explaining the wide IV standard error ${0.16}$), the difference ${0.27} - 0.16 = 0.11$ is well within sampling noise ($S = 0.82$, $p = 0.37$ in `Table 12.1`). Caveat under heterogeneous treatment effects (`Section 12.34`): even if both `public` and `private` are completely valid instruments, they shift distinct complier subpopulations (students induced to attend by a nearby public college versus a nearby private college), so $\mathop{\mathrm{plim}}\nolimits\widehat{\beta} _ {\mathrm{iv},\mathit{public}} \neq \mathop{\mathrm{plim}}\nolimits\widehat{\beta} _ {\mathrm{iv},\mathit{private}}$ can arise purely from LATE heterogeneity across complier groups (Angrist and Imbens (1995, Section 3)).

**Note.** Section 12.31 OverIdentification Tests. Source passage: Ch_12/Ch_12.md, lines 2217-2217; manuscript p. 376.

**Note (references).** (1) Angrist, Joshua D. and Guido W. Imbens (1995): “Two-stage least squares estimation of average causal effects in models with variable treatment intensity,” *Journal of the American Statistical Association*, 90, 431-442. · [DOI 10.1080/01621459.1995.10476535](https://doi.org/10.1080/01621459.1995.10476535) (2) Newey, Whitney K. (1985): “Generalized method of moments specification testing,” *Journal of Econometrics*, 29, 229-256. · [DOI 10.1016/0304-4076(85)90154-x](https://doi.org/10.1016/0304-4076%2885%2990154-x)

---

### Example (12.31 Card Sargan overidentification tests)

**Depends on:** Example (Section 12.6 College Proximity), Theorem 12.16

**Statement.**
We illustrate the methods with the Card college proximity example. We have estimated two overidentified models by 2SLS in columns 4 \& 5 of Table 12.1. In each case the number of overidentifying restrictions is 1. We report the Sargan statistic and its asymptotic p-value (calculated using the $\chi _ {1}^{2}$ distribution) in the table. Both p-values (0.37 and 0.47) are far from significant indicating that there is no evidence that the models are misspecified.

**Note (addendum).** Mathematical completion: Two methodological observations apply to the Sargan entries in `Table 12.1`: (1) In `Section 12.42`, Columns 4–6 of `Table 12.1` are estimated with heteroskedasticity-robust standard errors (`, r`), whereas the classical Sargan statistic (12.67) requires conditional homoskedasticity $𝔼[e^{2} \mid Z] = \sigma^{2}$ (`Theorem 12.16`); under conditional heteroskedasticity, valid overidentification testing uses either Hansen's two-step GMM $J$ statistic (`Theorem 13.14`) or the recentered pairs-bootstrap Sargan $p$-value $p^{\ast}$ (`Procedure (12.33 recentered bootstrap Sargan overidentification test)`). (2) In Column 6 (LIML), the reported overidentification statistic ${0.82}$ ($p = 0.37$) is the Anderson and Rubin (1950, Theorem 4) likelihood-ratio statistic $n(\widehat{\kappa} - 1)$, which is first-order asymptotically equivalent to Sargan's $S = 0.82$ under homoskedasticity (`Result (12.19 asymptotic equivalence of LIML and 2SLS)`).

**Note.** Section 12.31 OverIdentification Tests. Source passage: Ch_12/Ch_12.md, lines 2254-2254; manuscript p. 378.

**Note (references).** (1) Anderson, Theodore W. and Herman Rubin (1950): “The asymptotic properties of estimates of the parameters of a single equation in a complete system of stochastic equations,” *The Annals of Mathematical Statistics*, 21, 570-582. · [DOI 10.1214/aoms/1177729752](https://doi.org/10.1214/aoms/1177729752)

---

### Example (12.32 Card parental education subset overidentification test)

**Depends on:** Example (Section 12.6 College Proximity), Theorem 12.17

**Statement.**
We illustrate using the Card college proximity example. Our reported 2SLS estimates have $\ell-k=1$ so there is no role for a subset overidentification test. (Recall, the number of overidentifying restrictions must exceed one.) To illustrate we add extra instruments to the estimates in column 5 of Table 12.1 (the 2SLS estimates using *public*, *private*, *age*, and $\mathit{age}^{2}$ as instruments for *education*, *experience*, and $\mathit{experience}^{2} / 100$). We add two instruments: the years of education of the *father* and the *mother* of the worker. These variables had been used in the earlier labor economics literature as instruments but Card did not. (He used them as regression controls in some specifications.) The motivation for using parent's education as instruments is the hypothesis that parental education influences children's educational attainment but does not directly influence their ability. The more modern labor economics literature has disputed this idea, arguing that children are educated in part at home and thus parent's education has a direct impact on the skill attainment of children (and not just an indirect impact via educational attainment). The older view was that parent's education is a valid instrument, the modern view is that it is not valid. We can test this dispute using a overidentification subset test.

We do this by estimating the wage equation by 2SLS using *public*, *private*, *age*, $\mathit{age}^{2}$, *father*, and *mother*, as instruments for *education*, *experience*, and $\mathit{experience}^{2} / 100$). We do not report the parameter estimates here but observe that this model is overidentified with 3 overidentifying restrictions. We calculate the Sargan overidentification statistic. It is 7.9 with an asymptotic p-value (calculated using $\chi _ {3}^{2}$ ) of 0.048. This is a mild rejection of the null hypothesis of correct specification. As we argued in the previous section this by itself is not reason to reject the model. Now we consider a subset overidentification test. We are interested in testing the validity of the two instruments *father* and *mother*, not the instruments *public*, *private*, *age*, $\mathit{age}^{2}$. To test the hypothesis that these two instruments are uncorrelated with the structural error we compute the difference in Sargan statistic, $C=7.9-0.5=7.4$, which has a p-value (calculated using $\chi _ {2}^{2}$ ) of 0.025. This is marginally statistically significant, meaning that there is evidence that *father* and *mother* are not valid instruments for the wage equation. Since the p-value is not smaller than 1\% it is not overwhelming evidence but it still supports Card's decision to not use parental education as instruments for the wage equation.

**Note (addendum).** Mathematical completion: Verifying the degrees-of-freedom and asymptotic conditions (`Theorem 12.17`): the baseline 2SLS(b) instrument set $Z _ {a}$ has $\ell _ {2,a} = 4$ excluded instruments (`public`, `private`, `age`, `age^2`) for $k _ {2} = 3$ endogenous regressors ($\ell _ {a} - k = 1 \ge 1$, full subset rank verified in `Table 12.2` Columns 3–5, baseline Sargan $S _ {a} = 0.52$ in `Table 12.1` Column 5 rounded to ${0.5}$). Adding $Z _ {b} = (\mathit{father}, \mathit{mother})^{\prime}$ ($\ell _ {b} = 2$) gives $\ell - k = 3$ overidentifying restrictions with $S = 7.9$ ($ℙ(\chi _ {3}^{2} \gt 7.9) = 0.0481$) and difference-in-Sargan $C = 7.9 - 0.5 = 7.4$ ($ℙ(\chi _ {2}^{2} \gt 7.4) = 0.0247$). Note that dropping missing parental-education observations in `Card1995` must be held identical across $S$ and $S _ {a}$ (and using the common residual variance denominator $\widehat{\sigma}^{2}$, i.e., $C^{\ast} = N$ in `Theorem 12.17`, guarantees $C^{\ast} \ge 0$ in finite samples).

**Note.** Section 12.32 Subset OverIdentification Tests. Source passage: Ch_12/Ch_12.md, lines 2333-2335; manuscript p. 380.

---

### Example (12.34 pandemic face-mask mandate compliers and defiers)

**Depends on:** Definition (12.34 potential outcomes and complier types for binary IV)

**Statement.**
As another example, suppose we are interested in the effect of wearing a face mask $X$ on health $Y$ during a virus pandemic. Wearing a face mask is a choice made by the individual so should be viewed as endogenous. For an instrument $Z$ consider a government policy that requires face masks to be worn in public. The "Compliers" are those who wear a face mask if there is a policy but otherwise do not. The "Deniers" are those who do the converse. That is, these individuals would have worn a face mask based on the evidence of a pandemic but rebel against a government policy. Once again, identification requires that there are no Deniers.

**Note (addendum).** Mathematical completion: Note the terminology variant in this passage ('Deniers' twice for the `[X(1) = 0, X(0) = 1]` stratum called 'Defiers' in `Definition (12.34 potential outcomes and complier types for binary IV)`). Beyond monotonicity $ℙ(X(1) \lt X(0)) = 0$, infectious-disease policy applications face two additional `Causalean` requirements implicit in `Definition (12.34 potential outcomes and complier types for binary IV)` and `Assumption 12.3`: (1) *SUTVA / no-interference failure under contagion*—other individuals' mask wearing induced by the mandate $Z = 1$ directly reduces a Never-Taker's or Always-Taker's viral exposure, violating $Y _ {i}(x, 1) = Y _ {i}(x, 0)$ (exclusion fails via general-equilibrium/spillover transmission!); and (2) *Endogenous policy timing*—mandates $Z$ enacted in response to local infection surges violate $U \perp Z$ unless conditioned on baseline epidemic state (`Frölich (2007, Theorem 1)`).

**Note.** Section 12.34 Local Average Treatment Effects. Source passage: Ch_12/Ch_12.md, lines 2454-2454; manuscript p. 383.

**Note (references).** (1) Frölich, M. (2007), "Nonparametric IV estimation of local average treatment effects with covariates", Journal of Econometrics 139(1), 35-75. · [DOI 10.1016/j.jeconom.2006.06.004](https://doi.org/10.1016/j.jeconom.2006.06.004)

---

### Example (12.38 Card weak-instrument F tests and confidence intervals)

**Depends on:** Example (Section 12.6 College Proximity), Procedure (12.38 Stock-Yogo first-stage F test for weak instruments), Procedure (12.38 two-step confidence interval and p-value under a single weak instrument)

**Statement.**
To illustrate the Stock-Yogo and extended procedures let us return to the Card proximity example. Take the IV estimates reported in the second column of Table 12.1 which used *college* proximity as a single instrument. The reduced form estimates for the endogenous variable *education* are reported in the second column of Table 12.2. The excluded instrument *college* has a t-ratio of 4.2 which implies an $F$ statistic of 17.8. The $F$ statistic exceeds the rule-of thumb of 10 so the structural estimates pass the Stock-Yogo threshold. Based on their recommendation this means that we can interpret the estimates conventionally. However, the conventional confidence interval, e.g. for the returns to education $0.132 \pm 0.049 \times 1.96=[0.04,0.23]$, has an asymptotic coverage of 80\% rather than the nominal 95\% rate.

Now consider the extended procedure. Given $\mathrm{F}=17.8$ we calculate the lower bound $\mu _ {L}^{2}=6.6$. This implies a critical value of $C=2.7$. Hence an improved confidence interval for the returns to education in this equation is $0.132 \pm 0.049 \times 2.7=[0.01,0.26]$. This is a wider confidence interval but has improved asymptotic coverage of 90\%. The p-value for $\beta _ {2}=0$ is $p=0.012$.

Next, take the 2SLS estimates reported in the fourth column of Table 11.1 which use the two instruments *public* and *private*. The reduced form equation is reported in column six of Table 12.2. An $F$ statistic for exclusion of the two instruments is $\mathrm{F}=13.9$ which exceeds the 15\% size threshold for 2SLS and all thresholds for LIML, indicating that the structural estimates pass the Stock-Yogo threshold test and can be interpreted conventionally.

**Note (printed slip).** The third paragraph refers to 'the fourth column of Table 11.1'; read 'Table 12.1'.

**Note (addendum).** Mathematical completion: **Exact numerical verification and corrections for the extended two-step calculations**: Using `Procedure (12.38 two-step confidence interval and p-value under a single weak instrument)` at the reported inputs $\mathrm{F} = 17.8$, $\widehat{\beta} _ {2} = 0.132$, and $s(\widehat{\beta} _ {2}) = 0.049$ (`Table 12.1` Column 2): (1) Step 1 solving $G(17.8, \mu _ {L}^{2}) = 0.95$ yields $\mu _ {L}^{2} = 6.6261$ (matching $\mu _ {L}^{2} = 6.6$); (2) Step 2 solving $G(\mu _ {L}^{2}/4 + c\mu _ {L}, \mu _ {L}^{2}/4) = 0.95$ yields $c = \big(Q(0.95, 1.6565) - 1.6565\big)/\sqrt{6.6261} = (8.5966 - 1.6565)/2.5741 = 2.6961$ (matching $c = 2.7$, and since $\mu _ {L}^{2} = 6.63 \le 63.08$, the lower-tail term in (12.85) vanishes identically); (3) **Confidence-interval arithmetic slip**: $0.132 \pm 0.049 \times 2.7 = [-0.0003, 0.2643]$ (or $[-0.0001, 0.2641]$ at unrounded $c = 2.6961$, rounding to **$[0.00, 0.26]$** rather than the printed $[0.01, 0.26]$!); and (4) **$p$-value discrepancy**: For $ℍ _ {0} : \beta _ {2} = 0$, $\vert T\vert = 0.132/0.049 = 2.6939$ is virtually *equal* to the 5%-level adjusted critical value $c = 2.6961$, so Step 4 evaluates to $p = 1 - G\big(\frac{6.6261}{4} + 2.6939\sqrt{6.6261}, \frac{6.6261}{4}\big) + 0 = 1 - G(8.5909, 1.6565) = 𝟎.𝟎𝟓𝟎𝟐$ (right on the $5{\char"25}$ boundary, *not* the printed $p = 0.012$; note even the unadjusted normal two-sided $p$-value is $2(1 - \Phi(2.6939)) = 0.0071$). Note also that `Table 12.1` reports heteroskedasticity-robust $s(\widehat{\beta} _ {2}) = 0.049$ and `Table 12.2` reports robust $F = 17.51$ (`Montiel Olea and Pflueger (2013, Proposition 1)` effective $F$ for $\ell _ {2} = 1$), whereas $\mathrm{F} = 17.8$ and `Table 12.4` are homoskedastic.

**Note.** Section 12.38 Testing for Weak Instruments. Source passage: Ch_12/Ch_12.md, lines 3195-3199; manuscript p. 398-399.

**Note (references).** (1) Montiel Olea, José Luis and Carolin Pflueger (2013): “A robust test for weak instruments,” *Journal of Business and Economic Statistics*, 31, 358-369. · [DOI 10.1080/00401706.2013.806694](https://doi.org/10.1080/00401706.2013.806694)

---

### Example (Section 12.40 Acemoglu Johnson and Robinson 2001)

**Depends on:** Definition 12.1, Definition (12.9 instrumental variables and indirect least squares estimators), Definition (12.12 two-stage least squares estimator), Theorem 12.14, Procedure (12.38 Stock-Yogo first-stage F test for weak instruments)

**Statement.**
One particularly well-cited instrumental variable regression is in Acemoglu, Johnson, and Robinson (2001) with additional details published in (2012). They are interested in the effect of political institutions on economic performance. The theory is that good institutions (rule-of-law, property rights) should result in a country having higher long-term economic output than if the same country had poor institutions. To investigate this question they focus on a sample of 64 former European colonies. Their data is in the file `AJR2001` on the textbook website.

The authors' premise is that modern political institutions have been influenced by colonization. In particular they argue that colonizing countries tended to set up colonies as either an "extractive state" or as a "migrant colony". An extractive state was used by the colonizer to extract resources for the colonizing country but was not largely settled by the European colonists. In this case the colonists had no incentive to set up good political institutions. In contrast, if a colony was set up as a "migrant colony" then large numbers of European settlers migrated to the colony to live. These settlers desired institutions similar to those in their home country and hence had an incentive to set up good political institutions. The nature of institutions is quite persistent over time so these $19^{t h}$-century foundations affect the nature of modern institutions. The authors conclude that the $19^{t h}$-century nature of the colony is predictive of the nature of modern institutions and hence modern economic growth.

To start the investigation they report an OLS regression of log GDP per capita in 1995 on a measure of political institutions they call *risk* which is a measure of legal protection against expropriation. This variable ranges from 0 to 10, with 0 the lowest protection against appropriation and 10 the highest. For each country the authors take the average value of the index over 1985 to 1995 (the mean is 6.5 with a standard deviation of 1.5). Their reported OLS estimates (intercept omitted) are

$$
    \widehat{\log (\mathit{GDP\nobreakspace per\nobreakspace Capita})}=\underset{(0.06)}{0.52} \nobreakspace\mathit{risk} . \qquad (12.86)
$$

These estimates imply a 52\% difference in GDP between countries with a 1-unit difference in *risk*.

The authors argue that the *risk* is endogenous since economic output influences political institutions and because the variable *risk* is undoubtedly measured with error. These issues induce least-square bias in different directions and thus the overall bias effect is unclear.

To correct for endogeneity bias the authors argue the need for an instrumental variable which does not directly affect economic performance yet is associated with political institutions. Their innovative suggestion was to use the mortality rate which faced potential European settlers in the $19^{t h}$ century. Colonies with high expected mortality were less attractive to European settlers resulting in lower levels of European migrants. As a consequence the authors expect such colonies to be more likely structured as an extractive state rather than a migrant colony. To measure the expected mortality rate the authors use estimates provided by historical research of the annualized deaths per 1000 soldiers, labeled *mortality*. (They used military mortality rates as the military maintained high-quality records.) The first-stage regression is

$$
    \mathit{risk}=\underset{(0.13)}{-0.61} \nobreakspace\log (\mathit{mortality})+\widehat{u} . \qquad (12.87)
$$

These estimates confirm that $19^{t h}$-century high mortality rates are associated with lower quality modern institutions. Using log(*mortality*) as an instrument for *risk*, they estimate the structural equation using 2SLS and report

$$
    \widehat{\log (\mathit{GDP\nobreakspace per\nobreakspace Capita})}=\underset{(0.16)}{0.94} \nobreakspace\mathit{risk} . \qquad (12.88)
$$

This estimate is much higher than the OLS estimate from (12.86). The estimate is consistent with a near doubling of GDP due to a 1-unit difference in the risk index.

These are simple regressions involving just one right-hand-side variable. The authors considered a range of other models. Included in these results are a reversal of a traditional finding. In a conventional least squares regression two relevant variables for output are *latitude* (distance from the equator) and *africa* (a dummy variable for countries from Africa) both of which are difficult to interpret causally. But in the proposed instrumental variables regression the variables *latitude* and *africa* have much smaller - and statistically insignificant - coefficients.

To assess the specification we can use the Stock-Yogo and endogeneity tests. The Stock-Yogo test is from the reduced form (12.87). The instrument has a t-ratio of 4.8 (or $F=23$ ) which exceeds the Stock-Yogo critical value and hence can be treated as strong. For an endogeneity test we take the least squares residual $\widehat{u}$ from this equation and include it in the structural equation and estimate by least squares. We find a coefficient on $\widehat{u}$ of $-0.57$ with a t-ratio of 4.7 which is highly significant. We conclude that the least squares and 2SLS estimates are statistically different and reject the hypothesis that the variable *risk* is exogenous for the GDP structural equation.

In Exercise 12.22 you will replicate and extend these results using the authors' data.

This paper is a creative and careful use of instrumental variables. The creativity stems from the historical analysis which lead to the focus on mortality as a potential predictor of migration choices. The care comes in the implementation as the authors needed to gather country-level data on political institutions and mortality from distinct sources. Putting these pieces together is the art of the project.

**Note (addendum).** Mathematical completion: Cross-checking (12.86)–(12.88) on the $n = 64$ colony sample (`Section 12.42` includes intercepts in all regressions, omitted from the printed displays, and uses homoskedastic standard errors): (1) The reduced-form OLS slope of $\log(\mathit{GDP})$ on $\log(\mathit{mortality})$ is $\widehat{\lambda} _ {2} \approx -0.573$, so by `Definition (12.9 instrumental variables and indirect least squares estimators)` the ILS/IV ratio is $\widehat{\beta} _ {\mathrm{iv}} = \widehat{\lambda} _ {2}/\widehat{\Gamma} _ {22} \approx (-0.573)/(-0.607) \approx 0.944$ (matching ${0.94}$ in (12.88), and first-stage $F = (-0.607/0.127)^{2} \approx 22.9 \approx 23 \gt 16.4$ in `Table 12.4`). (2) In the control-function regression `reg loggdp risk u`, $\widehat{\alpha} = -0.57$ ($\vert t\vert = 4.7$, exact $F _ {1, 61} = 22.1$ under conditional normality in `Theorem 12.15`) is strongly negative, reflecting severe classical/institutional measurement-error attenuation in the 1985–1995 expropriation-risk index (`Example (12.3 measurement error in the regressor)`) outweighing upward reverse-causality bias in OLS ($\widehat{\beta} _ {\mathrm{ols}} = 0.52 \lt \widehat{\beta} _ {\mathrm{iv}} = 0.94$). Note that with $n = 64$ cross-country observations clustered by colonizer or historical mortality-estimate imputations (Albouy (2012, Section II)), homoskedastic first-stage $F$ and standard errors should be supplemented with cluster-robust $\text{effective-}F$ (`Montiel Olea and Pflueger (2013, Proposition 1)`) and Anderson–Rubin confidence sets (`Anderson and Rubin (1949, Section 3)`).

**Note.** Replicates Acemoglu, Johnson, and Robinson's (2001) settler-mortality IV regression of log GDP per capita on expropriation risk in (12.86)-(12.88) with Stock-Yogo and endogeneity diagnostics. Section 12.40 Example: Acemoglu, Johnson, and Robinson (2001). Source passage: Ch_12/Ch_12.md, lines 3316-3350; manuscript p. 401-403.

**Note (references).** (1) Acemoglu, Daron, Simon Johnson, James A. Robinson (2001): “The Colonial Origins of Comparative Development: An Empirical Investigation,” *American Economic Review*, 91, 1369-1401. · [DOI 10.1257/aer.91.5.1369](https://doi.org/10.1257/aer.91.5.1369) (2) Albouy, David Y. (2012): “The colonial origins of comparative development: An empirical investigation: Comment,” *American Economic Review*, 102, 3059-3076. · [DOI 10.1257/aer.102.6.3059](https://doi.org/10.1257/aer.102.6.3059) (3) Anderson, Theodore W. and H. Rubin (1949): “Estimation of the parameters of a single equation in a complete system of stochastic equations,” *The Annals of Mathematical Statistics*, 20, 46-63. · [DOI 10.1214/aoms/1177730090](https://doi.org/10.1214/aoms/1177730090) (4) Montiel Olea, José Luis and Carolin Pflueger (2013): “A robust test for weak instruments,” *Journal of Business and Economic Statistics*, 31, 358-369. · [DOI 10.1080/00401706.2013.806694](https://doi.org/10.1080/00401706.2013.806694)

---

### Example (Section 12.41 Angrist and Krueger 1991)

**Depends on:** Definition 12.1, Definition (12.12 two-stage least squares estimator), Definition (12.13 limited information maximum likelihood estimator), Theorem 12.19, Procedure (12.38 Stock-Yogo first-stage F test for weak instruments)

**Statement.**
Another influential instrument variable regression is Angrist and Krueger (1991). Their concern, similar to Card (1995), is estimation of the structural returns to education while treating educational attainment as endogenous. Like Card, their goal is to find an instrument which is exogenous for wages yet has an impact on education. A subset of their data in the file `AK1991` on the textbook website.

Their creative suggestion was to focus on compulsory school attendance policies and their interaction with birthdates. Compulsory schooling laws vary across states in the United States, but typically require that youth remain in school until their sixteenth or seventeenth birthday. Angrist and Krueger argue that compulsory schooling has a causal effect on wages - youth who would have chosen to drop out of school stay in school for more years - and thus have more education which causally impacts their earnings as adults.

Angrist and Krueger observe that these policies have differential impact on youth who are born early or late in the school year. Students who are born early in the calendar year are typically older when they enter school. Consequently when they attain the legal dropout age they have attended less school than those born near the end of the year. This means that birthdate (early in the calendar year versus late) exogenously impacts educational attainment and thus wages through education. Yet birthdate must be exogenous for the structural wage equation as there is no reason to believe that birthdate itself has a causal impact on a person's ability or wages. These considerations together suggest that birthdate is a valid instrumental variable for education in a causal wage equation.

Typical wage datasets include age but not birthdates. To obtain information on birthdate, Angrist and Krueger used U.S. Census data which includes an individual's quarter of birth (January-March, April-June, etc.). They use this variable to construct 2SLS estimates of the return to education.

Their paper carefully documents that educational attainment varies by quarter of birth (as predicted by the above discussion), and reports a large set of least squares and 2SLS estimates. We focus on two estimates at the core of their analysis, reported in column (6) of their Tables V and VII. This involves data from the 1980 census with men born in 1930-1939, with 329,509 observations. The first equation is

$$
    \widehat{\log (\mathit{wage})}=\underset{(0.016)}{0.081} \nobreakspace\mathit{edu}-\underset{(0.026)}{0.230} \nobreakspace\mathit{Black}+\underset{(0.017)}{0.158} \nobreakspace\mathit{urban}+\underset{(0.005)}{0.244} \nobreakspace\mathit{married} \qquad (12.89)
$$

where *edu* is years of education and *Black*, *urban*, and *married* are dummy variables indicating race (1 if Black, 0 otherwise), lives in a metropolitan area, and if married. In addition to the reported coefficients the equation also includes as regressors nine year-of-birth dummies and eight region-of-residence dummies. The equation is estimated by 2SLS. The instrumental variables are the 30 interactions of three quarter-of-birth times ten year-of-birth dummy variables.

This equation indicates an 8\% increase in wages due to each year of education.

Angrist and Krueger observe that the effect of compulsory education laws are likely to vary across states, so expand the instrument set to include interactions with state-of-birth. They estimate the following equation by 2SLS

$$
    \widehat{\log (\mathit{wage})}=\underset{(0.009)}{0.083} \nobreakspace\mathit{edu}-\underset{(0.011)}{0.233} \nobreakspace\mathit{Black}+\underset{(0.009)}{0.151} \nobreakspace\mathit{urban}+\underset{(0.004)}{0.244} \nobreakspace\mathit{married} . \qquad (12.90)
$$

This equation also adds fifty state-of-birth dummy variables as regressors. The instrumental variables are the 180 interactions of quarter-of-birth times year-of-birth dummy variables, plus quarter-of-birth times state-of-birth interactions.

This equation shows a similar estimated causal effect of education on wages as in (12.89). More notably, the standard error is smaller in (12.90) suggesting improved precision by the expanded instrumental variable set.

However, these estimates seem excellent candidates for weak instruments and many instruments. Indeed, this paper (published in 1991) helped spark these two literatures. We can use the Stock-Yogo tools to explore the instrument strength and the implications for the Angrist-Krueger estimates.

We first take equation (12.89). Using the original Angrist-Krueger data we estimate the corresponding reduced form and calculate the $F$ statistic for the 30 excluded instruments. We find $\mathrm{F}=4.8$. It has an asymptotic p-value of 0.000 suggesting that we can reject (at any significance level) the hypothesis that the coefficients on the excluded instruments are zero. Thus Angrist and Krueger appear to be correct that quarter of birth helps to explain educational attainment and are thus a valid instrumental variable set. However, using the Stock-Yogo test, $\mathrm{F}=4.8$ is not high enough to reject the hypothesis that the instruments are weak. Specifically, for $\ell _ {2}=30$ and 15\% size the critical value for the $F$ statistic is 45. The actual value of 4.8 is far below 45. Since we cannot reject that the instruments are weak this indicates that we cannot interpret the 2SLS estimates and test statistics in (12.89) as reliable.

Second, take (12.90) with the expanded regressor and instrument set. Estimating the corresponding reduced form we find the $F$ statistic for the 180 excluded instruments is $\mathrm{F}=2.43$ which also has an asymptotic p-value of 0.000 indicating that we can reject at any significance level the hypothesis that the excluded instruments have no effect on educational attainment. However, using the Stock-Yogo test we also cannot reject the hypothesis that the instruments are weak. While Stock and Yogo did not calculate the critical values for $\ell _ {2}=180$, the 2SLS critical values are increasing in $\ell _ {2}$ so we can use those for $\ell _ {2}=30$ as a lower bound. The observed value of $\mathrm{F}=2.43$ is far below the level needed for significance. Consequently the results in (12.90) cannot be viewed as reliable. In particular, the observation that the standard errors in (12.90) are smaller than those in (12.89) should not be interpreted as evidence of greater precision. Rather, they should be viewed as evidence of unreliability due to weak instruments.

When instruments are weak one constructive suggestion is to use LIML estimation rather than 2SLS. Another constructive suggestion is to alter the instrument set. While Angrist and Krueger used a large number of instrumental variables we can consider a smaller set. Take equation (12.89). Rather than estimating it using the 30 interaction instruments consider using only the three quarter-of-birth dummy variables. We report the reduced form estimates here:

$$
    \widehat{\mathit{edu}}=-\underset{(0.02)}{1.57} \nobreakspace\mathit{Black}+\underset{(0.01)}{1.05} \nobreakspace\mathit{urban}+\underset{(0.016)}{0.225} \nobreakspace\mathit{married}+\underset{(0.016)}{0.050} \nobreakspace Q _ {2}+\underset{(0.016)}{0.101} \nobreakspace Q _ {3}+\underset{(0.016)}{0.142} \nobreakspace Q _ {4} \qquad (12.91)
$$

where $Q _ {2}, Q _ {3}$, and $Q _ {4}$ are dummy variables for birth in the $2^{n d}, 3^{r d}$, and $4^{t h}$ quarter. The regression also includes nine year-of-birth and eight region-of-residence dummy variables.

The reduced form coefficients in (12.91) on the quarter-of-birth dummies are instructive. The coefficients are positive and increasing, consistent with the Angrist-Krueger hypothesis that individuals born later in the year achieve higher average education. Focusing on the weak instrument problem the $F$ test for exclusion of these three variables is $\mathrm{F}=31$. The Stock-Yogo critical value is 12.8 for $\ell _ {2}=3$ and a size of $15 {\char"25}$, and is 22.3 for a size of $10 {\char"25}$. Since $\mathrm{F}=31$ exceeds both these thresholds we can reject the hypothesis that this reduced form is weak. Estimating the model by 2SLS with these three instruments we find

$$
    \widehat{\log (\mathit{wage})}=\underset{(0.021)}{0.099} \nobreakspace\mathit{edu}-\underset{(0.033)}{0.201} \nobreakspace\mathit{Black}+\underset{(0.022)}{0.139} \nobreakspace\mathit{urban}+\underset{(0.006)}{0.240} \nobreakspace\mathit{married} . \qquad (12.92)
$$

These estimates indicate a slightly larger (10\%) causal impact of education on wages but with a larger standard error. The Stock-Yogo analysis indicates that we can interpret the confidence intervals from these estimates as having asymptotic coverage 85\%.

While the original Angrist-Krueger estimates suffer due to weak instruments their paper is a very creative and thoughtful application of the **natural experiment** methodology. They discovered a completely exogenous variation present in the world - birthdate - and showed how this has a small but measurable effect on educational attainment and thereby on earnings. Their crafting of this natural experiment regression is clever and demonstrates a style of analysis which can successfully underlie an effective instrumental variables empirical analysis.

**Note (addendum).** Mathematical completion: `Theorem 12.18` (weak IV) and `Theorem 12.19` (Bekker many-instrument asymptotics; Bound, Jaeger, and Baker (1995, Table 1)) quantitatively explain every pattern across (12.89), (12.90), and (12.92) on the $n = 329{,}509$ Census sample: (1) Under conditional homoskedasticity with $k _ {2} = 1$, the first-stage concentration parameter satisfies $𝔼[\mathrm{F}] \approx 1 + \mu^{2}/\ell _ {2}$, so the Staiger–Stock / Bekker relative bias of 2SLS toward OLS ($\widehat{\beta} _ {\mathrm{ols}} \approx 0.071$ in Angrist and Krueger (1991, Table V)) is approximately $\frac{1}{\mathrm{F}}$! Moving from $\ell _ {2} = 3$ ($\mathrm{F} = 31$, relative bias $\approx 1/31 \approx 3{\char"25}$, $\widehat{\beta} _ {2\mathrm{sls}} = 0.099$ in (12.92)) to $\ell _ {2} = 30$ ($\mathrm{F} = 4.8$, relative bias $\approx 1/4.8 \approx 21{\char"25}$, $\widehat{\beta} _ {2\mathrm{sls}} = 0.081$ in (12.89)) and $\ell _ {2} = 180$ ($\mathrm{F} = 2.43$, relative bias $\approx 1/2.43 \approx 41{\char"25}$, $\widehat{\beta} _ {2\mathrm{sls}} = 0.083$ in (12.90)) pulls 2SLS steadily toward OLS while *spuriously shrinking* conventional 2SLS standard errors from ${0.021}$ to ${0.016}$ to ${0.009}$ because overfitting noise in $𝑷 _ {𝒁}𝑿$ inflates $n^{-1}𝑿^{\prime}𝑷 _ {𝒁}𝑿 \xrightarrow{p} H + \alpha\Sigma _ {22} \gt H$ (`Definition (12.19 IV-representation covariance matrix estimator for LIML)`)! (2) Verify the $85{\char"25}$ asymptotic coverage figure stated after (12.92): for $\ell _ {2} = 3$, $\mathrm{F} = 31$ exceeds the `Table 12.4` 2SLS threshold ${22.3}$ for maximal size $r = 0.10$ (not merely ${12.8}$ for $r = 0.15$); subtracting the ${0.05}$ first-stage Stock–Yogo pretest level via the Bonferroni bound $r + 0.05 = 0.10 + 0.05 = 0.15$ (`Procedure (12.38 Stock-Yogo first-stage F test for weak instruments)`) yields guaranteed unconditional asymptotic coverage $1 - 0.15 = 85{\char"25}$!

**Note.** Examines Angrist and Krueger's (1991) quarter-of-birth natural experiment for the return to schooling in (12.89)-(12.92), illustrating weak-instrument and many-instrument diagnostics. Section 12.41 Example: Angrist and Krueger (1991). Source passage: Ch_12/Ch_12.md, lines 3354-3404; manuscript p. 403-405.

**Note (references).** (1) Angrist, Joshua D. and Alan B. Krueger (1991): “Does compulsory school attendance affect schooling and earnings?” *Quarterly Journal of Economics*, 106, 979-1014. · [DOI 10.2307/2937954](https://doi.org/10.2307/2937954) (2) Bound, John, David A. Jaeger, and Regina M. Baker (1995): “Problems with instrumental variables estimation when the correlation between the instruments and the endogenous explanatory variable is weak,” *Journal of the American Statistical Association*, 90, 443-450. · [DOI 10.1080/01621459.1995.10476536](https://doi.org/10.1080/01621459.1995.10476536) (3) Card, David (1995): “Using geographic variation in college proximity to estimate the return to schooling,” in L. N. Christofides, E. K. Grant, and R. Swidinsky (editors) *Aspects of Labor Market Behavior: Essays in Honour of John Vanderkamp*, University of Toronto Press. · [Working-paper DOI 10.3386/w4483](https://doi.org/10.3386/w4483)

---

### Example (Section 12.42 Programming)

**Depends on:** Example (Section 12.6 College Proximity), Example (Section 12.40 Acemoglu Johnson and Robinson 2001), Example (Section 12.41 Angrist and Krueger 1991)

**Statement.**
We now present Stata code for some of the empirical work reported in this chapter.

**Stata do File for Card Example**

```stata
use Card1995.dta, clear
set more off
gen exp = age76 - ed76 - 6
gen exp2 = (exp^2)/100
* Drop observations with missing wage
drop if lwage76==.
* Table 12.1 regressions
reg lwage76 ed76 exp exp2 black reg76r smsa76r, r
ivregress 2sls lwage76 exp exp2 black reg76r smsa76r (ed76=nearc4), r
ivregress 2sls lwage76 black reg76r smsa76r (ed76 exp exp2 = nearc4 age76 age2), r perfect
ivregress 2sls lwage76 exp exp2 black reg76r smsa76r (ed76=nearc4a nearc4b), r
ivregress 2sls lwage76 black reg76r smsa76r (ed76 exp exp2 = nearc4a nearc4b age76 age2), r perfect
ivregress liml lwage76 exp exp2 black reg76r smsa76r (ed76=nearc4a nearc4b), r
* Table 12.2 regressions
reg lwage76 exp exp2 black reg76r smsa76r nearc4, r
reg ed76 exp exp2 black reg76r smsa76r nearc4, r
reg ed76 black reg76r smsa76r nearc4 age76 age2, r
reg exp black reg76r smsa76r nearc4 age76 age2, r
reg exp2 black reg76r smsa76r nearc4 age76 age2, r
reg ed76 exp exp2 black reg76r smsa76r nearc4a nearc4b, r
reg lwage76 ed76 exp exp2 smsa76r reg76r, r
reg lwage76 nearc4 exp exp2 smsa76r reg76r, r
reg ed76 nearc4 exp exp2 smsa76r reg76r, r
```

**Stata do File for Acemoglu-Johnson-Robinson Example**

```stata
use AJR2001.dta, clear
reg loggdp risk
reg risk logmort0
predict u, residual
ivregress 2sls loggdp (risk=logmort0)
reg loggdp risk u
```

**Stata do File for Angrist-Krueger Example**

```stata
use AK1991.dta, clear
ivregress 2sls logwage black smsa married i.yob i.region (edu = i.qob#i.yob)
ivregress 2sls logwage black smsa married i.yob i.region i.state (edu = i.qob#i.yob i.qob#i.state)
reg edu black smsa married i.yob i.region i.qob#i.yob
testparm i.qob#i.yob
reg edu black smsa married i.yob i.region i.state i.qob#i.yob i.qob#i.state
testparm i.qob#i.yob i.qob#i.state
reg edu black smsa married i.yob i.region i.qob
testparm i.qob
ivregress 2sls logwage black smsa married i.yob i.region (edu = i.qob)
```

**Note (addendum).** Mathematical completion: Two replication details in the Stata code blocks correspond directly to theoretical results in Chapter 12: (1) In the `Card1995` block, the option `perfect` on the two three-endogenous-variable commands `ivregress 2sls ... (ed76 exp exp2 = ...), r perfect` disables Stata's collinearity check between endogenous regressors and instruments, which would otherwise halt on the exact identity `exp = age76 - ed76 - 6` even though the reduced-form rank condition (12.22) holds (`Example (12.9 Card college proximity IV and reduced form estimates)`), while the final three `reg` lines drop `black` (replicating an auxiliary check without race). (2) In the `AJR2001` and `AK1991` blocks, `ivregress 2sls` and `reg` are invoked *without* `, r`, producing the homoskedastic standard errors and homoskedastic `testparm` first-stage $F$ statistics needed for direct comparison with Stock–Yogo `Table 12.4` (`Procedure (12.38 Stock-Yogo first-stage F test for weak instruments)`).

**Note.** Provides complete Stata do-files replicating the chapter's regressions for Card (1995), Acemoglu, Johnson, and Robinson (2001), and Angrist and Krueger (1991). Section 12.42 Programming. Source passage: Ch_12/Ch_12.md, lines 3408-3462; manuscript p. 405-407.

**Note (references).** (1) Acemoglu, Daron, Simon Johnson, James A. Robinson (2001): “The Colonial Origins of Comparative Development: An Empirical Investigation,” *American Economic Review*, 91, 1369-1401. · [DOI 10.1257/aer.91.5.1369](https://doi.org/10.1257/aer.91.5.1369) (2) Angrist, Joshua D. and Alan B. Krueger (1991): “Does compulsory school attendance affect schooling and earnings?” *Quarterly Journal of Economics*, 106, 979-1014. · [DOI 10.2307/2937954](https://doi.org/10.2307/2937954) (3) Card, David (1995): “Using geographic variation in college proximity to estimate the return to schooling,” in L. N. Christofides, E. K. Grant, and R. Swidinsky (editors) *Aspects of Labor Market Behavior: Essays in Honour of John Vanderkamp*, University of Toronto Press. · [Working-paper DOI 10.3386/w4483](https://doi.org/10.3386/w4483)

---

[Previous part](part_01.md) · End of [`examples_ch12`](../examples_ch12.md)
