<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — exercises_ch18.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 8 entries (8 Exercise); 8 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 18.1

**Depends on:** Definition (18.2 difference and difference-in-difference estimators), Definition (18.2 basic difference-in-difference model)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 18.1 In the text it was claimed that in a balanced sample individual-level fixed effects are orthogonal to any variable demeaned at the state level.

(a) Show this claim.
(b) Does this claim hold in unbalanced samples?
(c) Explain why this claim implies that the regressions

$$
    Y _ {i t}=\beta _ {0}+\beta _ {1} \mathit{State} _ {i}+\beta _ {2} \mathit{Time} _ {t}+\theta D _ {i t}+\varepsilon _ {i t}
$$

and

$$
    Y _ {i t}=\theta D _ {i t}+u _ {i}+\delta _ {t}+\varepsilon _ {i t}
$$

yield identical estimates of $\theta$.

**Note (addendum).** Mathematical completion (problem hypotheses): For parts (a)–(c) to hold as invoked in Section 18.2 (line 63), assume each individual $i \in \lbrace1, \dots, N\rbrace$ belongs to a *time-invariant* state $s(i) \in \lbrace1, \dots, S\rbrace$ across all periods $t$, and in parts (a)–(b) interpret "any variable demeaned at the state level" as a *state-period variable* $Z _ {i t} = Z _ {s(i),t}$ (constant across individuals within each state-period cell, such as $D _ {it} = \mathit{State} _ {i}\mathit{Time} _ {t}$) demeaned by subtracting its state sample mean $\bar{Z} _ {s(i)}$ (if $Z _ {i t}$ varied across individuals within a state with $\bar{Z} _ {i\cdot} \ne \bar{Z} _ {s(i)}$, an individual dummy would have nonzero inner product $T(\bar{Z} _ {i\cdot} - \bar{Z} _ {s(i)})$ with $Z _ {it} - \bar{Z} _ {s(i)}$ even in a balanced panel). In part (c), assume a balanced two-state, two-period panel ($\mathit{State} _ {i} \in \lbrace0, 1\rbrace$, $\mathit{Time} _ {t} \in \lbrace0, 1\rbrace$, $D _ {it} = \mathit{State} _ {i}\mathit{Time} _ {t}$) with at least one individual in each state ($N _ {0}, N _ {1} \ge 1$) so $\widehat{\theta}$ is uniquely defined in both regressions.

**Note.** Justifies the equivalence claimed in Example (Section 18.2 Minimum Wage in New Jersey) between the two-group two-period dummy regression (18.1) and the individual-level and time two-way fixed-effects regression (18.3) in a balanced panel. Section 18.10 Exercises. Source passage: Ch_18/Ch_18.md, lines 330-343; manuscript p. 666-667.

---

### Exercise 18.2

**Depends on:** Definition (18.2 difference and difference-in-difference estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 18.2 In regression (18.1) with $T=2$ and $N=2$ suppose the time variable is omitted. Thus the estimating equation is

$$
    Y _ {i t}=\beta _ {0}+\beta _ {1} \mathit{State} _ {i}+\theta D _ {i t}+\varepsilon _ {i t} .
$$

where $D _ {i t}=\mathit{State} _ {i} \mathit{Time} _ {t}$ is the treatment indicator.

(a) Find an algebraic expression for the least squares estimator $\widehat{\theta}$.
(b) Show that $\widehat{\theta}$ is a function only of the treated sub-sample and is not a function of the untreated sub-sample.
(c) Is $\widehat{\theta}$ a difference-in-difference estimator?
(d) Under which assumptions might $\widehat{\theta}$ be an appropriate estimator of the treatment effect?

**Referenced equations:**

$$
    Y _ {i t}=\beta _ {0}+\beta _ {1} \mathit{State} _ {i}+\beta _ {2} \mathit{Time} _ {t}+\theta D _ {i t}+\varepsilon _ {i t} . \qquad (18.1)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the $N = 2$ units comprise one untreated unit ($\mathit{State} _ {i} = 0$) and one treated unit ($\mathit{State} _ {i} = 1$) each observed at $\mathit{Time} _ {t} \in \lbrace0, 1\rbrace$ (or more generally cell counts satisfying $n _ {00} + n _ {01} \ge 1$, $n _ {10} \ge 1$, and $n _ {11} \ge 1$) so the ${3}$-column design matrix $(1, \mathit{State} _ {i}, D _ {it})$ has full column rank ${3}$ and $\widehat{\theta}$ is uniquely defined; in part (d), evaluate appropriateness with respect to causal identification / unbiasedness for the average treatment effect on the treated in a potential-outcomes model with finite first moments $𝔼\vert Y _ {it}(d)\vert \lt \infty$.

**Note.** Section 18.10 Exercises. Source passage: Ch_18/Ch_18.md, lines 345-356; manuscript p. 667.

---

### Exercise 18.3

**Depends on:** Definition (18.2 basic difference-in-difference model)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 18.3 Take the basic difference-in-difference model

$$
    Y _ {i t}=\theta D _ {i t}+u _ {i}+\delta _ {t}+\varepsilon _ {i t} .
$$

Instead of assuming that $D _ {i t}$ and $\varepsilon _ {i t}$ are independent, assume we have an instrumental variable $Z _ {i t}$ which is independent of $\varepsilon _ {i t}$ but is correlated with $D _ {i t}$. Describe how to estimate $\theta$.

**Hint (unverified, from source exercise, not a proof):**
Hint: Review Section 17.28.

**Note (addendum).** Mathematical completion (problem hypotheses): In a panel with $N \ge 2$ and $T \ge 2$ (and finite second moments of $Y _ {it}, D _ {it}, Z _ {it}, \varepsilon _ {it}$), contemporaneous independence $Z _ {it} {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} \varepsilon _ {it}$ and unconditional correlation $\mathop{\mathrm{cov}}\nolimits(Z _ {it}, D _ {it}) \ne 0$ are insufficient for two-way fixed effects IV consistency because two-way demeaning combines all periods $s \in \lbrace1, \dots, T\rbrace$ and units $j \in \lbrace1, \dots, N\rbrace$ and annihilates purely additive components $a _ {i} + b _ {t}$: assume cross-unit independence across $i$, *strict exogeneity across all periods* $𝔼[Z _ {is}\varepsilon _ {it}] = 0$ for all $s, t \in \lbrace1, \dots, T\rbrace$ (for example $(Z _ {i1}, \dots, Z _ {iT}) {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} (\varepsilon _ {i1}, \dots, \varepsilon _ {iT})$ with $𝔼[\varepsilon _ {it}] = 0$), and *two-way within instrument relevance* $𝔼[\ddot{Z} _ {it}\ddot{D} _ {it}] \ne 0$ (with $𝔼[\ddot{Z} _ {it}\ddot{Z} _ {it}^{\prime}] \gt 0$ when $Z _ {i t}$ is a vector; see `Definition (17.28 fixed effects 2SLS model and estimator)`).

**Note.** Section 18.10 Exercises. Source passage: Ch_18/Ch_18.md, lines 358-364; manuscript p. 667.

---

### Exercise 18.4

**Depends on:** Definition (18.4 heterogeneous treatment effect and homogeneous control restriction), Procedure (18.4 regression exclusion tests for homogeneous treatment and control effects)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 18.4 For the specification tests of Section 18.4 explain why the regression test for homogeneous treatment effects includes only $N _ {2}-1$ interaction dummy variables rather than all $N _ {2}$ interaction dummies. Also explain why the regression test for equal control effects includes only $N _ {1}-1$ interaction dummy variables rather than all $N _ {1}$ interaction dummies.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the $T = 2$ baseline regression retains unit (or sub-group) fixed effects together with both the post-period indicator $\mathit{Time} _ {t} = \mathbb{1}\lbrace t = 2\rbrace$ and the aggregate treatment indicator $D _ {it} = \mathit{State} _ {i}\mathit{Time} _ {t}$, and that the $N _ {2} \ge 2$ treated sub-groups and $N _ {1} \ge 2$ control sub-groups form mutually exclusive, exhaustive partitions of the treated ($\mathit{State} _ {i} = 1$) and control ($\mathit{State} _ {i} = 0$) subsamples, each containing at least one balanced-panel observation.

**Note.** Section 18.10 Exercises. Source passage: Ch_18/Ch_18.md, lines 368-368; manuscript p. 667.

---

### Exercise 18.5

**Depends on:** Definition (18.2 difference and difference-in-difference estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 18.5 An economist is interested in the impact of Wisconsin's 2011"Act 10" legislation on wages. (For background, Act 10 reduced the power of labor unions.) She computes the following statistics ${ }^{5}$ for average wage rates in Wisconsin and the neighboring state of Minnesota for the decades before and after Act 10 was enacted.

| &nbsp; | Years | Average Wage |
| :--- | :--- | :--- |
| Wisconsin | 2001-2010 | 15.23 |
| Wisconsin | 2010-2020 | 16.72 |
| Minnesota | 2001-2010 | 16.42 |
| Minnesota | 2010-2020 | 18.10 |

(a) Based on this information, what is her point estimate of the impact of Act 10 on average wages?
(b) The numbers in the above table were calculated as county-level averages. (The economist was given the average wage in each county. She calculated the average for the state by taking the average across the counties.) Now suppose that she estimates the following linear regression, treating individual counties as observations.

$$
    \text { wage }=\alpha+\beta \text { Act10 }+\gamma \text { Wisconsin }+\delta \text { Post2010 }+e
$$

The three regressors are dummy variables for "Act 10 in effect in the state", "county is in Wisconsin", and "time period is 2011-2020."
What value of $\widehat{\beta}$ does she find?
(c) What value of $\widehat{\gamma}$ does she find?

**Note (printed slip).** In the wage table, the post-enactment rows for Wisconsin and Minnesota print '2010-2020' in the Years column, overlapping '2001-2010'; read '2011-2020' as stated in part (b).

**Note (addendum).** Mathematical completion (problem hypotheses): In parts (b)–(c), assume the county-level regression sample is *balanced* across the two decades with $C _ {\mathrm{WI}} \ge 1$ Wisconsin counties and $C _ {\mathrm{MN}} \ge 1$ Minnesota counties—each county contributing one unweighted decadal-average observation (or an equal number of unweighted observations) in 2001–2010 ($\text{Post2010} = 0$) and in 2011–2020 ($\text{Post2010} = 1$), with $\text{Act10} = \text{Wisconsin} \cdot \text{Post2010}$ and unweighted OLS—so the regression's four state-by-period cell means coincide with the unweighted across-county averages reported in the table.

**Note.** Footnote 5 notes that the wage numbers in the table are fictitious. Section 18.10 Exercises. Source passage: Ch_18/Ch_18.md, lines 370-387; manuscript p. 667-668.

---

### Exercise 18.6

**Depends on:** Example (Section 18.2 Minimum Wage in New Jersey), Example (18.4 Card-Krueger regional employment breakdown), Procedure (18.4 regression exclusion tests for homogeneous treatment and control effects)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 18.6 Use the datafile CK1994 on the textbook webpage. Classical economics teaches that increasing the minimum wage will increase product prices. You can therefore use the Card-Krueger diff-in-diff methodology to estimate the effect of the 1992 New Jersey minimum wage increase on product prices. The data file contains the variables *priceentree*, *pricefry* and *pricesoda*. Create the variable *price* as the sum of these three, indicating the cost of a typical meal.

(a) Some values of *price* are missing. Delete these observations. This will produce an unbalanced panel as *price* may be missing for only one of the two surveys. Balance the panel by deleting the paired observation. This can be accomplished in Stata by the commands:
- `drop if price == .`
- `bys store: gen nperiods = [_N]`
- `keep if nperiods == 2`
(b) Create an analog of Table 18.1 but with the price of a meal rather than the number of employees. Interpret the results.
(c) Estimate an analog of regression (18.2) with price as the dependent variable.
(d) Estimate an analog of regression (18.4) with state fixed effects and price as the dependent variable.
(e) Estimate an analog of regression (18.4) with restaurant fixed effects and price as the dependent variable.
(f) Are the results of these regressions the same?
(g) Create an analog of Table 18.2 for the price of a meal. Interpret the results.
(h) Test for homogeneous treatment effects across regions.
(i) Test for equal control effects across regions.

**Referenced equations:**

$$
    Y _ {i t}=\underset{(1.4)}{23.4}-\underset{(1.5)}{2.9} \mathit{State} _ {i}-\underset{(1.2)}{2.3} \mathit{Time} _ {t}+\underset{(1.34)}{2.75} D _ {i t}+\varepsilon _ {i t} . \qquad (18.2)
$$

$$
    Y _ {i t}=\underset{(1.34)}{2.75} D _ {i t}-\underset{(1.2)}{2.3} \mathit{Time} _ {t}+u _ {i}+\varepsilon _ {i t} \qquad (18.4)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): For causal interpretation on the balanced subsample in part (a), assume missingness of *price* is conditionally exogenous with respect to idiosyncratic price shocks $\varepsilon _ {it}$ (Wooldridge (2025, Section 10.2)); in parts (c)–(f) and (h)–(i), compute standard errors clustered by restaurant (`store`) to match (18.2) and (18.4), noting in part (f) whether restaurant fixed effects in part (e) are treated as nested within `store` clusters in the finite-sample degrees-of-freedom adjustment (as in `xtreg, fe vce(cluster store)` versus explicit dummy-variable OLS; Cameron, Gelbach and Miller (2011)).

**Note.** Section 18.10 Exercises. Source passage: Ch_18/Ch_18.md, lines 389-402; manuscript p. 668.

**Note (references).** (1) Cameron, A. C., Gelbach, J. B., and Miller, D. L. (2011). "Robust Inference With Multiway Clustering." Journal of Business & Economic Statistics, 29(2), 238–249. · [DOI 10.1198/jbes.2010.07136](https://doi.org/10.1198/jbes.2010.07136) (2) Wooldridge, J. M. (2025). "Two-way fixed effects, the two-way Mundlak regression, and difference-in-differences estimators." Empirical Economics, 69, 2545–2587. · [DOI 10.1007/s00181-025-02807-z](https://doi.org/10.1007/s00181-025-02807-z)

---

### Exercise 18.7

**Depends on:** Example (Section 18.5 Do Police Reduce Crime)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 18.7 Use the datafile DS2004 on the textbook webpage. The authors argued that an exogenous police presence would deter automobile theft. The evidence presented in the chapter showed that car theft was reduced for city blocks which received police protection. Does this deterrence effect extend beyond the same block? The dataset has the dummy variable *oneblock* which indicates if the city block is one block away from a protected institution.

(a) Calculate an analog of Table 18.3 which shows the difference between city blocks which are one block away from a protected institution and those which are more than one block away from a protected institution.
(b) Estimate a regression with block and month fixed effects which includes two treatment variables: for city blocks which are on the same block as a protected institution, and for city blocks which are one block away, both interacted with a post-July dummy. Exclude observations for July.

(c) Comment on your findings. Does the deterrence effect extend beyond the same city block?

**Note (addendum).** Mathematical completion (problem hypotheses): To ensure part (a) matches Table 18.3 (footnote 4) and the two-treatment fixed-effects specification in part (b), exclude July observations in part (a) as well and define the "more than one block away" control sample as blocks strictly more than one block from a protected institution (excluding both `oneblock == 1` and the ${37}$ zero-distance same-block units so the three distance categories partition the ${876}$ blocks); for inference in parts (b)–(c), cluster standard errors at the city-block level (Hansen and Lee (2019, Theorem 9)).

**Note.** Section 18.10 Exercises. Source passage: Ch_18/Ch_18.md, lines 404-409; manuscript p. 668-669.

**Note (references).** (1) Hansen, Bruce E. and Seojeong Lee (2019): “Asymptotic Theory for Clustered Samples,” *Journal of Econometrics*, 210, 268-290. · [DOI 10.1016/j.jeconom.2019.02.001](https://doi.org/10.1016/j.jeconom.2019.02.001)

---

### Exercise 18.8

**Depends on:** Example (Section 18.7 Do Blue Laws Affect Liquor Sales)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 18.8 Use the datafile BMN2016 on the textbook webpage. The authors report results for liquor sales. The data file contains the same information for beer and wine sales. For either beer or wine sales, estimate diff-in-diff models similar to (18.7) and (18.8) and interpret your results. Some relevant variables are *id* (state identification), *year*, *unempw* (unemployment rate). For beer the relevant variables are *logbeer* (log of beer sales), *beeronsun* (number of hours of allowed on-premise sales), *beeroffsun* (number of hours of allowed off-premise sales), *beerOnOutflows*, *beerOffOutflows*. For wine the variables have similar names.

**Referenced equations:**

$$
    \begin{aligned}
    Y _ {i t}= & \underset{(0.003)}{0.011} \mathit{OnHours} _ {i t}+\underset{(0.003)}{0.003} \mathit{OffHours} _ {i t}-\underset{(0.004)}{0.013} UR _ {i t} \cr
    & +\underset{(0.008)}{0.029} \mathit{OnOutFlows} _ {i t}-\underset{(0.010)}{0.000} \mathit{OffOutFlows} _ {i t}+u _ {i}+v _ {t}+\varepsilon _ {i t} .
    \end{aligned}
    \qquad (18.7)
$$

$$
    \begin{aligned}
    Y _ {i t}= & \underset{(0.002)}{0.000} \mathit{OnHours} _ {i t}+\underset{(0.002)}{0.002} \mathit{OffHours} _ {i t}-\underset{(0.004)}{0.015} UR _ {i t} \cr
    & +\underset{(0.005)}{0.005} \mathit{OnOutFlows} _ {i t}-\underset{(0.005)}{0.005} \mathit{OffOutFlows} _ {i t}+t w _ {i}+u _ {i}+v _ {t}+\varepsilon _ {i t} .
    \end{aligned}
    \qquad (18.8)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Because `BMN2016` is an unbalanced state-year panel with logarithmic outcomes, estimating the analogues of (18.7) and (18.8) requires strictly positive per-capita beer/wine sales on the estimation sample, omitting one year dummy in the (18.7) specification and *two* year dummies in the state-trend specification (18.8) to prevent collinearity with $(u _ {i}, t w _ {i})$, retaining states with $T _ {i} \ge 3$ observed years for positive within-detrended variation in (18.8), and clustering standard errors by state (`id`).

**Note.** Section 18.10 Exercises. Source passage: Ch_18/Ch_18.md, lines 411-411; manuscript p. 669.
