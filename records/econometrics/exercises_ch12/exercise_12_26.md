[Econometrics: records](../README.md) / [`exercises_ch12`](README.md)

### Exercise 12.26

**Depends on:** Definition (12.12 two-stage least squares estimator), Definition (12.13 limited information maximum likelihood estimator), Procedure (12.38 Stock-Yogo first-stage F test for weak instruments), Example (Section 12.41 Angrist and Krueger 1991)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.26** You will extend Angrist and Krueger (1991) using the data file `AK1991` on the textbook website.. Their Table VIII reports estimates of an analog of (12.90) for the subsample of 26,913 Black men. Use this sub-sample for the following analysis.

(a) Estimate an equation which is identical in form to (12.90) with the same additional regressors (year-of-birth, region-of-residence, and state-of-birth dummy variables) and 180 excluded instrumental variables (the interactions of quarter-of-birth times year-of-birth dummy variables and quarter-of-birth times state-of-birth interactions) but use the subsample of Black men. One regressor must be omitted to achieve identification. Which variable is this?
(b) Estimate the reduced form for the above equation by least squares. Calculate the $F$ statistic for the excluded instruments. What do you conclude about the strength of the instruments?
(c) Repeat, estimating the reduced form for the analog of (12.89) which has 30 excluded instrumental variables and does not include the state-of-birth dummy variables in the regression. What do you conclude about the strength of the instruments?
(d) Repeat, estimating the reduced form for the analog of (12.92) which has only 3 excluded instrumental variables. Are the instruments sufficiently strong for 2SLS estimation? For LIML estimation?
(e) Estimate the structural wage equation using what you believe is the most appropriate set of regressors, instruments, and the most appropriate estimation method. What is the estimated return to education (for the subsample of Black men) and its standard error? Without doing a formal hypothesis test, do these results (or in which way?) appear meaningfully different from the results for the full sample?

**Referenced equations:**

$$
    \widehat{\log (\mathit{wage})}=\underset{(0.009)}{0.083} \nobreakspace\mathit{edu}-\underset{(0.011)}{0.233} \nobreakspace\mathit{Black}+\underset{(0.009)}{0.151} \nobreakspace\mathit{urban}+\underset{(0.004)}{0.244} \nobreakspace\mathit{married} . \qquad (12.90)
$$

$$
    \widehat{\log (\mathit{wage})}=\underset{(0.016)}{0.081} \nobreakspace\mathit{edu}-\underset{(0.026)}{0.230} \nobreakspace\mathit{Black}+\underset{(0.017)}{0.158} \nobreakspace\mathit{urban}+\underset{(0.005)}{0.244} \nobreakspace\mathit{married} \qquad (12.89)
$$

$$
    \widehat{\log (\mathit{wage})}=\underset{(0.021)}{0.099} \nobreakspace\mathit{edu}-\underset{(0.033)}{0.201} \nobreakspace\mathit{Black}+\underset{(0.022)}{0.139} \nobreakspace\mathit{urban}+\underset{(0.006)}{0.240} \nobreakspace\mathit{married} . \qquad (12.92)
$$

**Note.** Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3657-3663; manuscript p. 412-413.

**Note (references).** (1) Angrist, Joshua D. and Alan B. Krueger (1991): “Does compulsory school attendance affect schooling and earnings?” *Quarterly Journal of Economics*, 106, 979-1014. · [DOI 10.2307/2937954](https://doi.org/10.2307/2937954)
