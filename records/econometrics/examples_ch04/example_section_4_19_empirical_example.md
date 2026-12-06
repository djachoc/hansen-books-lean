[Econometrics: records](../README.md) / [`examples_ch04`](README.md)

### Example (Section 4.19 Empirical Example)

**Depends on:** Definition (4.14 heteroskedasticity-consistent covariance matrix estimators), Definition 4.2

**Statement.**
We again return to our wage equation but use a much larger sample of all individuals with at least 12 years of education. For regressors we include years of education, potential work experience, experience squared, and dummy variable indicators for the following: female, female union member, male union member, married $\text{female}{ }^{1}$, married male, formerly married $\text{female}{ }^{2}$, formerly married male, Hispanic, Black, American Indian, Asian, and mixed $\text{race}{ }^{3}$. The available sample is 46,943 so the parameter estimates are quite precise and reported in Table 4.2. For standard errors we use the unbiased HC2 formula.

Table 4.2 displays the parameter estimates in a standard tabular format. Parameter estimates and standard errors are reported for all coefficients. In addition to the coefficient estimates the table also reports the estimated error standard deviation and the sample size. These are useful summary measures of fit which aid readers.

Table 4.2: OLS Estimates of Linear Equation for log(wage)

| &nbsp; | $\widehat{\beta}$ | $s(\widehat{\beta})$ |
| :--- | :--- | :--- |
| Education | 0.117 | 0.001 |
| Experience | 0.033 | 0.001 |
| $\text{Experience}{ }^{2}$/100 | -0.056 | 0.002 |
| Female | -0.098 | 0.011 |
| Female Union Member | 0.023 | 0.020 |
| Male Union Member | 0.095 | 0.020 |
| Married Female | 0.016 | 0.010 |
| Married Male | 0.211 | 0.010 |
| Formerly Married Female | -0.006 | 0.012 |
| Formerly Married Male | 0.083 | 0.015 |
| Hispanic | -0.108 | 0.008 |
| Black | -0.096 | 0.008 |
| American Indian | -0.137 | 0.027 |
| Asian | -0.038 | 0.013 |
| Mixed Race | -0.041 | 0.021 |
| Intercept | 0.909 | 0.021 |
| $\widehat{\sigma}$ | 0.565 | &nbsp; |
| Sample Size | 46,943 | &nbsp; |


Standard errors are heteroskedasticity-consistent (Horn-Horn-Duncan formula).

As a general rule it is advisable to always report standard errors along with parameter estimates. This allows readers to assess the precision of the parameter estimates, and as we will discuss in later chapters, form confidence intervals and t-tests for individual coefficients if desired.

The results in Table 4.2 confirm our earlier findings that the return to a year of education is approximately 12\%, the return to experience is concave, single women earn approximately 10\% less then single men, and Blacks earn about 10\% less than whites. In addition, we see that Hispanics earn about 11\% less than whites, American Indians 14\% less, and Asians and Mixed races about 4\% less. We also see there are wage premiums for men who are members of a labor union (about 10\%), married (about 21\%) or formerly married (about 8\%), but no similar premiums are apparent for women.

${ }^{1}$ Defining "married" as marital code 1, 2, or 3.

${ }^{2}$ Defining "formerly married" as marital code 4, 5, or 6.

${ }^{3}$ Race code 6 or higher.

**Note (addendum).** Mathematical completion: With $n = 46{,}943$ and $k = 16$, $(n/(n - k))^{1/2} = (46943/46927)^{1/2} = 1.00017$, so $\widehat{\sigma} = 0.565$ and $s$ agree to three decimal places. Note from `Result (2.4 geometric mean comparison)` that multiplying log-wage dummy coefficients $\widehat{\beta} _ {j}$ by ${100}$ gives the first-order logarithmic approximation $100\widehat{\beta} _ {j}$ to the exact conditional geometric-mean percentage difference $100(\exp(\widehat{\beta} _ {j}) - 1)$: while close for small $\vert\widehat{\beta} _ {j}\vert$ (e.g. Black $-0.096 \mapsto 100(e^{-0.096} - 1) = -9.15{\char"25}$), for Married Male $\widehat{\beta} _ {j} = 0.211$ the exact geometric-mean premium is $100(e^{0.211} - 1) = 23.49{\char"25}$ (versus the $21{\char"25}$ log-point approximation).

**Note.** Section 4.19 Empirical Example. Source passage: Ch_04/Ch_04.md, lines 1257-1289, 1940-1944; manuscript p. 122-123.
