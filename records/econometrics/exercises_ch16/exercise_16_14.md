[Econometrics: records](../README.md) / [`exercises_ch16`](README.md)

### Exercise 16.14

**Depends on:** Definition (16.21 VECM rank likelihood ratio trace statistic), Theorem 16.22, Procedure (16.21 sequential cointegration rank test)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 16.14** For each of the following monthly pairs from `FRED-MD` test the hypothesis of no cointegration using the Johansen trace test. For each, you need to consider the VAR order $p$ and the trend specification.

(a) 3-month treasury interest rate (*tb3ms*) and 10-year treasury interest rate (*gs10*). Note: In the text we implemented the test on the quarterly series, not monthly.
(b) interest rate on AAA bonds (*aaa*) and interest rate on BAA bonds (*baa*).
(c) log(industrial production durable consumer goods) and log(industrial production nondurable consumer goods) (log of *ipdcongd* and *ipncongd*).

**Note (addendum).** Mathematical completion (problem hypotheses): Verify strict positivity of *ipdcongd* and *ipncongd* prior to log transformation in part (c), align candidate levels $\mathop{\mathrm{VAR}}\nolimits(p)$ models ($p \in \lbrace1, \dots, p _ {\max}\rbrace$) on the common effective sample $t = p _ {\max} + 1, \dots, n$ when selecting lag length (noting that a levels $\mathop{\mathrm{VAR}}\nolimits(p)$ corresponds to $p - 1$ lagged differences in the VECM (16.24)), and assume the system innovations form a strictly stationary, ergodic MDS with ${\Sigma \gt 0}$ satisfying `Theorem 16.18` and `Theorem 16.22` (with nonzero level drift $\alpha _ {\perp}^{\prime}a \ne 0$ whenever Trend Model 3 critical values in Table 16.7 are used).

**Note.** Section 16.23 Exercises. Source passage: Ch_16/Ch_16.md, lines 1834-1838; manuscript p. 600.
