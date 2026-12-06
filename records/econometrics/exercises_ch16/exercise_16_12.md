[Econometrics: records](../README.md) / [`exercises_ch16`](README.md)

### Exercise 16.12

**Depends on:** Definition (16.13 Augmented Dickey-Fuller statistic), Theorem 16.14

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 16.12** For each of the following monthly series from `FRED-MD` implement the Dickey-Fuller unit root test. For each, you need to consider the AR order $p$ and the trend specification.

(a) log real personal income: log(*rpi*)
(b) industrial production index: *indpro*
(c) housing starts: *houst*
(d) help-wanted index: *hwi*
(e) civilian labor force: *clf16ov*
(f) initial claims: *claims*
(g) industrial production index (fuels): *ipfuels*

**Note (addendum).** Mathematical completion (problem hypotheses): When comparing candidate autoregressive orders $p \in \lbrace1, \dots, p _ {\max}\rbrace$ via information criteria such as AIC or BIC, restrict all candidate regressions (16.7) to the common effective sample $t = p _ {\max} + 1, \dots, n$ (dropping any missing boundary observations consistently and verifying strict positivity before taking natural logarithms in part (a)), and assume the innovations satisfy the martingale-difference and positive-variance conditions of `Theorem 16.14` under $ℍ _ {0}$.

**Note.** Section 16.23 Exercises. Source passage: Ch_16/Ch_16.md, lines 1822-1830; manuscript p. 600.
