[Econometrics: records](../README.md) / [`exercises_ch21`](README.md)

### Exercise 21.7

**Depends on:** Example (21.2 Head Start application), Definition (21.4 local linear sharp RDD estimator), Definition (21.5 asymptotic variance estimator and standard error for sharp RDD), Exercise 21.6

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 21.7 Use the datafile LM2007 on the textbook webpage. Ludwig and Miller (2007) shows that similar RDD estimates for other forms of mortality do not display similar discontinuities. Perform a similar check. Estimate the conditional ATE using the dependent variable mort_age59_injury_postHS (mortality due to injuries in the 5-9 age group).

**Note (addendum).** Mathematical completion (problem hypotheses): Use the kernel, bandwidth(s), cut-off $c = 59.1984$, and standard-error estimator of `Exercise 21.6`; for this falsification check to test zero placebo jump, assume potential injury-mortality CEFs $m _ {0}^{\mathrm{inj}}(x)$ and $m _ {1}^{\mathrm{inj}}(x)$ are continuous at $x = c$ with $𝔼\vert Y _ {d}^{\mathrm{inj}}\vert \lt \infty$.

**Note.** Section 21.12 Exercises. Source passage: Ch_21/Ch_21.md, lines 369-369; manuscript p. 758.

**Note (references).** (1) Ludwig, Jens, and Douglas L. Miller (2007): “Does head start improve children’s life chances? Evidence from a regression discontinuity design,” *Quarterly Journal of Economics*, 122, 159-208. · [DOI 10.1162/qjec.122.1.159](https://doi.org/10.1162/qjec.122.1.159)
