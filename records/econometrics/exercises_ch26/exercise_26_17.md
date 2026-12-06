[Econometrics: records](../README.md) / [`exercises_ch26`](README.md)

### Exercise 26.17

**Depends on:** Definition (26.7 mixed logit model and log-likelihood), Definition (26.7 Monte Carlo integration for mixed logit), Example (26.4 Koppelman transportation conditional logit), Example (26.7 Koppelman transportation mixed logit)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 26.17** Use the `Koppelman` dataset. Estimate a mixed logit model similar to that reported in Table 26.1 but with the following modifications. For each case report the estimated coefficients and standard errors for the cost and time variables, the log-likelihood, and describe how the results change.

(a) Replicate the results of Table 26.1 for mixed logit with the same variables.
(b) Replace *intime* with *time=intime+outtime*.
(c) Treat the coefficient on *intime* as the negative of a lognormal random variable. (Replace *intime* with *nintime=-intime* and treat the coefficient as lognormally distributed.) How do you compare the results of the estimated models?

**Note (addendum).** Mathematical completion (problem hypotheses): Set `train` as the base alternative ($\beta _ {\mathtt{Train}} = 0$) with fixed slopes on `cost`, `income`, `urban`, and constants; because simulated maximum likelihood (`Definition (26.7 Monte Carlo integration for mixed logit)`) depends on the pseudo-random (or Halton) draw sequence of size $G$, exact numerical replication requires specifying $G$ and the random seed (with $G$ large enough that simulation error is negligible). Note in part (c) that if the random coefficient on `nintime = -intime` is $\exp(\zeta)$ with $\zeta \sim \mathrm{N}(\mu _ {\zeta}, \sigma _ {\zeta}^{2})$, the implied population mean and variance of the `intime` slope are $-\exp(\mu _ {\zeta} + \sigma _ {\zeta}^{2}/2)$ and $\exp(2\mu _ {\zeta} + \sigma _ {\zeta}^{2})(e^{\sigma _ {\zeta}^{2}} - 1)$ (`hansen_2022_probabilitystatistics :: Result (3.22 lognormal moments)`).

**Note.** Section 26.14 Exercises. Source passage: Ch_26/Ch_26.md, lines 829-833; manuscript p. 852.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
