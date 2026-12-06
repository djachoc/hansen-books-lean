[Econometrics: records](../README.md) / [`exercises_ch26`](README.md)

### Exercise 26.15

**Depends on:** Definition (26.4 conditional logit model), Definition (26.4 conditional logit MLE), Example (26.4 Koppelman transportation conditional logit)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 26.15** Use the `Koppelman` dataset. Estimate conditional logit models similar to those reported in Table 26.1 but with the following modifications. For each case report the estimated coefficients and standard errors for the cost and time variables, the log-likelihood, and describe how the results change.

(a) Replicate the results of Table 26.1 for conditional logit with the same variables. Note: the regressors used in Table 26.1 are *cost*, *intime*, *income*, and *urban*.
(b) Add the variable *outtime*, which is out-of-vehicle time.
(c) Replace *intime* with *time=intime+outtime*.
(d) Replace *cost* and *intime* with log(*cost*) and log(*intime*).

**Note (addendum).** Mathematical completion (problem hypotheses): Replicating Table 26.1 requires setting `train` as the base alternative ($\beta _ {\mathtt{Train}} = 0$) and including alternative-specific constants together with `income` and `urban` slopes for `air`, `bus`, and `car`; part (d) additionally requires strict positivity $\mathtt{cost} _ {ij} \gt 0$ and $\mathtt{intime} _ {ij} \gt 0$ across all observations and alternatives.

**Note.** Section 26.14 Exercises. Source passage: Ch_26/Ch_26.md, lines 815-820; manuscript p. 852.
