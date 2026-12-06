[Econometrics: records](../README.md) / [`exercises_ch26`](README.md)

### Exercise 26.18

**Depends on:** Definition (26.9 general multinomial probit and differenced utility), Definition (26.9 GHK simulated maximum likelihood), Example (26.4 Koppelman transportation conditional logit), Example (26.9 Koppelman transportation general multinomial probit)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 26.18** Use the `Koppelman` dataset. Estimate a general multinomial probit model similar to that reported in Table 26.1 but with the following modifications. For each case report the estimated coefficients and standard errors for the cost and time variables, the log-likelihood, and describe how the results change.

(a) Replicate the results of Table 26.1 for multinomial probit with the same variables.
(b) Replace *cost* and *intime* with log(*cost*) and log(*intime*).

**Note (addendum).** Mathematical completion (problem hypotheses): Replicating Table 26.1 requires setting `train` as the base alternative ($\beta _ {\mathtt{Train}} = 0$), `air` as the scale alternative with differenced error variance normalized to $\mathop{\mathrm{var}}\nolimits(\varepsilon _ {\mathtt{Air}} - \varepsilon _ {\mathtt{Train}}) = 2$ (`Example (26.9 Koppelman transportation general multinomial probit)`), positive definiteness of the ${3 \times 3}$ differenced covariance matrix $\Sigma _ {\mathtt{Train}} \gt 0$, a specified GHK simulation draw count $R$ and seed, and $\mathtt{cost} _ {ij} \gt 0$, $\mathtt{intime} _ {ij} \gt 0$ in part (b).

**Note.** Section 26.14 Exercises. Source passage: Ch_26/Ch_26.md, lines 835-838; manuscript p. 852.
