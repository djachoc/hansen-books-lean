[Econometrics: records](../README.md) / [`exercises_ch26`](README.md)

### Exercise 26.16

**Depends on:** Definition (26.6 nested logit model), Definition (26.6 nested logit MLE), Example (26.4 Koppelman transportation conditional logit), Example (26.6 Koppelman transportation nested logit)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 26.16** Use the `Koppelman` dataset. Estimate a nested logit model similar to those reported in Table 26.1 but with the following modifications. For each case report the estimated coefficients and standard errors for the cost and time variables, the log-likelihood, and describe how the results change.

(a) Replicate the results of Table 26.1 for nested logit with the same variables. Note: You will need to constrain the dissimilarity parameter for \{train, bus\}.
(b) Replace *cost* and *intime* with log(*cost*) and log(*intime*).
(c) Use the groupings \{car\} and \{train, bus, air\}. Why (or why not) might this nesting make sense?
(d) Use the groupings \{air\} and \{train, bus, car\}.Why (or why not) might this nesting make sense?

**Note (addendum).** Mathematical completion (problem hypotheses): Set `train` as the base alternative ($\beta _ {\mathtt{Train}} = 0$) with alternative-specific constants for `air`, `bus`, and `car`, require $\mathtt{cost} _ {ij} \gt 0$ and $\mathtt{intime} _ {ij} \gt 0$ in part (b), and in parts (c)–(d) fix the dissimilarity parameter of the singleton nest ($\lbrace\mathtt{car}\rbrace$ or $\lbrace\mathtt{air}\rbrace$, $K _ {j} = 1$) to $\tau = 1$ (since it is unidentified) while constraining the three-alternative nest's dissimilarity parameter to $(0, 1]$ if the unconstrained maximizer exceeds ${1}$.

**Note.** Section 26.14 Exercises. Source passage: Ch_26/Ch_26.md, lines 822-827; manuscript p. 852.
