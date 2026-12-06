[Econometrics: records](../README.md) / [`exercises_ch26`](README.md)

### Exercise 26.14

**Depends on:** Definition (26.6 nested logit model), Definition (26.6 nested logit MLE), Example (26.2 CPS marital status probabilities)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 26.14** Use the `cps09mar` dataset and the subset of women. Estimate a nested logit model for marriage status as a function of *age*. Describe how you decide on the grouping of alternatives.

**Note (addendum).** Mathematical completion (problem hypotheses): Because `age` is an individual-specific (alternative-invariant) regressor $W$ with no alternative-varying regressors $X _ {j k}$, identification of the dissimilarity parameters $\tau _ {j} \in (0, 1]$ on multi-alternative nests ($K _ {j} \ge 2$) requires allowing the `age` coefficients $\beta _ {jk}$ to vary across alternatives *within* nests (fixing one base alternative $\beta _ {JK _ {J}} = 0$ and setting $\tau _ {j} = 1$ on any singleton nest with $K _ {j} = 1$; if `age` slopes vary only across groups as in Stata `nlogit`'s default upper-level specification, $\tau _ {j}$ is absorbed into the intercepts and is unidentified).

**Note.** Section 26.14 Exercises. Source passage: Ch_26/Ch_26.md, lines 813-813; manuscript p. 851.
