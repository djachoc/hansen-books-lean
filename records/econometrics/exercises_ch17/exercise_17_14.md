[Econometrics: records](../README.md) / [`exercises_ch17`](README.md)

### Exercise 17.14

**Depends on:** Definition (17.9 fixed effects estimator), Definition (17.17 least squares estimators of individual fixed effects), Definition (17.33 Hausman-Taylor model and 2SLS estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.14** In Section 17.33 verify that in the just-identified case the 2SLS estimator $\widehat{\beta} _ {2 \text { sls }}$ simplifies as claimed: $\widehat{\beta} _ {1}$ and $\widehat{\beta} _ {2}$ are the fixed effects estimator. $\widehat{\gamma} _ {1}$ and $\widehat{\gamma} _ {2}$ equal the 2SLS estimator from a regression of $\widehat{𝒖}$ on $𝒁 _ {1}$ and $𝒁 _ {2}$ using $\overline{𝑿} _ {1}$ as an instrument for $𝒁 _ {2}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume exact just-identification $k _ {1} = \ell _ {2}$, full within rank $\dot{𝑿}^{\prime}\dot{𝑿} \gt 𝟎$ for $\dot{𝑿} = [\dot{𝑿} _ {1}, \dot{𝑿} _ {2}]$, and nonsingularity of the $(\ell _ {1} + \ell _ {2}) \times (\ell _ {1} + \ell _ {2})$ cross-product $[𝒁 _ {1}, \overline{𝑿} _ {1}]^{\prime}[𝒁 _ {1}, 𝒁 _ {2}]$; note that in the matrix notation of Section 17.33, $\widehat{𝒖} = \overline{𝒀} - \overline{𝑿} _ {1}\widehat{\beta} _ {1} - \overline{𝑿} _ {2}\widehat{\beta} _ {2}$, $𝒁 _ {1}$, $𝒁 _ {2}$, and $\overline{𝑿} _ {1}$ are $n$-row observation-stacked matrices (so on unbalanced panels the second-step 2SLS regression runs at the $n$-observation level, equivalently weighting each individual $i$ by $T _ {i}$, and reduces to unweighted individual-level 2SLS when the panel is balanced).

**Note.** Asks for a proof of Result (17.33 two-step simplification of just-identified Hausman-Taylor 2SLS estimator). Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2442-2442; manuscript p. 652.
