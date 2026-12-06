[Econometrics: records](../README.md) / [`exercises_ch12`](README.md)

### Exercise 12.1

**Depends on:** Definition (12.9 instrumental variables and indirect least squares estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.1** Consider the single equation model $Y=Z \beta+e$ where $Y$ and $Z$ are both real-valued (${1 \times 1}$). Let $\widehat{\beta}$ denote the IV estimator of $\beta$ using as an instrument a dummy variable $D$ (takes only the values 0 and 1). Find a simple expression for the IV estimator in this context.

**Note (addendum).** Mathematical completion (problem hypotheses): For the finite-sample IV estimator $\widehat{\beta}$ in the no-intercept model $Y = Z\beta + e$ using binary instrument $D \in \lbrace0, 1\rbrace$ to be well-defined and finite on the sample $\lbrace(Y _ {i}, Z _ {i}, D _ {i})\rbrace _ {i=1}^{n}$, assume $\sum _ {i=1}^{n}D _ {i}Z _ {i} \neq 0$ (which requires in particular that $\sum _ {i=1}^{n}D _ {i} \ge 1$).

**Note.** Derives the binary-instrument IV formula (compare Definition (12.11 Wald estimator) when an intercept is included). Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3466-3466; manuscript p. 407.
