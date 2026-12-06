[Econometrics: records](../README.md) / [`exercises_ch27`](README.md)

### Exercise 27.9

**Depends on:** Definition (27.2 Tobit regression model), Definition (27.2 truncated distribution), Definition (27.5 Tobit maximum likelihood estimator), Definition (27.7 censored least absolute deviations estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 27.9 Take the `CHJ2004` dataset. The variables *tinkind* and *income* are household transfers received in-kind and household income, respectively. Divide both variables by 1000 to standardize. Create the regressor *Dincome*=(*income*$\text{-1)}\times \mathbb{1}\lbrace\mathit{income}\gt1\rbrace$.

(a) Estimate a linear regression of *tinkind* on *income* and *Dincome*. Interpret the results.
(b) Calculate the percentage of censored observations (the percentage for which *tinkind* $=0$. Do you expect censoring bias to be a problem in this example?
(c) Suppose you try and fix the problem by omitting the censored observations. Estimate the regression on the subsample of observations for which *tinkind* ${\gt 0}$.
(d) Estimate a Tobit regression of of *tinkind* on *income* and *Dincome*.
(e) Estimate the same regression using CLAD.
(f) Interpret and explain the differences between your results in (a)-(e).

**Note.** Section 27.13 Exercises. Source passage: Ch_27/Ch_27.md, lines 643-650; manuscript p. 868.
