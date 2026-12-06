[Econometrics: records](../README.md) / [`exercises_ch17`](README.md)

### Exercise 17.18

**Depends on:** Example (17.2 Compustat firm investment panel Invest1993), Definition 17.2, Definition (17.39 Arellano-Bond one-step and two-step GMM estimators), Definition (17.41 Arellano-Bond GMM instrument matrix with predetermined regressors), Definition (17.42 Blundell-Bond one-step and two-step system GMM estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.18** Use the datafile Invest1993 on the textbook webpage. You will be estimating the model

$$
    D _ {i t}=\alpha D _ {i, t-1}+\beta _ {1} I _ {i, t-1}+\beta _ {2} Q _ {i, t-1}+\beta _ {3} C F _ {i, t-1}+u _ {i}+\varepsilon _ {i t} .
$$

The variables are debta, inva, vala, and cfa in the datafile. See the description file for definitions.

(a) Estimate the above regression using Arellano-Bond two-step GMM with clustered standard errors treating all regressors as predetermined.
(b) Re-estimate using Blundell-Bond two-step GMM treating all regressors as predetermined.
(c) Experiment with your results, trying two-step versus one-step, number of lags used as instruments, and classical versus robust standard errors. What makes the most difference for the coefficient estimates? For the standard errors?

**Note (addendum).** Mathematical completion (problem hypotheses): Because the regressors $(I _ {i,t-1}, Q _ {i,t-1}, C F _ {i,t-1})$ in the structural equation are already lagged one period relative to $D _ {i t}$, treating $(I _ {i,t-1}, Q _ {i,t-1}, C F _ {i,t-1})$ as predetermined (`Definition 17.2`, $𝔼[X _ {i,t-1-s}\varepsilon _ {it}] = 𝟎$ for $s \ge 0$) makes $(D _ {i,t-2}, I _ {i,t-2}, Q _ {i,t-2}, C F _ {i,t-2})$ and deeper lags valid instruments in the differenced equation (17.99) and $(\Delta D _ {i,t-1}, \Delta I _ {i,t-1}, \Delta Q _ {i,t-1}, \Delta CF _ {i,t-1})$ (plus an intercept) valid instruments in the level equation (17.103)–(17.104), requiring $\ell \le N$ for nonsingularity of the two-step weight matrix $\widehat{\boldsymbol{\Omega}} _ {2}$.

**Note.** Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2470-2480; manuscript p. 653.
