[Econometrics: records](../README.md) / [`exercises_ch17`](README.md)

### Exercise 17.17

**Depends on:** Example (17.2 Compustat firm investment panel Invest1993), Definition (17.39 Arellano-Bond one-step and two-step GMM estimators), Definition (17.42 Blundell-Bond one-step and two-step system GMM estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.17** Use the datafile Invest1993 on the textbook webpage. You will be estimating the panel AR(1) $D _ {i t}=\alpha D _ {i, t-1}+u _ {i}+\varepsilon _ {i t}$ for $D=$ debt $/$ assets (this is debta in the datafile). See the description file for definitions.

(a) Estimate the model using Arellano-Bond twostep GMM with clustered standard errors.
(b) Re-estimate using Blundell-Bond twostep GMM.
(c) Experiment with your results, trying twostep versus onestep, AR(1) versus AR(2), number of lags used as instruments, and classical versus robust standard errors. What makes the most difference for the coefficient estimates? For the standard errors?

**Note (addendum).** Mathematical completion (problem hypotheses): Well-posedness of two-step GMM on `Invest1993` ($N = 1962$, $1970\text{--}1991$) requires specifying the baseline lag window for GMM instruments (all available lags $s \ge 2$ vs capped lags such as $2 \le s \le 6$ in Section 17.44, ensuring total moment count $\ell \le N$ so $\widehat{\boldsymbol{\Omega}} _ {2}$ is invertible), whether year dummies are included alongside a level-equation intercept in part (b), and absence of serial correlation in $\varepsilon _ {it}$ (plus (17.101) in part (b)).

**Note.** Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2464-2468; manuscript p. 653.
