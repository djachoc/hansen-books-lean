[Econometrics: records](../README.md) / [`exercises_ch17`](README.md)

### Exercise 17.16

**Depends on:** Exercise 17.15, Definition 17.1, Definition 17.2, Definition (17.39 Arellano-Bond one-step and two-step GMM estimators), Definition (17.41 Arellano-Bond GMM instrument matrix with predetermined regressors), Definition (17.42 Blundell-Bond one-step and two-step system GMM estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.16** This exercise uses the same dataset as the previous question. Blundell and Bond (1998) estimated a dynamic panel regression of log employment $N$ on log real wages $W$ and log capital $K$. The following specification ${ }^{1}$ used the Arellano-Bond one-step estimator, treating $W _ {i, t-1}$ and $K _ {i, t-1}$ as predetermined.

$$
    N _ {i t}=\underset{(.0842)}{.7075} N _ {i, t-1}-\underset{(.1171)}{.7088} W _ {i t}+\underset{(.1113)}{.5000} W _ {i, t-1}+\underset{(.1010)}{.4660} K _ {i t}-\underset{(.0859)}{.2151} K _ {i, t-1} . \qquad (17.114)
$$

This equation also included year dummies and the standard errors are clustered.

(a) Estimate (17.114) using the Arellano-Bond one-step estimator treating $W _ {i t}$ and $K _ {i t}$ as strictly exogenous.
(b) Estimate (17.114) treating $W _ {i, t-1}$ and $K _ {i, t-1}$ as predetermind to verify the results in (17.114). What is the difference between the estimates treating the regressors as strictly exogenous versus predetermined?
(c) Estimate the equation using the Blundell-Bond one-step systems GMM estimator.
(d) Interpret the coefficient estimates viewing (17.114) as a firm-level labor demand equation.
(e) Describe the impact on the standard errors of the Blundell-Bond estimates in part (c) if you forget to use clustering. (You do not have to list all the standard errors, but describe the magnitude of the impact.)

**Note (addendum).** Mathematical completion (problem hypotheses): Note an essential terminology convention from Blundell and Bond (1998, Table 4, col. 3) needed to replicate (17.114) in part (b): because (17.114) includes *contemporaneous* $(W _ {i t}, K _ {i t})$ alongside $(W _ {i,t-1}, K _ {i,t-1})$, saying $\text{"}W _ {i,t-1}$ and $K _ {i,t-1}$ are predetermined" ($𝔼[W _ {i,t-1-s}\varepsilon _ {it}] = 𝔼[K _ {i,t-1-s}\varepsilon _ {it}] = 0$ for $s \ge 0$) means contemporaneous $(W _ {i t}, K _ {i t})$ are treated as **endogenous** with respect to $\varepsilon _ {it}$, so GMM instruments in the differenced equation start at lag $t - 2$ ($(N _ {i1}, \dots, N _ {i,t-2}, W _ {i1}, \dots, W _ {i,t-2}, K _ {i1}, \dots, K _ {i,t-2})$, plus differenced year dummies) and level-equation instruments in part (c) use $(\Delta N _ {i,t-1}, \Delta W _ {i,t-1}, \Delta K _ {i,t-1})$ plus an intercept and year dummies (whereas part (a) treats $(W _ {i t}, K _ {i t})$ as strictly exogenous, using $(\Delta W _ {it}, \Delta W _ {i,t-1}, \Delta K _ {it}, \Delta K _ {i,t-1})$ as standard IV instruments alongside GMM lags $N _ {i1}, \dots, N _ {i,t-2}$).

**Note.** Footnote 1 cites Blundell and Bond (1998), Table 4, column 3. Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2450-2462; manuscript p. 652-653.

**Note (references).** (1) Blundell, Richard and Stephen Bond (1998): “Initial conditions and moment restrictions in dynamic panel data models,” *Journal of Econometrics*, 87, 115-143. · [DOI 10.1016/s0304-4076(98)00009-8](https://doi.org/10.1016/s0304-4076%2898%2900009-8)
