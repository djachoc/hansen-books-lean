[Econometrics: records](../README.md) / [`exercises_ch17`](README.md)

### Exercise 17.15

**Depends on:** Definition (17.27 two-way error component model and two-way within estimator), Definition (17.39 Arellano-Bond one-step and two-step GMM estimators), Definition (17.42 Blundell-Bond one-step and two-step system GMM estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.15** In this exercise you will replicate and extend the empirical work reported in Arellano and Bond (1991) and Blundell and Bond (1998). Arellano-Bond gathered a dataset of 1031 observations from an unbalanced panel of 140 U.K. companies for 1976-1984 and is in the datafile AB1991 on the textbook webpage. The variables we will be using are log employment $(N)$, log real wages ( $W$ ), and log capital ( $K$ ). See the description file for definitions.

(a) Estimate the panel AR(1) $K _ {i t}=\alpha K _ {i t-1}+u _ {i}+v _ {t}+\varepsilon _ {i t}$ using Arellano-Bond one-step GMM with clustered standard errors. Note that the model includes year fixed effects.
(b) Re-estimate using Blundell-Bond one-step GMM with clustered standard errors.
(c) Explain the difference in the estimates.

**Note (addendum).** Mathematical completion (problem hypotheses): On the unbalanced `AB1991` panel ($N = 140$ firms, $1976\text{--}1984$), replicability requires specifying the instrument set: following Arellano and Bond (1991) and Blundell and Bond (1998), use all available lagged levels $K _ {i,1}, \dots, K _ {i,t-2}$ in the first-differenced equations, add $\Delta K _ {i,t-1}$ and an intercept in the level equations for part (b), and treat the year fixed effects $v _ {t}$ as strictly exogenous instruments in both equations under serially uncorrelated $\varepsilon _ {it}$ (plus initial-condition orthogonality (17.101) for part (b)).

**Note.** Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2444-2448; manuscript p. 652.

**Note (references).** (1) Arellano, Manuel and Stephen Bond (1991): “Some tests of specification for panel data: Monte Carlo evidence and an application to employment equations,” *Review of Economic Studies*, 58, 277-297. · [DOI 10.2307/2297968](https://doi.org/10.2307/2297968) (2) Blundell, Richard and Stephen Bond (1998): “Initial conditions and moment restrictions in dynamic panel data models,” *Journal of Econometrics*, 87, 115-143. · [DOI 10.1016/s0304-4076(98)00009-8](https://doi.org/10.1016/s0304-4076%2898%2900009-8)
