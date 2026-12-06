[Econometrics: records](../README.md) / [`exercises_ch18`](README.md)

### Exercise 18.6

**Depends on:** Example (Section 18.2 Minimum Wage in New Jersey), Example (18.4 Card-Krueger regional employment breakdown), Procedure (18.4 regression exclusion tests for homogeneous treatment and control effects)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 18.6 Use the datafile CK1994 on the textbook webpage. Classical economics teaches that increasing the minimum wage will increase product prices. You can therefore use the Card-Krueger diff-in-diff methodology to estimate the effect of the 1992 New Jersey minimum wage increase on product prices. The data file contains the variables *priceentree*, *pricefry* and *pricesoda*. Create the variable *price* as the sum of these three, indicating the cost of a typical meal.

(a) Some values of *price* are missing. Delete these observations. This will produce an unbalanced panel as *price* may be missing for only one of the two surveys. Balance the panel by deleting the paired observation. This can be accomplished in Stata by the commands:
- `drop if price == .`
- `bys store: gen nperiods = [_N]`
- `keep if nperiods == 2`
(b) Create an analog of Table 18.1 but with the price of a meal rather than the number of employees. Interpret the results.
(c) Estimate an analog of regression (18.2) with price as the dependent variable.
(d) Estimate an analog of regression (18.4) with state fixed effects and price as the dependent variable.
(e) Estimate an analog of regression (18.4) with restaurant fixed effects and price as the dependent variable.
(f) Are the results of these regressions the same?
(g) Create an analog of Table 18.2 for the price of a meal. Interpret the results.
(h) Test for homogeneous treatment effects across regions.
(i) Test for equal control effects across regions.

**Referenced equations:**

$$
    Y _ {i t}=\underset{(1.4)}{23.4}-\underset{(1.5)}{2.9} \mathit{State} _ {i}-\underset{(1.2)}{2.3} \mathit{Time} _ {t}+\underset{(1.34)}{2.75} D _ {i t}+\varepsilon _ {i t} . \qquad (18.2)
$$

$$
    Y _ {i t}=\underset{(1.34)}{2.75} D _ {i t}-\underset{(1.2)}{2.3} \mathit{Time} _ {t}+u _ {i}+\varepsilon _ {i t} \qquad (18.4)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): For causal interpretation on the balanced subsample in part (a), assume missingness of *price* is conditionally exogenous with respect to idiosyncratic price shocks $\varepsilon _ {it}$ (Wooldridge (2025, Section 10.2)); in parts (c)–(f) and (h)–(i), compute standard errors clustered by restaurant (`store`) to match (18.2) and (18.4), noting in part (f) whether restaurant fixed effects in part (e) are treated as nested within `store` clusters in the finite-sample degrees-of-freedom adjustment (as in `xtreg, fe vce(cluster store)` versus explicit dummy-variable OLS; Cameron, Gelbach and Miller (2011)).

**Note.** Section 18.10 Exercises. Source passage: Ch_18/Ch_18.md, lines 389-402; manuscript p. 668.

**Note (references).** (1) Cameron, A. C., Gelbach, J. B., and Miller, D. L. (2011). "Robust Inference With Multiway Clustering." Journal of Business & Economic Statistics, 29(2), 238–249. · [DOI 10.1198/jbes.2010.07136](https://doi.org/10.1198/jbes.2010.07136) (2) Wooldridge, J. M. (2025). "Two-way fixed effects, the two-way Mundlak regression, and difference-in-differences estimators." Empirical Economics, 69, 2545–2587. · [DOI 10.1007/s00181-025-02807-z](https://doi.org/10.1007/s00181-025-02807-z)
