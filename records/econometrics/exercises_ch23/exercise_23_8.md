[Econometrics: records](../README.md) / [`exercises_ch23`](README.md)

### Exercise 23.8

**Depends on:** Definition (23.1 CES production function regression model), Example (23.1 CES electricity production), Example (23.3 NLLS estimation of Box-Cox CES and regression kink models)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 23.8** The file `PSS2017` contains a subset of the data from Papageorgiou, Saam, and Schulte (2017). For a robustness check they re-estimated their CES production function using approximated capital stocks rather than capacities as their input measures. Estimate the model (23.3) using this alternative measure. The variables for $Y, X _ {1}$, and $X _ {2}$ are *EG_total*, *EC_c_alt*, and *EC_d_alt*, respectively. Compare the estimates with those reported in Table 23.1.

**Referenced equations:**

$$
    \log Y=\beta+\frac{\nu}{\rho} \log \left(\alpha X _ {1}^{\rho}+(1-\alpha) X _ {2}^{\rho}\right)+e \qquad (23.3)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Well-posed NLLS estimation of (23.3) requires strictly positive observations $Y _ {it}, X _ {1,it}, X _ {2,it} \gt 0$, parameter domain constraints $\alpha \in (0, 1)$, ${\nu \gt 0}$, and ${\rho \le 1}$ with the Cobb–Douglas continuous extension $\beta + \nu[\alpha\log X _ {1} + (1 - \alpha)\log X _ {2}]$ at $\rho = 0$, and clustering standard errors by country for comparability with Table 23.1 (using $\vert g'(\widehat{\rho})\vert = (1 - \widehat{\rho})^{-2}$ if reporting the delta-method standard error of $\widehat{\sigma} = (1 - \widehat{\rho})^{-1}$).

**Note.** Section 23.11 Exercises. Source passage: Ch_23/Ch_23.md, lines 558-558; manuscript p. 788.

**Note (references).** (1) Papageorgiou, Chris, Marianne Saam, and Patrick Schulte (2017): “Substitution between clean and dirty energy inputs: A macroeconomic perspective,” *The Review of Economics and Statistics*, 99, 281-290. · [DOI 10.1162/rest_a_00592](https://doi.org/10.1162/rest_a_00592)
