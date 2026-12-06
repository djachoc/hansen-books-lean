[Econometrics: records](../README.md) / [`examples_ch23`](README.md)

### Example (23.1 CES electricity production)

**Depends on:** Definition (23.1 CES production function regression model)

**Statement.**
We illustrate CES production function estimation with a modification of Papageorgiou, Saam, and Schulte (2017). These authors estimate a CES production function for electricity production where $X _ {1}$ is generation capacity using "clean" technology and $X _ {2}$ is generation capacity using "dirty" technology. They estimate the model using a panel of 26 countries for the years 1995 to 2009. Their goal was to measure the elasticity of substitution between clean and dirty electrical generation. The data file `PPS2017` is an extract of the authors' dataset.

**Note (printed slip).** The passage prints the data file name as `PPS2017`; the dataset for Papageorgiou, Saam, and Schulte (2017) is `PSS2017` (as in Exercise 23.8).

**Note (addendum).** Mathematical completion: Estimating the log-CES regression (23.3) on the country-year panel ($N = 26$ countries, $T = 15$ years) requires strictly positive output and both clean and dirty capacities ($Y _ {it} \gt 0$, $X _ {1,it} \gt 0$, $X _ {2,it} \gt 0$) whenever ${\rho \le 0}$ is admissible in the search space (whereas for ${\rho \gt 0}$, $\alpha X _ {1,it}^{\rho} + (1 - \alpha)X _ {2,it}^{\rho} \gt 0$ remains well-defined even if $X _ {1,i t} = 0$). Moreover, pooled NLLS consistency requires $𝔼[e _ {it} \mid X _ {1,it}, X _ {2,it}] = 0$ (ruling out unobserved country productivity effects correlated with clean/dirty capacity mixes unless eliminated via `Definition (23.6 nonlinear panel models and transformations)`), and country-clustered standard errors rely on $N \to \infty$ asymptotics that can slightly under-cover at $N = 26$.

**Note.** Section 23.1 Introduction. Source passage: Ch_23/Ch_23.md, lines 61-61; manuscript p. 773.

**Note (references).** (1) Papageorgiou, Chris, Marianne Saam, and Patrick Schulte (2017): “Substitution between clean and dirty energy inputs: A macroeconomic perspective,” *The Review of Economics and Statistics*, 99, 281-290. · [DOI 10.1162/rest_a_00592](https://doi.org/10.1162/rest_a_00592)
