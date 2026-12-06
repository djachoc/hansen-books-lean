[Econometrics: records](../README.md) / [`ch18`](README.md)

### Definition (18.2 difference-in-difference model with controls)

**Depends on:** Definition (18.2 basic difference-in-difference model)

**Statement.**
Another common generalization is to augment the regression with controls $X _ {i t}$. This model is

$$
    Y _ {i t}=\theta D _ {i t}+X _ {i t}^{\prime} \beta+u _ {i}+v _ {t}+\varepsilon _ {i t} \qquad (18.5)
$$

**Note (addendum).** Mathematical completion: Well-posedness of two-way fixed effects OLS on (18.5) requires $\sum _ {i,t}\ddot{Z} _ {it}\ddot{Z} _ {it}^{\prime} \gt 0$ for $Z _ {it} = (D _ {it}, X _ {it}^{\prime})^{\prime}$ (any purely unit-invariant or time-invariant components of $X _ {i t}$ are collinear with $u _ {i} + v _ {t}$ and must be omitted). Causally, augmenting DiD with controls $X _ {i t}$ requires two conditions beyond additive linearity: (1) *No Bad Controls* $X _ {i t}(1) = X _ {i t}(0)$ (Wooldridge (2025, Assumption NBC and Eq. 10.1)), since conditioning on post-treatment covariates affected by $D _ {i t}$ blocks indirect causal channels $D _ {it} \to X _ {it} \to Y _ {it}$ and induces selection bias; and (2) *correct trend and heterogeneity interactions*, because (18.5) omits period-by-covariate terms $fs _ {t}\cdot X _ {i}$ needed when conditional parallel trends $𝔼[Y _ {it}(0) - Y _ {i1}(0) \mid 𝑫 _ {i}, X _ {i}] = 𝔼[Y _ {it}(0) - Y _ {i1}(0) \mid X _ {i}]$ depend on $X _ {i}$ (Wooldridge (2025, Eqs. 4.7–4.9)) as well as cohort-centered moderating interactions $D _ {it}\cdot(X _ {i} - \bar{X} _ {1})^{\prime}\delta$, without which heterogeneous treatment effects $\tau(X _ {i})$ can prevent fixed-effects OLS from estimating any convexly weighted average treatment effect (Arkhangelsky and Imbens (2024, Section 2.2); Wooldridge (2025, Section 10.1)).

**Note.** Section 18.2 Minimum Wage in New Jersey. Source passage: Ch_18/Ch_18.md, lines 79-83; manuscript p. 656.

**Note (references).** (1) Arkhangelsky, D. and Imbens, G. W. (2024). "Fixed effects and the generalized Mundlak estimator." The Review of Economic Studies, 91(5), 2545–2571. · [DOI 10.1093/restud/rdad089](https://doi.org/10.1093/restud/rdad089) (2) Wooldridge, J. M. (2025). "Two-way fixed effects, the two-way Mundlak regression, and difference-in-differences estimators." Empirical Economics, 69, 2545–2587. · [DOI 10.1007/s00181-025-02807-z](https://doi.org/10.1007/s00181-025-02807-z)
