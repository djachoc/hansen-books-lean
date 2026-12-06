[Econometrics: records](../README.md) / [`exercises_ch20`](README.md)

### Exercise 20.15

**Depends on:** Definition (20.5 spline regression model and sieve basis), Definition (20.17 cross-validation criterion), Definition (20.20 pointwise confidence interval), Definition (20.22 partially linear series model)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.15** The RR2010 dataset is from Reinhart and Rogoff (2010). It contains observations on annual U.S. GDP growth rates, inflation rates, and the debt/gdp ratio for the long time span 1791-2009. The paper made the strong claim that GDP growth slows as debt/gdp increases, and in particular that this relationship is nonlinear with debt negatively affecting growth for debt ratios exceeding 90\%. Their full dataset includes 44 countries, our extract only includes the United States. Let $Y _ {t}$ denote GDP growth and let $D _ {t}$ denote debt/gdp. We will estimate the partially linear specification

$$
    Y _ {t}=\alpha Y _ {t-1}+m\left(D _ {t-1}\right)+e _ {t}
$$

using a linear spline for $m(D)$.

(a) Estimate (1) linear model; (2) linear spline with one knot at $D _ {t-1}=60$; (3) linear spline with two knots at 40 and 80 . Plot the three estimates.
(b) For the model with one knot plot with 95\% confidence intervals.
(c) Compare the three splines models using either cross-validation or AIC. Which is the preferred specification?
(d) Interpret the findings.

**Note (addendum).** Mathematical completion (problem hypotheses): Include an intercept inside the linear spline basis for $m(D _ {t-1})$ (so $X _ {2K}(D _ {t-1}) = (1, D _ {t-1}, (D _ {t-1} - \tau _ {1}) _ {+}, \dots)^{\prime}$ while $X _ {1t} = Y _ {t-1}$ has no separate constant, giving total regression dimensions $K _ {\text{tot}} \in \lbrace3, 4, 5\rbrace$ across specifications (1)–(3) on the effective lagged sample $t = 2, \dots, T$ with missing-observation rows dropped consistently across all three models so CV/AIC are computed on identical sample sizes). Because $(Y _ {t}, D _ {t})$ is a persistence-exhibiting annual time series with lagged dependent variable $Y _ {t-1}$, asymptotic validity requires stationarity/mixing and predeterminedness $𝔼[e _ {t} \mid Y _ {t-1}, D _ {t-1}] = 0$ (for leave-one-out CV and HC3 intervals, martingale-difference / serially uncorrelated $e _ {t}$, or Newey-West HAC standard errors if $e _ {t}$ is serially correlated); when plotting $d \mapsto \widehat{m}(d)$ in parts (a)–(b), fix a common anchoring value for $Y _ {t-1}$ (such as $\bar{Y} _ {-1}$ or ${0}$) since $\alpha Y _ {t-1}$ shifts the level, and use `Definition (28.2 linear regression BIC AIC and CV)` if computing AIC.

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1482-1493; manuscript p. 745.

**Note (references).** (1) Reinhart, Carmen M. and Kenneth S. Rogoff (2010): “Growth in a time of debt,” *American Economic Review: Papers and Proceedings*, 100, 573-578. · [DOI 10.1257/aer.100.2.573](https://doi.org/10.1257/aer.100.2.573)
