[Econometrics: records](../README.md) / [`exercises_ch19`](README.md)

### Exercise 19.10

**Depends on:** Definition (19.3 Nadaraya-Watson estimator), Definition (19.4 local linear estimator), Definition (19.16 variance estimators and standard errors for kernel regression), Definition (19.17 pointwise confidence intervals)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 19.10** The `RR2010` dataset is from Reinhart and Rogoff (2010). It contains observations on annual U.S. GDP growth rates, inflation rates, and the debt/gdp ratio for the long time span 1791-2009. The paper made the strong claim that gdp growth slows as debt/gdp increases and in particular that this relationship is nonlinear with debt negatively affecting growth for debt ratios exceeding 90\%. Their full dataset includes 44 countries. Our extract only includes the United States.

(a) Use Nadaraya-Watson to estimate the regression of gdp growth on the debt ratio. Plot with $95 {\char"25}$ confidence intervals.
(b) Repeat using the Local Linear estimator.
(c) Do you see evidence of nonlinearity and/or a change in the relationship at $90 {\char"25}$ ?
(d) Now estimate a regression of gdp growth on the inflation rate. Comment on what you find.

**Note.** Section 19.27 Exercises. Source passage: Ch_19/Ch_19.md, lines 1234-1239; manuscript p. 705.

**Note (references).** (1) Reinhart, Carmen M. and Kenneth S. Rogoff (2010): “Growth in a time of debt,” *American Economic Review: Papers and Proceedings*, 100, 573-578. · [DOI 10.1257/aer.100.2.573](https://doi.org/10.1257/aer.100.2.573)
