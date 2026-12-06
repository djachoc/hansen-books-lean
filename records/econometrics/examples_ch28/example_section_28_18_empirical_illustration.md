[Econometrics: records](../README.md) / [`examples_ch28`](README.md)

### Example (Section 28.18 Empirical Illustration)

**Depends on:** Definition (28.2 linear regression BIC AIC and CV), Definition (28.8 leave-one-out cross-validation criterion), Definition (28.14 Focused Information Criterion)

**Statement.**
We illustrate the model selection methods with an application. Take the CPS dataset and the subsample of Asian women which has $n=1149$ observations. Consider a log wage regression with primary interest on the return to experience measured as the percentage difference between expected wages between 0 and 30 years of experience. We consider and compare nine least squares regressions. All include an indicator for *married* and three indicators for the *region*. The estimated models range in complexity concerning the impact of education and experience.

Table 28.1: Estimates of Return to Experience among Asian Women
| &nbsp; | Model 1 | Model 2 | Model 3 | Model 4 | Model 5 | Model 6 | Model 7 | Model 8 | Model 9 |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Return | 13\% | 22\% | 20\% | 29\% | 40\% | 37\% | 33\% | 47\% | 45\% |
| s.e. | 7 | 8 | 7 | 11 | 11 | 11 | 17 | 18 | 17 |
| BIC | 956 | **907** | 924 | 964 | 913 | 931 | 977 | 925 | 943 |
| AIC | 915 | 861 | 858 | 914 | 858 | **855** | 916 | 860 | 857 |
| CV | 405 | 387 | 386 | 405 | 385 | **385** | 406 | 387 | 386 |
| FIC | 86 | 48 | 53 | 58 | **32** | 34 | 86 | 71 | 68 |
| Education | College | Spline | Dummy | College | Spline | Dummy | College | Spline | Dummy |
| Experience | 2 | 2 | 2 | 4 | 4 | 4 | 6 | 6 | 6 |


Terms for experience:

- Models 1-3 include include experience and its square.
- Models 4-6 include powers of experience up to power 4.
- Models 7-9 include powers of experience up to power 6.

Terms for education:

- Models 1, 4, and 7 include a single dummy variable *college* indicating that years of education is 16 or higher.
- Models 2, 5, and 8 include a linear spline in education with a single knot at education=9.
- Models 3, 6, and 9 include six dummy variables, for education equalling 12, 13, 14, 16, 18, and 20.

Table 28.1 reports key estimates from the nine models. Reported are the estimate of the return to experience as a percentage wage difference, its standard error (HC1), the BIC, AIC, CV, and $\mathrm{FIC}^{\ast}$, the latter treating the return to experience as the focus. What we can see is that the estimates vary meaningfully, ranging from 13\% to 47\%. Some of the estimates also have moderately large standard errors. (In most models the return to experience is "statistically significant", but by large standard errors we mean that it is difficult to pin down the precise value of the return to experience.) We can also see that the most important factors impacting the magnitude of the point estimate is going beyond the quadratic specification for experience, and going beyond the simplest specification for education. Another item to notice is that the standard errors are most affected by the number of experience terms.

The BIC picks a parsimonious model with the linear spline in education and a quadratic in experience. The AIC and CV select a less parsimonious model with the full dummy specification for education and a $4^{t h}$ order polynomial in experience. The FIC selects an intermediate model, with a linear spline in education and a $4^{t h}$ order polynomial in experience.

When selecting a model using information criteria it is useful to examine several criteria. In applications, decisions should be made by a combination of judgment as well as the formal criteria. In this case the cross-validation criterion selects model 6 which has the estimate 37\%, but near-similar values of the CV criterion are obtained by models 3 and 9 which have the estimates 20\% and 45\%. The FIC, which focuses on this specific coefficient, selects model 5 which has the point estimate 40\% which is similar to the CV-selected model. Overall based on this evidence the CV-selected model and its point estimate of 37\% seems an appropriate choice. However, the uncertainty reflected by the flatness of the CV criterion suggests that uncertainty remains in the choice of specification.

**Referenced equations:**

$$
    \mathrm{BIC}=n+n \log \left(2 \pi \widehat{\sigma}^{2}\right)+K \log (n) . \qquad (28.3)
$$

$$
    \mathrm{AIC}=n+n \log \left(2 \pi \widehat{\sigma}^{2}\right)+2 K . \qquad (28.4)
$$

$$
    \begin{aligned}
    \mathrm{FIC}^{\ast} & =n(\widetilde{\mu}-\widehat{\mu})^{2}+2 n \widehat{𝑽} _ {\widetilde{\mu}}  \qquad (28.19)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Counting the intercept, `married` (${1}$), `region` (${3}$), education (`College` $= 1$, `Spline` $= 2$, `Dummy` $= 6$), experience (${2}, 4, 6$), and $\sigma^{2}$ ($+1$), the parameter counts across Models ${1}\text{–}{9}$ are $K _ {m} = (8, 9, 13, 10, 11, 15, 12, 13, 17)$, matching $\mathrm{BIC} _ {m} - \mathrm{AIC} _ {m} = K _ {m}(\log(1149) - 2) \approx 5.0466\thinspace K _ {m}$ in Table 28.1 up to integer rounding. Note a structural subtlety in the `FIC` row: `Definition (28.14 Focused Information Criterion)` requires an encompassing full model that nests *all* candidate submodels, whereas Model 9 (`Dummy` education at ${\lbrace12, 13, 14, 16, 18, 20\rbrace}$) does not nest Models 2, 5, and 8 (`Spline` education with linear slope below and above ${9}$) when education varies below ${12}$, so rigorous FIC comparison embeds all nine specifications inside the union model combining the lower-education spline with upper education dummies and 6th-order experience (additionally, reporting HC1 standard errors in (28.20) departs from the information-equality Hausman assumption $\mathop{\mathrm{var}}\nolimits[\widehat{\mu} - \widetilde{\mu}] = \mathop{\mathrm{var}}\nolimits[\widehat{\mu}] - \mathop{\mathrm{var}}\nolimits[\widetilde{\mu}]$ of `Result (28.14 heuristic asymptotic motivation of FIC)` unless the heteroskedasticity-robust sandwich FIC of Claeskens and Hjort (2008, Chapter 6) is used).

**Note.** Compares nine log-wage specifications on the CPS subsample of Asian women ($n=1149$) using BIC, AIC, CV, and $\mathrm{FIC}^\ast$ with the 30-year return to experience as the focus parameter (Table 28.1). Section 28.18 Empirical Illustration. Source passage: Ch_28/Ch_28.md, lines 923-954; manuscript p. 894-895.

**Note (references).** (1) Claeskens, Gerda and Nils Lid Hjort (2008): *Model Selection and Model Averaging*, Cambridge University Press. · [DOI 10.1017/CBO9780511790485](https://doi.org/10.1017/CBO9780511790485)
