[Econometrics: records](../README.md) / [`examples_ch12`](README.md)

### Example (Section 12.6 College Proximity)

**Depends on:** Definition 12.1, Definition (12.5 included and excluded exogenous variables and identification order)

**Statement.**
In a influential paper David Card (1995) suggested if a potential student lives close to a college this reduces the cost of attendence and thereby raises the likelihood that the student will attend college. However, college proximity does not directly affect a student's skills or abilities so should not have a direct effect on his or her market wage. These considerations suggest that college proximity can be used as an instrument for education in a wage regression. We use the simplest model reported in Card's paper to illustrate the concepts of instrumental variables throughout the chapter.

Card used data from the National Longitudinal Survey of Young Men (NLSYM) for 1976. A baseline least squares wage regression for his data set is reported in the first column of Table 12.1. The dependent variable is the log of weekly earnings. The regressors are *education* (years of schooling), *experience* (years of work experience, calculated as *age* (years) less *education+6*), *experience*${}^{2}$/100, *Black*, *south* (an indicator for residence in the southern region of the U.S.), and *urban* (an indicator for residence in a standard metropolitan statistical area). We drop observations for which *wage* is missing. The remaining sample has 3,010 observations. His data is the file `Card1995` on the textbook website.

The point estimate obtained by least squares suggests an 7\% increase in earnings for each year of education.

Table 12.1: Instrumental Variable Wage Regressions
| &nbsp; | OLS | IV(a) | IV(b) | 2SLS(a) | 2SLS(b) | LIML |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| education | 0.074 <br> (0.004) | 0.132 <br> (0.049) | 0.133 <br> (0.051) | 0.161 <br> (0.040) | 0.160 <br> (0.041) | 0.164 <br> (0.042) |
| experience | 0.084 <br> (0.007) | 0.107 <br> (0.021) | 0.056 <br> (0.026) | 0.119 <br> (0.018) | 0.047 <br> (0.025) | 0.120 <br> (0.019) |
| experience ${ }^{2} / 100$ | -0.224 <br> (0.032) | -0.228 <br> (0.035) | -0.080 <br> (0.133) | -0.231 <br> (0.037) | -0.032 <br> (0.127) | -0.231 <br> (0.037) |
| Black | -0.190 <br> (0.017) | -0.131 <br> (0.051) | -0.103 <br> (0.075) | -0.102 <br> (0.044) | -0.064 <br> (0.061) | -0.099 <br> (0.045) |
| south | -0.125 <br> (0.015) | -0.105 <br> (0.023) | -0.098 <br> (0.0284) | -0.095 <br> (0.022) | -0.086 <br> (0.026) | -0.094 <br> (0.022) |
| urban | 0.161 <br> (0.015) | 0.131 <br> (0.030) | 0.108 <br> (0.049) | 0.116 <br> (0.026) | 0.083 <br> (0.041) | 0.115 <br> (0.027) |
| Sargan | &nbsp; | &nbsp; | &nbsp; | 0.82 | 0.52 | 0.82 |
| p-value | &nbsp; | &nbsp; | &nbsp; | 0.37 | 0.47 | 0.37 |


Notes:

1. IV(a) uses *college* as an instrument for *education*.
2. IV(b) uses *college*, *age*, and *age*${}^{2}$/100 as instruments for *education*, *experience*, and *experience*${}^{2}$/100.
3. 2SLS(a) uses *public* and *private* as instruments for *education*.
4. 2SLS(b) uses *public*, *private*, *age*, and *age*${}^{2}$ as instruments for *education*, *experience*, and *experience*${}^{2}$/100.
5. LIML uses *public* and *private* as instruments for *education*.

As discussed in the previous sections it is reasonable to view years of education as a choice made by an individual and thus is likely endogenous for the structural return to education. This means that least squares is an estimate of a linear projection but is inconsistent for coefficient of a structural equation representing the causal impact of years of education on expected wages. Labor economics predicts that ability, education, and wages will be positively correlated. This suggests that the population projection coefficient estimated by least squares will be higher than the structural parameter (and hence upwards biased). However, the sign of the bias is uncertain because there are multiple regressors and there are other potential sources of endogeneity.

To instrument for the endogeneity of education, Card suggested that a reasonable instrument is a dummy variable indicating if the individual grew up near a college. We will consider three measures:

| *college* | Grew up in same county as a 4-year college |
| :--- | :--- |
| *public* | Grew up in same county as a 4-year public college |
| *private* | Grew up in same county as a 4-year private college. |

**Note (addendum).** Mathematical completion: Three econometric mechanisms explain why OLS ($\widehat{\beta} _ {\mathrm{ols}} = 0.074$) lies *below* the IV/2SLS/LIML estimates (${0.132}\text{–}{0.164}$) in `Table 12.1` despite classical upward ability-bias intuition (`Card (1995, Section IV)`): (1) classical reporting error in schooling $S = S^{\ast} + u$ attenuates OLS downward (`Example (12.3 measurement error in the regressor)`); (2) in a multivariate regression controlling for Mincer potential experience $\mathit{exp} = \mathit{age} - \mathit{edu} - 6$ and $\mathit{exp}^{2}/100$, endogeneity of $\mathit{edu}$ enters all three schooling/experience variables simultaneously (`Definition (12.4 exogenous regressor and partitioned structural equation)`); and (3) under heterogeneous individual returns $\beta _ {i}$ (`Result (12.34 Wald identification of LATE)`), proximity-induced compliers—students from lower-income or liquidity-constrained households whose college attendance hinges on local availability—may have higher marginal returns to schooling than the population OLS variance-weighted average.

**Note.** Introduces David Card's (1995) NLSYM return-to-schooling dataset, college-proximity instruments, and Table 12.1 comparing OLS, IV, 2SLS, and LIML wage regressions. Section 12.6 Example: College Proximity. Source passage: Ch_12/Ch_12.md, lines 260-294; manuscript p. 337-338.

**Note (references).** (1) Card, David (1995): “Using geographic variation in college proximity to estimate the return to schooling,” in L. N. Christofides, E. K. Grant, and R. Swidinsky (editors) *Aspects of Labor Market Behavior: Essays in Honour of John Vanderkamp*, University of Toronto Press. · [Working-paper DOI 10.3386/w4483](https://doi.org/10.3386/w4483)
