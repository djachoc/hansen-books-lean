[Econometrics: records](../README.md) / [`examples_ch12`](README.md)

### Example (12.9 Card college proximity IV and reduced form estimates)

**Depends on:** Example (Section 12.6 College Proximity), Definition (12.7 linear reduced form and least squares estimators), Definition (12.9 instrumental variables and indirect least squares estimators)

**Statement.**
To illustrate IV regression we estimate the reduced form equations, treating education as endogenous and using college as an instrumental variable. The reduced form equations for $\log$ (wage) and education are reported in the first and second columns of Table 12.2.

Table 12.2: Reduced Form Regressions
| &nbsp; | log(wage) | education | education | experience | experience ${ }^{2}$ / 100 | education |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| experience | 0.053 <br> (0.007) | -0.410 <br> (0.032) | &nbsp; | &nbsp; | &nbsp; | -0.413 <br> (0.032) |
| experience ${ }^{2}$ /100 | -0.219 <br> (0.033) | 0.073 <br> (0.170) | &nbsp; | &nbsp; | &nbsp; | 0.093 <br> (0.171) |
| black | -0.264 <br> (0.018) | -1.006 <br> (0.088) | -1.468 <br> (0.115) | 1.468 <br> (0.115) | 0.282 <br> (0.026) | -1.006 <br> (0.088) |
| south | -0.143 <br> (0.017) | -0.291 <br> (0.078) | -0.460 <br> (0.103) | 0.460 <br> (0.103) | 0.112 <br> (0.022) | -0.267 <br> (0.079) |
| urban | 0.185 <br> (0.017) | 0.404 <br> (0.085) | 0.835 <br> (0.112) | -0.835 <br> (0.112) | -0.176 <br> (0.025) | 0.400 <br> (0.085) |
| college | 0.045 <br> (0.016) | 0.337 <br> (0.081) | 0.347 <br> (0.109) | -0.347 <br> (0.109) | -0.073 <br> (0.023) | &nbsp; |
| public | &nbsp; | &nbsp; | &nbsp; | &nbsp; | &nbsp; | 0.430 <br> (0.086) |
| private | &nbsp; | &nbsp; | &nbsp; | &nbsp; | &nbsp; | 0.123 <br> (0.101) |
| age | &nbsp; | &nbsp; | 1.061 <br> (0.296) | -0.061 <br> (0.296) | -0.555 <br> (0.065) | &nbsp; |
| $\mathrm{age}^{2} / 100$ | &nbsp; | &nbsp; | -1.876 <br> (0.516) | 1.876 <br> (0.516) | 1.313 <br> (0.116) | &nbsp; |
| $F$ | &nbsp; | 17.51 | 8.22 | 1581 | 1112 | 13.87 |


Of particular interest is the equation for the endogenous regressor education, and the coefficients for the excluded instruments - in this case college. The estimated coefficient equals 0.337 with a small standard error. This implies that growing up near a 4-year college increases average educational attainment by 0.3 years. This seems to be a reasonable magnitude.

Since the structural equation is just-identified with one right-hand-side endogenous variable the ILS/IV estimate for the education coefficient is the ratio of the coefficient estimates for the instrument college in the two equations, e.g. ${0.045} / 0.337=0.13$, implying a $13 {\char"25}$ return to each year of education. This is substantially greater than the 7\% least squares estimate from the first column of Table 12.1. The IV estimates of the full equation are reported in the second column of Table 12.1. One first reaction is surprise that the IV estimate is larger than the OLS estimate. The endogeneity of educational choice should lead to upward bias in the OLS estimator, which predicts that the IV estimate should have been smaller than the OLS estimator. An alternative explanation may be needed. One possibility is heterogeneous education effects (when the education coefficient $\beta$ is heterogenous across individuals). In Section 12.34 we show that in this context the IV estimator picks up this treatment effect for a subset of the population, and this may explain why IV estimation results in a larger estimated coefficient.

Card (1995) also points out that if education is endogenous then so is our measure of experience as it is calculated by subtracting education from age. He suggests that we can use the variables age and age ${ }^{2}$ as instruments for experience and experience ${ }^{2}$. The age variables are exogenous (not choice variables) yet highly correlated with experience and experience ${ }^{2}$. Notice that this approach treats experience ${ }^{2}$ as a variable separate from experience. Indeed, this is the correct approach.

Following this recommendation we now have three endogenous regressors and three instruments. We present the three reduced form equations for the three endogenous regressors in the third through
fifth columns of Table 12.2. It is interesting to compare the equations for education and experience. The two sets of coefficients are simply the sign change of the other with the exception of the coefficient on age. Indeed this must be the case because the three variables are linearly related. Does this cause a problem for 2SLS? Fortunately, no. The fact that the coefficient on age is not simply a sign change means that the equations are not linearly singular. Hence Assumption (12.22) is not violated.

The IV estimates using the three instruments *college*, *age*, and *age*${}^{2}$ for the endogenous regressors *education*, *experience*, and *experience*${}^{2}$ is presented in the third column of Table 12.1. The estimate of the returns to schooling is not affected by this change in the instrument set, but the estimated return to experience profile flattens (the quadratic effect diminishes).

The IV estimator may be calculated in Stata using the `ivregress 2sls` command.

**Referenced equations:**

$$
    \mathop{\mathrm{rank}}\nolimits(\bar{\Gamma})=k . \qquad (12.22)
$$

**Note (addendum).** Mathematical completion: Two exact linear-algebraic identities verify the numerical patterns in `Table 12.2`: (1) *Partitioned ILS/IV ratio in IV(a)*: By the FWL subvector formula (12.32) (`Result (12.8 rank condition and identification of structural parameters from reduced form)`), when $k _ {2} = \ell _ {2} = 1$, $\widehat{\beta} _ {\mathrm{iv},\mathit{edu}} = \widehat{\Gamma} _ {22}^{-1}\widehat{\lambda} _ {2} = \widehat{\lambda} _ {\mathit{college}}/\widehat{\Gamma} _ {\mathit{edu},\mathit{college}}$; using the unrounded `Card1995` estimates ($\widehat{\lambda} _ {\mathit{college}} \approx 0.04463$, $\widehat{\Gamma} _ {\mathit{edu},\mathit{college}} \approx 0.3373$) gives $0.04463/0.3373 \approx 0.1323$, matching `Table 12.1` Column 2 (${0.132}$, whereas dividing the 3-decimal rounded entries ${0.045}/0.337$ gives ${0.1335}$). (2) *Exact sign-reversal and full rank in Columns 3–4 (IV(b))*: Because potential experience is constructed deterministically as $\mathit{exp} _ {i} = \mathit{age} _ {i} - \mathit{edu} _ {i} - 6$ and the 7-variable instrument vector $Z = (1, \mathit{black}, \mathit{south}, \mathit{urban}, \mathit{college}, \mathit{age}, \mathit{age}^{2}/100)^{\prime}$ includes both ${1}$ and $\mathit{age}$ in $\mathop{\mathrm{col}}\nolimits(𝒁)$, linearity of OLS projection $\widehat{\Gamma} = (𝒁^{\prime}𝒁)^{-1}𝒁^{\prime}𝒀 _ {2}$ forces $\widehat{\Gamma} _ {\mathit{exp}} = e _ {\mathit{age}} - \widehat{\Gamma} _ {\mathit{edu}} - 6e _ {1}$ *identically* in every sample! This explains why every non-constant, non-age slope in Column 4 equals the exact negative of Column 3 (${1.468} = -(-1.468)$, $-0.347 = -0.347$, ${1.876} = -(-1.876){}$) while the `age` coefficient satisfies $-0.061 = 1 - 1.061$! Crucially, because `age` belongs to the *excluded* instrument block $Z _ {2} = (\mathit{college}, \mathit{age}, \mathit{age}^{2}/100)^{\prime}$ rather than $Z _ {1}$, the ${3 \times 3}$ submatrix $\widehat{\Gamma} _ {22}$ satisfies $\widehat{\Gamma} _ {22,\mathit{edu}} + \widehat{\Gamma} _ {22,\mathit{exp}} = (0, 1, 0)^{\prime} \neq 0$, so $\det(\widehat{\Gamma} _ {22}) \neq 0$ and $\mathop{\mathrm{rank}}\nolimits(\widehat{\bar{\Gamma}}) = 6$ in (12.22) holds without singularity (note that in Stata `Section 12.42`, the `perfect` option is required on `ivregress 2sls` because $\mathit{edu} + \mathit{exp} - \mathit{age} + 6 \equiv 0$ creates an exact linear combination between endogenous regressors and excluded instruments, which Stata flags by default even though $\mathop{\mathrm{rank}}\nolimits(𝒁^{\prime}𝑿) = k$ holds!).

**Note.** Reports Table 12.2 reduced-form regressions for Card (1995), illustrates ILS/IV division ${0.045}/0.337 = 0.132$, and verifies the exact linear dependency between education and experience reduced forms when age is used as an instrument. Section 12.9 Instrumental Variables Estimator. Source passage: Ch_12/Ch_12.md, lines 504-533; manuscript p. 341-343.

**Note (references).** (1) Card, David (1995): “Using geographic variation in college proximity to estimate the return to schooling,” in L. N. Christofides, E. K. Grant, and R. Swidinsky (editors) *Aspects of Labor Market Behavior: Essays in Honour of John Vanderkamp*, University of Toronto Press. · [Working-paper DOI 10.3386/w4483](https://doi.org/10.3386/w4483)
