[Econometrics: records](../README.md) / [`examples_ch23`](README.md)

### Example (23.3 NLLS estimation of Box-Cox CES and regression kink models)

**Depends on:** Example (23.1 Box-Cox regression of risk on mortality), Example (23.1 CES electricity production), Example (23.1 Reinhart-Rogoff regression kink), Definition (23.3 nonlinear least squares estimator), Definition (23.3 nested minimization and concentrated criterion)

**Statement.**
*[Figure 23.2: image not reproduced; see manuscript p. 775.]*
Figure 23.2: Average of Squared Errors Functions

We illustrate with two of our examples.

Figure 23.2(a) displays the concentrated average of squared errors $S _ {n}^{\ast}(\lambda)$ for the Box-Cox regression model applied to (23.2), displayed as a function of the Box-Cox parameter $\lambda$. You can see that $S _ {n}^{\ast}(\lambda)$ is neither quadratic nor globally convex, but has a well-defined minimum at $\widehat{\lambda}=-0.77$. This is a parameter value which produces a regression model considerably more curved than the logarithm specification used by Acemoglou et. al.

Figure 23.2(b) displays the average of squared errors for the CES production function application, displayed as a function of $(\rho, \alpha)$ with the other parameters set at the minimizer. You can see that the minimum is obtained at $(\widehat{\rho}, \widehat{\alpha})=(.36, .39)$. We have displayed the function $S _ {n}(\rho, \alpha)$ by its contour surfaces. A quadratic function has elliptical contour surfaces. You can see that the function appears to be close to quadratic near the minimum but becomes increasingly non-quadratic away from the minimum.

The parameter estimates and standard errors for the three models are presented in Table 23.1. Standard error calculation will be discussed in Section 23.5. The standard errors for the Box-Cox and Regression Kink models were calculated using the heteroskedasticity-robust formula, and those for the CES production function were calculated by the cluster-robust formula, clustering by country.

Take the Box-Cox regression. The estimate $\widehat{\lambda}=-0.77$ shows that the estimated relationship between *risk* and *mortality* has stronger curvature than the logarithm function, and the estimate $\widehat{\beta} _ {1}=-17$ is negative as predicted. The large standard error for $\widehat{\beta} _ {1}$, however, indicates that the slope coefficient is not precisely estimated.

Take the CES production function. The estimate $\widehat{\rho}=0.36$ is positive, indicating that clean and dirty technologies are substitutes. The implied elasticity of substitution $\sigma=1 /(1-\rho)$ is $\widehat{\sigma}=1.57$. The estimated elasticity of scale $\widehat{\nu}=1.05$ is slightly above one, consistent with increasing returns to scale. The share parameter for clean technology $\widehat{\alpha}=0.39$ is somewhat less than one-half, indicating that dirty technology is the dominating input.

Table 23.1: NLLS Estimates of Example Models
| &nbsp; | Parameter | Estimate | Standard Error |
| :--- | :--- | :--- | :--- |
| Box-Cox Regression | $\beta _ {0}$ | 27.5 | 12.4 |
| &nbsp; | $\beta _ {1}$ | -17.0 | 15.3 |
| &nbsp; | $\lambda$ | -0.77 | 0.28 |
| CES Production Function | $\rho$ | 0.36 | 0.29 |
| &nbsp; | $\nu$ | 1.05 | 0.03 |
| &nbsp; | $\alpha$ | 0.39 | 0.06 |
| &nbsp; | $\beta$ | 1.66 | 0.31 |
| &nbsp; | $\sigma$ | 1.57 | 0.46 |
| Regression Kink Regression | $\beta _ {1}$ | 0.033 | 0.026 |
| &nbsp; | $\beta _ {2}$ | -0.067 | 0.046 |
| &nbsp; | $\beta _ {3}$ | 0.28 | 0.09 |
| &nbsp; | $\beta _ {4}$ | 3.78 | 0.68 |
| &nbsp; | $c$ | 43.9 | 11.8 |

Take the regression kink function. The estimated slope of GDP growth for low debt levels $\widehat{\beta} _ {1}=0.03$ is positive, and the estimated slope for high debt levels $\widehat{\beta} _ {2}=-0.07$ is negative. This is consistent with the Reinhart-Rogoff hypothesis that high debt levels lead to a slowdown in economic growth. The estimated kink point is $\widehat{c}=44 {\char"25}$ which is considerably lower than the postulated 90\% kink point suggested by Reinhart-Rogoff based on their informal analysis.

Interpreting conventional t-ratios and p-values in nonlinear models should be done thoughtfully. This is a context where the annoying empirical custom of appending asterisks to all "significant" coefficient estimates is particularly inappropriate. Take, for example, the CES estimates in Table 23.1. The "t-ratio" for $\nu$ is for the test of the hypothesis that $\nu=0$, which is a meaningless hypothesis. Similarly the t-ratio for $\alpha$ is for an uninteresting hypothesis. It does not make sense to append asterisks to these estimates and describe them as "significant" as there is no reason to take 0 as an interesting value for the parameter. Similarly in the Box-Cox regression there is no reason to take $\lambda=0$ as an important hypothesis. In the Regression Kink model the hypothesis $c=0$ is generally meaningless and could easily lie outside the parameter space.

**Referenced equations:**

$$
    \mathit{risk}=\beta _ {0}+\beta _ {1} \mathit{mortality}^{(\lambda)}+e . \qquad (23.2)
$$

**Note (addendum).** Mathematical completion: Checking the implied elasticity of substitution $\sigma = g(\rho) := (1 - \rho)^{-1}$ in Table 23.1 reveals a delta-method standard-error slip: at $\widehat{\rho} = 0.36$ ($\mathop{\mathrm{se}}\nolimits(\widehat{\rho}) = 0.29$), $g(\widehat{\rho}) \approx 1.57$ (matching unrounded $\widehat{\rho} \approx 0.363$), and since $g'(\rho) = (1 - \rho)^{-2} = \sigma^{2}$, the Delta Method (`Theorem 6.8`) gives $\mathop{\mathrm{se}}\nolimits(\widehat{\sigma}) = \vert g'(\widehat{\rho})\vert\mathop{\mathrm{se}}\nolimits(\widehat{\rho}) = (1 - \widehat{\rho})^{-2}\mathop{\mathrm{se}}\nolimits(\widehat{\rho}) = \widehat{\sigma}^{2}\mathop{\mathrm{se}}\nolimits(\widehat{\rho}) \approx (1.57)^{2}(0.29) \approx 0.71$ (lying in $[0.69, 0.73]$ for any unrounded inputs rounding to ${0.36}$, ${1.57}$, and ${0.29}$); the printed standard error ${0.46}$ instead equals $(1 - \widehat{\rho})^{-1}\mathop{\mathrm{se}}\nolimits(\widehat{\rho}) = \widehat{\sigma}\mathop{\mathrm{se}}\nolimits(\widehat{\rho}) \approx (1.57)(0.29) = 0.455 \approx 0.46$, omitting the square on $(1 - \widehat{\rho})^{-1}$ in $g'(\widehat{\rho})$. Also, the economically meaningful Wald $t$-ratios in Table 23.1 center at benchmark nonzero values rather than ${0}$: in CES, constant returns $ℍ _ {0}: \nu = 1$ gives $t = (1.05 - 1)/0.03 = 1.67$ and Cobb–Douglas $ℍ _ {0}: \rho = 0$ ($\sigma = 1$) gives $t = 0.36/0.29 = 1.24$; in Box–Cox, testing Acemoglu–Johnson–Robinson's log specification $ℍ _ {0}: \lambda = 0$ gives $t = -0.77/0.28 = -2.75$ while linearity $ℍ _ {0}: \lambda = 1$ gives $t = (-0.77 - 1)/0.28 = -6.32$; and in Regression Kink, $\mathop{\mathrm{se}}\nolimits(\widehat{c}) = 11.8$ is valid only when $\beta _ {1} \ne \beta _ {2}$, whereas testing no kink $ℍ _ {0}: \beta _ {1} = \beta _ {2}$ leaves $c$ unidentified under $ℍ _ {0}$ (Section 23.8; Hansen (2017)).

**Note.** Section 23.3 Estimation. Source passage: Ch_23/Ch_23.md, lines 116-150; manuscript p. 775-776.

**Note (references).** (1) Hansen, Bruce E. (2017): “Regression kink with an unknown threshold,” *Journal of Business and Economic Statistics*, 35, 228-240. · [DOI 10.1080/07350015.2015.1073595](https://doi.org/10.1080/07350015.2015.1073595)
