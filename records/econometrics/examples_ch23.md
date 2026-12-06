<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — examples_ch23.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 7 entries (7 Example); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Example (23.1 Box-Cox regression of risk on mortality)

**Depends on:** Definition (23.1 Box-Cox regression model)

**Statement.**
To illustrate we revisit the reduced form regression (12.87) of *risk* on $\log(\mathit{mortality})$ from Acemoglu, Johnson, and Robinson (2001). A reasonable question is why the authors specified the equation as a regression on $\log(\mathit{mortality})$ rather than on *mortality*. The Box-Cox regression model allows both as special cases, and equals

$$
    \mathit{risk}=\beta _ {0}+\beta _ {1} \mathit{mortality}^{(\lambda)}+e . \qquad (23.2)
$$

**Referenced equations:**

$$
    \mathit{risk}=\underset{(0.13)}{-0.61} \nobreakspace\log (\mathit{mortality})+\widehat{u} . \qquad (12.87)
$$

**Note (addendum).** Mathematical completion: Requires $\mathit{mortality} \gt 0$ a.s. Note how $\lambda$ reparameterizes the intercept and slope scale relative to linear and log regressions: at $\lambda = 0$, $\mathit{mortality}^{(0)} = \log(\mathit{mortality})$ gives $\beta _ {0} + \beta _ {1}\log(\mathit{mortality})$ directly (whereas (12.87) reports the demeaned slope without the intercept), while at $\lambda = 1$, $\mathit{mortality}^{(1)} = \mathit{mortality} - 1$ gives $(\beta _ {0} - \beta _ {1}) + \beta _ {1}\thinspace\mathit{mortality}$, shifting the intercept by $-\beta _ {1}$. More generally, for ${\lambda \ne 0}$, $\beta _ {0} + \beta _ {1}\mathit{mortality}^{(\lambda)} = (\beta _ {0} - \beta _ {1}/\lambda) + (\beta _ {1}/\lambda)\thinspace\mathit{mortality}^{\lambda}$: when ${\lambda \lt 0}$ and $\mathit{mortality} \gg 1$, $\mathit{mortality}^{\lambda}$ is small so $\mathit{mortality}^{(\lambda)} \approx -1/\lambda$ has low variance and is strongly collinear with the intercept, inflating the separate standard errors of $\widehat{\beta} _ {0}$ and $\widehat{\beta} _ {1}$ even when the marginal effect $\frac{\partial}{\partial x}m(x, \theta) = \beta _ {1}x^{\lambda - 1}$ is well determined.

**Note.** Section 23.1 Introduction. Source passage: Ch_23/Ch_23.md, lines 36-40; manuscript p. 772.

**Note (references).** (1) Acemoglu, Daron, Simon Johnson, James A. Robinson (2001): “The Colonial Origins of Comparative Development: An Empirical Investigation,” *American Economic Review*, 91, 1369-1401. · [DOI 10.1257/aer.91.5.1369](https://doi.org/10.1257/aer.91.5.1369)

---

### Example (23.1 CES electricity production)

**Depends on:** Definition (23.1 CES production function regression model)

**Statement.**
We illustrate CES production function estimation with a modification of Papageorgiou, Saam, and Schulte (2017). These authors estimate a CES production function for electricity production where $X _ {1}$ is generation capacity using "clean" technology and $X _ {2}$ is generation capacity using "dirty" technology. They estimate the model using a panel of 26 countries for the years 1995 to 2009. Their goal was to measure the elasticity of substitution between clean and dirty electrical generation. The data file `PPS2017` is an extract of the authors' dataset.

**Note (printed slip).** The passage prints the data file name as `PPS2017`; the dataset for Papageorgiou, Saam, and Schulte (2017) is `PSS2017` (as in Exercise 23.8).

**Note (addendum).** Mathematical completion: Estimating the log-CES regression (23.3) on the country-year panel ($N = 26$ countries, $T = 15$ years) requires strictly positive output and both clean and dirty capacities ($Y _ {it} \gt 0$, $X _ {1,it} \gt 0$, $X _ {2,it} \gt 0$) whenever ${\rho \le 0}$ is admissible in the search space (whereas for ${\rho \gt 0}$, $\alpha X _ {1,it}^{\rho} + (1 - \alpha)X _ {2,it}^{\rho} \gt 0$ remains well-defined even if $X _ {1,i t} = 0$). Moreover, pooled NLLS consistency requires $𝔼[e _ {it} \mid X _ {1,it}, X _ {2,it}] = 0$ (ruling out unobserved country productivity effects correlated with clean/dirty capacity mixes unless eliminated via `Definition (23.6 nonlinear panel models and transformations)`), and country-clustered standard errors rely on $N \to \infty$ asymptotics that can slightly under-cover at $N = 26$.

**Note.** Section 23.1 Introduction. Source passage: Ch_23/Ch_23.md, lines 61-61; manuscript p. 773.

**Note (references).** (1) Papageorgiou, Chris, Marianne Saam, and Patrick Schulte (2017): “Substitution between clean and dirty energy inputs: A macroeconomic perspective,” *The Review of Economics and Statistics*, 99, 281-290. · [DOI 10.1162/rest_a_00592](https://doi.org/10.1162/rest_a_00592)

---

### Example (23.1 Reinhart-Rogoff regression kink)

**Depends on:** Definition (23.1 regression kink model)

**Statement.**
We illustrate the regression kink model with an application from B. E. Hansen (2017) which is a formalization of Reinhart and Rogoff (2010). The data are a time-series of annual observations on U.S. real GDP growth $Y _ {t}$ and the ratio of federal debt to GDP $X _ {t}$ for the years 1791-2009. Reinhart-Rogoff were interested in the hypothesis that the growth rate of GDP slows when the level of debt exceeds a threshold. To illustrate, Figure 23.1(b) displays the regression kink function. The kink $c=44$ is marked by the square. You can see that the function is upward sloped for $X\lt c$ and downward sloped for $X\gt c$.

**Note (addendum).** Mathematical completion: Under the signed convention $(a) _ {-} = \min(a, 0)$ and $(a) _ {+} = \max(a, 0)$ in (23.4), holding $Y _ {t-1}$ fixed gives piecewise-linear CEF $\beta _ {4} + \beta _ {3}Y _ {t-1} + \beta _ {1}(X _ {t-1} - c)$ for $X _ {t-1} \lt c$ (upward sloped when $\beta _ {1} \gt 0$) and $\beta _ {4} + \beta _ {3}Y _ {t-1} + \beta _ {2}(X _ {t-1} - c)$ for $X _ {t-1} \gt c$ (downward sloped when $\beta _ {2} \lt 0$), meeting continuously at $X _ {t-1} = c$. Because $(Y _ {t}, X _ {t})$ is a single annual macroeconomic time series ($t = 1791, \dots, 2009$, $n = 218$ effective lagged observations) containing the lagged dependent variable $Y _ {t-1}$, asymptotic validity of NLLS and heteroskedasticity-robust standard errors requires stationarity/ergodicity ($\vert\beta _ {3}\vert \lt 1$), martingale-difference errors $𝔼[e _ {t} \mid ℱ _ {t-1}] = 0$ ($ℱ _ {t-1} := \sigma(Y _ {s}, X _ {s} : s \le t - 1){}$), and a true kink $\beta _ {1} \ne \beta _ {2}$ at an interior debt ratio $c _ {0}$ where $X _ {t-1}$ has positive continuous density (Hansen (2017)).

**Note.** Section 23.1 Introduction. Source passage: Ch_23/Ch_23.md, lines 71-71; manuscript p. 773.

**Note (references).** (1) Hansen, Bruce E. (2017): “Regression kink with an unknown threshold,” *Journal of Business and Economic Statistics*, 35, 228-240. · [DOI 10.1080/07350015.2015.1073595](https://doi.org/10.1080/07350015.2015.1073595) (2) Reinhart, Carmen M. and Kenneth S. Rogoff (2010): “Growth in a time of debt,” *American Economic Review: Papers and Proceedings*, 100, 573-578. · [DOI 10.1257/aer.100.2.573](https://doi.org/10.1257/aer.100.2.573)

---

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

---

### Example (23.5 Box-Cox linearized regressor)

**Depends on:** Definition (23.1 Box-Cox regression model), Definition (23.5 estimated linearized regressor)

**Statement.**
Take, for example, the Box-Cox regression model for which $m\left(x, \beta _ {0}, \beta _ {1}, \lambda\right)=\beta _ {0}+\beta _ {1} x^{(\lambda)}$. We calculate that for ${\lambda \neq 0}$

$$
    m _ {\theta}\left(x, \beta _ {0}, \beta _ {1}, \lambda\right)=\left(\begin{array}{c}
    \frac{\partial}{\partial \beta _ {0}}\left(\beta _ {0}+\beta _ {1} x^{(\lambda)}\right) \cr
    \frac{\partial}{\partial \beta _ {1}}\left(\beta _ {0}+\beta _ {1} x^{(\lambda)}\right) \cr
    \frac{\partial}{\partial \beta _ {\lambda}}\left(\beta _ {0}+\beta _ {1} x _ {i}^{(\lambda)}\right)
    \end{array}\right)=\left(\begin{array}{c}
    1 \cr
    x^{(\lambda)} \cr
    \frac{x^{\lambda} \log (x)-x^{(\lambda)}}{\lambda}
    \end{array}\right) .
$$

For $\lambda=0$ the third entry is $\log ^{2}(x) / 2$. The estimate is obtained by replacing $\lambda$ with the estimator $\widehat{\lambda}$. Hence for $\widehat{\lambda} \neq 0$

$$
    \widehat{m} _ {\theta i}=\left(\begin{array}{c}
    1 \cr
    x^{(\widehat{\lambda})} \cr
    \frac{1-x^{\widehat{\lambda}}+\lambda x^{\widehat{\lambda}} \log (x)}{\widehat{\lambda}^{2}}
    \end{array}\right) .
$$

**Note (printed slip).** In the display for $m _ {\theta}(x, \beta _ {0}, \beta _ {1}, \lambda)$, the third component prints $\frac{\partial}{\partial \beta _ {\lambda}}(\beta _ {0}+\beta _ {1} x _ {i}^{(\lambda)}) = \frac{x^{\lambda} \log(x)-x^{(\lambda)}}{\lambda}$ and the text below gives $\log^{2}(x)/2$ at $\lambda=0$; read $\frac{\partial}{\partial \lambda}(\beta _ {0}+\beta _ {1} x^{(\lambda)}) = \beta _ {1}\frac{x^{\lambda} \log(x)-x^{(\lambda)}}{\lambda}$ for ${\lambda \neq 0}$ and $\beta _ {1}\log^{2}(x)/2$ for $\lambda = 0$.

**Note (printed slip).** In the display for $\widehat{m} _ {\theta i}$, the right-hand side prints $x^{(\widehat{\lambda})}$ and $\frac{1-x^{\widehat{\lambda}}+\lambda x^{\widehat{\lambda}} \log(x)}{\widehat{\lambda}^{2}}$; read $X _ {i}$ in place of $x$, $\widehat{\lambda}$ in place of the unhatted $\lambda$ in the numerator, and multiply the third entry by $\widehat{\beta} _ {1}$.

**Note (addendum).** Mathematical completion: Supplying the omitted calculus steps (with the missing $\beta _ {1}$ and $\widehat{\beta} _ {1}$ factors and $\widehat{\lambda}$ typo restored per the printed-slip notes), for $x \gt 0$ and ${\lambda \ne 0}$, differentiating $x^{(\lambda)} = \lambda^{-1}(e^{\lambda\log x} - 1)$ by the quotient rule gives $\frac{\partial}{\partial\lambda}x^{(\lambda)} = \frac{\lambda x^{\lambda}\log x - (x^{\lambda} - 1)}{\lambda^{2}} = \frac{x^{\lambda}\log x - x^{(\lambda)}}{\lambda} = \frac{1 - x^{\lambda} + \lambda x^{\lambda}\log x}{\lambda^{2}}$, confirming that the two rational expressions in the first and second displays are algebraically identical at $(x, \lambda) = (X _ {i}, \widehat{\lambda})$. Furthermore, substituting $e^{u} = \sum _ {m=0}^{\infty}\frac{u^{m}}{m!}$ with $u = \lambda\log x$ into $\frac{1 - e^{u} + ue^{u}}{u^{2}} = \sum _ {m=2}^{\infty}\frac{m - 1}{m!}u^{m-2}$ yields $\frac{\partial}{\partial\lambda}x^{(\lambda)} = (\log x)^{2}\sum _ {m=2}^{\infty}\frac{m - 1}{m!}(\lambda\log x)^{m-2}$ for all $\lambda \in ℝ$, proving both $\frac{\partial}{\partial\lambda}x^{(\lambda)}\big\vert _ {\lambda=0} = \frac{1}{2}(\log x)^{2}$ and $C^{\infty}$ continuity across $\lambda = 0$ (and providing a cancellation-free formula when $\vert\widehat{\lambda}\log X _ {i}\vert$ is near machine root-precision, where $1 - X _ {i}^{\widehat{\lambda}} + \widehat{\lambda}X _ {i}^{\widehat{\lambda}}\log X _ {i}$ suffers $O(u/\widehat{\lambda}^{2})$ subtractive roundoff).

**Note.** Section 23.5 Covariance Matrix Estimation. Source passage: Ch_23/Ch_23.md, lines 201-223; manuscript p. 778.

---

### Example (23.7 Card-Mas-Rothstein tipping point threshold regression)

**Depends on:** Definition (23.3 nonlinear least squares estimator), Definition (23.3 nested minimization and concentrated criterion), Definition (23.7 threshold regression model), Definition (23.7 asymptotic confidence interval for threshold), Result (23.7 asymptotic distribution of threshold F statistic)

**Statement.**
To illustrate threshold regression we review an influential paper by Card, Mas and Rothstein (2008). They were interested in the process of racial segregation in U.S. cities. A common hypothesis concerning the behavior of white Americans is that they are only comfortable living in a neighborhood if it has a small percentage of minority residents. A simple model of this behavior (explored in their paper) predicts that this preference leads to an unstable mixed-race equilibrium in the fraction of minorities. They call this equilibrium the **tipping point**. If the minority fraction exceeds this tipping point the outcome will change discontinuously. The economic mechanism is that if minorities move into a neighborhood at a roughly continuous rate, when the tipping point is reached there will be a surge in exits by white residents who elect to move due to their discomfort. This predicts a threshold regression with a discontinuity at the tipping point. The data file `CMR2008` is an abridged version of the authors' dataset.

*[Figure 23.3: image not reproduced; see manuscript p. 781.]*
Figure 23.3: Threshold Regression - Card-Mas-Rothstein (2008) Model

The authors use a specification similar to the following

$$
    \begin{aligned}
    \Delta W _ {c i t} & =\delta _ {0} \mathbb{1}\left\lbrace M _ {c i t-1} \geq \gamma\right\rbrace+\delta _ {1}\left(M _ {c i t-1}-\gamma\right) \mathbb{1}\left\lbrace M _ {c i t-1} \geq \gamma\right\rbrace \cr
    & +\beta _ {1} M _ {c i t-1}+\beta _ {2} M _ {c i t-1}^{2}+\theta^{\prime} X _ {c i t-1}+\alpha+u _ {c}+e _ {c i t} \qquad (23.9)
    \end{aligned}
$$

where $c$ is the city $(\mathrm{MSA})^{2}, i$ is a census tract within the city, $t$ is the time period (decade), $\Delta W _ {c i t}$ is the white population percentage change in the tract over the decade, $M _ {c i t}$ is the fraction of minorties in the tract, $u _ {c}$ is a fixed effect for the city, and $X _ {c i t}$ are tract-level regression controls. The sample is based on Census data which is collected at ten-year intervals. They estimate models for three decades; we focus on 1970-1980. Thus $\Delta W _ {c i t}$ is the change in white population over the period 1970-1980 and the remaining variables are for 1970. The controls used in the regression are the unemployment rate, the log mean family income, housing vacancy rate, renter share, fraction of homes in single-unit buildings, and fraction of workers who commute by public transport. This model has $n=35,656$ observations and $N=104$ cities. This specification allows the relationship between $\Delta W$ and $M$ to be nonlinear (a quadratic) with a discontinuous shift in the intercept and slope at the threshold. The authors' major prediction is that $\delta _ {0}$ should be large and negative. The threshold parameter $\gamma$ is the minority fraction which triggers discontinuous white outward migration.

As the threshold regression model is an explicit nonlinear regression, the appropriate estimation method is NLLS. Since the model is linear in all coefficients except for $\gamma$, the best computational technique is concentrated least squares. For each $\gamma$ the model is linear and the coefficients can be estimated by least squares. This produces a concentrated average of squared errors $S _ {n}^{\ast}(\gamma)$ which can be minimized to find the NLLS estimator $\widehat{\gamma}$. To illustrate, the concentrated least squares criterion for the Card-Mas-Rothstein dataset ${ }^{3}$ is displayed in Figure 23.3(a). As you can see, the criterion $S _ {n}^{\ast}(\gamma)$ is highly non-smooth. This is typical in threshold applications. Consequently, the criterion needs to be minimized by grid search. The criterion is a step function with a step at each observation. A full search would calculate $S _ {n}^{\ast}(\gamma)$ for $\gamma$ equalling each value of $M _ {c i t-1}$ in the sample. A simplification (which we employ) is to calculate the criterion at a smaller number of gridpoints. In our illustration we use 100 gridpoints equally-spaced between the 0.1 and 0.9 quantiles ${ }^{4}$ of $M _ {c i t-1}$. (These quantiles are the boundaries of the displayed graph.) What you can see is that the criterion is generally lower for values of $\gamma$ between 0.05 and 0.25, and especially lower for values of $\gamma$ near 0.2. The minimum is obtained at $\widehat{\gamma}=0.198$. This is the NLLS estimator. In the context of the application this means that the point estimate of the tipping point is 20\%, which means that when the neighborhood minority fraction exceeds 20\% white households discontinuously change their behavior. The remaining NLLS estimates are obtained by least squares regression (23.9) setting $\gamma=\widehat{\gamma}$.

Our estimates are reported in Table 23.2. Following Card, Mas, and Rothstein (2008) the standard errors are clustered ${ }^{5}$ by city (MSA). Examining Table 23.2 we can see that the estimates suggest that neighborhood declines in the white population were increasing in the minority fraction, with a sharp and accelerating decline above the tipping point of 20\%. The estimated discontinuity is -11.6\%. This is nearly identical to the estimate obtained by Card, Mas and Rothstein (2008) using an *ad hoc* estimation method.

The white population was also decreasing in response to the unemployment rate, the renter share, and the use of public transportation, but increasing in response to the vacancy rate. Another interesting observation is that despite the fact that the sample has a very large $(35,656)$ number of observations the standard errors for the parameter estimates are rather large indicating considerable imprecision. This is mostly due to the clustered covariance matrix calculation as there are only $N=104$ clusters.

Table 23.2: Threshold Estimates: Card-Mas-Rothstein (2008) Model
| Variable | Estimate | Standard Error |
| :--- | :--- | :--- |
| Intercept Change | -11.6 | 3.7 |
| Slope Change | -74.1 | 42.6 |
| Minority Fraction | -54.4 | 28.8 |
| Minority Fraction ${ }^{2}$ | 142.3 | 23.9 |
| Unemployment Rate | -81.1 | 38.8 |
| log(Mean Family Income) | 3.4 | 3.6 |
| Housing Vacancy Rate | 324.9 | 40.2 |
| Renter Share | -62.7 | 13.6 |
| Fraction Single-Unit | -4.8 | 9.5 |
| Fraction Public Transport | -91.6 | 24.5 |
| Intercept | 14.8 | na |
| MSA Fixed Effects | yes | &nbsp; |
| Threshold | 0.198 | &nbsp; |
| 99\% Confidence Interval | [0.198, 0.209] | &nbsp; |
| $N=$ Number of MSAs | 104 | &nbsp; |
| $n=$ Number of observations | 35,656 | &nbsp; |

In our example $C _ {0.99}=[0.198,0.209]$. This is a narrow confidence interval. However, this interval does not take into account clustered dependence. Based on Hansen's theory we can expect that under cluster dependence the asymptotic distribution $\xi$ needs to be re-scaled. This will result in replacing $1+c _ {1-\alpha} / n$ in the above formula with $1+\rho c _ {1-\alpha} / n$ for some adjustment factor $\rho$. This will widen the confidence interval. Based on the shape of Figure 23.3(a) the adjusted confidence interval may not be too wide. However this is a conjecture as the theory has not been worked out so we cannot estimate the adjustment factor $\rho$.

Given the coefficient estimates the regression function can be plotted along with confidence intervals calculated conventionally. In Figure 23.3(b) we plot the estimated regression function with 95\% asymptotic confidence intervals calculated based on the covariance matrix for the estimates $\left(\widehat{\beta} _ {1}, \widehat{\beta} _ {2}, \widehat{\delta} _ {1}, \widehat{\delta} _ {2}\right)$. The estimate $\widehat{\theta}$ does not contribute if the regression function is evaluated at mean values. We ignore estimation of the intercept $\widehat{\alpha}$ as its variance is not identified under clustering dependence and we are primarily interest in the magnitude of relative comparisons. What we see in Figure 23.3(b) is that the regression function is generally downward sloped, indicating that the change in the white population is generally decreasing as the minority fraction increases, as expected. The tipping effect is visually strong. When the fraction minority crosses the tipping point there are sharp decreases in both the level and the slope of the regression function. The level of the estimated regression function also indicates that the expected change in the white population switches from positive to negative at the tipping point, consistent with the segregation hypothesis. It is instructive to observe that the confidence bands are quite wide despite the large sample. This is largely due to the decision to use a clustered covariance matrix estimator. Consequently there is considerable uncertainty in the location of the regression function. The confidence bands are widest at the estimated tipping point.

The empirical results presented in this section are distinct from, yet similar to, those reported in Card, Mas, and Rothstein (2008). This is an influential paper as it used the rigor of an economic model to give insight about segregation behavior, and used a rich detailed dataset to investigate the strong tipping point prediction.

**Note (printed slip).** The discussion of Figure 23.3(b) prints $(\widehat{\beta} _ {1}, \widehat{\beta} _ {2}, \widehat{\delta} _ {1}, \widehat{\delta} _ {2})$ for the slope and threshold coefficient estimates; in specification (23.9) the threshold coefficients are $\delta _ {0}$ and $\delta _ {1}$, so read $(\widehat{\beta} _ {1}, \widehat{\beta} _ {2}, \widehat{\delta} _ {0}, \widehat{\delta} _ {1})$.

**Note (addendum).** Mathematical completion: Three econometric details underlie Table 23.2 and Figure 23.3: (1) *Fixed-effect concentration*: in (23.9), $\alpha$ and $\lbrace u _ {c}\rbrace _ {c=1}^{N}$ are collinear without a linear normalization (explaining `na` on the intercept standard error, and under MSA-level clustering any common MSA shock leaves the overall mean inconsistent for fixed $N$ unless $N \to \infty$), while by the Frisch–Waugh–Lovell theorem concentrated least squares at each grid point $\gamma$ simply applies within-MSA demeaning to $\Delta W _ {cit}$ and to each regressor (including $\mathbb{1}\lbrace M _ {cit-1} \ge \gamma\rbrace$ and $(M _ {cit-1} - \gamma)\mathbb{1}\lbrace M _ {cit-1} \ge \gamma\rbrace$); (2) *Zero first-order effect of* $\widehat{\gamma}$ *on pointwise CEF bands away from* $\gamma _ {0}$: under fixed-jump threshold asymptotics (Chan (1993)), $\widehat{\gamma} - \gamma _ {0} = O _ {p}(n^{-1}) = o _ {p}(n^{-1/2})$ is asymptotically independent of $(\widehat{\beta} _ {1}, \widehat{\beta} _ {2}, \widehat{\delta} _ {0}, \widehat{\delta} _ {1})$, so at every fixed $M \ne \gamma _ {0}$ we have $ℙ[\mathbb{1}\lbrace M \ge \widehat{\gamma}\rbrace = \mathbb{1}\lbrace M \ge \gamma _ {0}\rbrace] \to 1$ and $\sqrt{n}(M - \widehat{\gamma})\mathbb{1}\lbrace M \ge \widehat{\gamma}\rbrace - \sqrt{n}(M - \gamma _ {0})\mathbb{1}\lbrace M \ge \gamma _ {0}\rbrace = o _ {p}(1)$, justifying standard delta-method bands using only $\mathop{\mathrm{var}}\nolimits(\widehat{\beta} _ {1}, \widehat{\beta} _ {2}, \widehat{\delta} _ {0}, \widehat{\delta} _ {1})$ away from $\gamma _ {0}$ (though uniform validity fails in a shrinking $O(n^{-1})$ or $O(n^{-(1-2\alpha)})$ neighborhood of $\gamma _ {0}$ where the jump location is uncertain; also, $\widehat{\theta}$ drops out of the band only when the controls $X _ {c i t-1}$ are centered at the evaluation point $x _ {0}$ so $(x _ {0} - x _ {0})^{\prime}\widehat{\theta} = 0$, whereas evaluating uncentered $x _ {0}^{\prime}\widehat{\theta}$ at $x _ {0} = \bar{X} \ne 0$ still carries variance $\bar{X}^{\prime}\mathop{\mathrm{var}}\nolimits(\widehat{\theta})\bar{X}$); (3) *Boundary attainment in* $C _ {0.99} = [0.198, 0.209]$: $\widehat{\gamma} = 0.198$ coincides with the left endpoint of $C _ {0.99}$ on the 100-point grid because the step criterion $S _ {n}^{\ast}(\gamma)$ rises by more than $S _ {n}^{\ast}(\widehat{\gamma})\thinspace c _ {0.99}/n \approx 2.97 \times 10^{-4}\thinspace S _ {n}^{\ast}(\widehat{\gamma})$ at the next grid point below ${0.198}$.

**Note.** Footnotes 2-5 record the MSA sample restriction (104 MSAs with at least 100 census tracts), confirm that Figure 23.3(a) uses the 1970-1980 sample and specification (23.9), note that grid search over $\gamma$ must be trimmed well within the support of the threshold variable, and discuss why city-level clustering of $e _ {c i t}$ may be conservative. Section 23.7 Threshold Models. Source passage: Ch_23/Ch_23.md, lines 328-348, 360-378, 387-387, 391-393; manuscript p. 780-784.

**Note (references).** (1) Card, David, Alexandre Mas and Jesse Rothstein (2008): “Tipping and the dynamics of segregation,” *Quarterly Journal of Economics*, 123, 177-218. · [DOI 10.1162/qjec.2008.123.1.177](https://doi.org/10.1162/qjec.2008.123.1.177) (2) Card, David, Alexandre Mas, and Jesse Rothstein (2008): “Tipping and the dynamics of segregation,” *Quarterly Journal of Economics*, 123, 177-218. · [DOI 10.1162/qjec.2008.123.1.177](https://doi.org/10.1162/qjec.2008.123.1.177) (3) Chan, Kung-Sik (1993): “Consistency and limiting distribution of the least squares estimator of a threshold autoregressive model,” *The Annals of Statistics*, 21, 520-533. · [DOI 10.1214/aos/1176349040](https://doi.org/10.1214/aos/1176349040)

---

### Example (23.8 bootstrap test for tipping point in CMR model)

**Depends on:** Example (23.7 Card-Mas-Rothstein tipping point threshold regression), Definition (23.8 sup-F test for nonlinear components), Procedure (23.8 multiplier bootstrap test for nonlinear components), Procedure (23.8 cluster multiplier bootstrap test for nonlinear components)

**Statement.**
As an example consider the threshold regression (23.9). The hypothesis of no tipping point corresponds to the joint hypothesis $\delta _ {0}=0$ and $\delta _ {1}=0$. Under this hypothesis the parameter $\gamma$ is not identified.

*[Figure 23.4: image not reproduced; see manuscript p. 785.]*
Figure 23.4: Test for Threshold Regression in CMR Model

To illustrate, Figure 23.4 plots the test statistic $\mathrm{F} _ {n}(\gamma)$ as a function of $\gamma$. You can see that the function is erratic, similar to the concentrated criterion $S _ {n}^{\ast}(\gamma)$. This is sensible, because $\mathrm{F} _ {n}(\gamma)$ is an affine function of the inverse of $S _ {n}^{\ast}(\gamma)$. The statistic is maximized at $\widehat{\gamma}$ because of this duality. The maximum value is $\mathrm{F}=\mathrm{F} _ {n}(\widehat{\gamma})$. In this application we find $\mathrm{F}=62.4$. This is extremely high by conventional standards.

To illustrate we apply this test to the threshold regression (23.9) estimated with the Card-Mas-Rothstein (2008) data. We use $B=10,000$ bootstrap replications. Applying the first algorithm (suitable for independent observations) the bootstrap p-value is 0\%. The 99\% critical value is 16.7, so the observed value of $\mathrm{F}=62.4$ far exceeds this threshold. Applying the second algorithm (suitable under cluster dependence) the bootstrap p-value is 3.1\%. The 95\% critical value is 56.6 and the 99\% is 75.3. Thus the observed value of $\mathrm{F}=62.4$ is "significant" at the 5\% but not the 1\% level. For a sample of size $n=35,656$ this is surprisingly mild significance. These critical values are indicated on Figure 23.4 by the dashed lines. The F statistic process breaks the 90\% and 95\% critical values but not the 99\%. Thus despite the visually strong evidence of a tipping effect from the previous section the statistical evidence of this effect is strong but not overwhelming.

**Referenced equations:**

$$
    \begin{aligned}
    \Delta W _ {c i t} & =\delta _ {0} \mathbb{1}\left\lbrace M _ {c i t-1} \geq \gamma\right\rbrace+\delta _ {1}\left(M _ {c i t-1}-\gamma\right) \mathbb{1}\left\lbrace M _ {c i t-1} \geq \gamma\right\rbrace \cr
    & +\beta _ {1} M _ {c i t-1}+\beta _ {2} M _ {c i t-1}^{2}+\theta^{\prime} X _ {c i t-1}+\alpha+u _ {c}+e _ {c i t} \qquad (23.9)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Writing $\mathrm{F} _ {n}(\gamma) = n\widetilde{S} _ {n}\cdot (S _ {n}^{\ast}(\gamma))^{-1} - n$ confirms the text's statement that $\mathrm{F} _ {n}(\gamma)$ is a strictly increasing affine function of $(S _ {n}^{\ast}(\gamma))^{-1}$ (with positive slope $n\widetilde{S} _ {n} \gt 0$ and intercept $-n$), so $\mathop{\mathrm{argmax}}\nolimits _ {\gamma \in \Gamma}\mathrm{F} _ {n}(\gamma) = \mathop{\mathrm{argmin}}\nolimits _ {\gamma \in \Gamma}S _ {n}^{\ast}(\gamma)$. Quantitatively, the dramatic jump in the $99{\char"25}$ critical value from ${16.7}$ under the i.i.d. multiplier bootstrap (already exceeding $\chi _ {2, 0.99}^{2} \approx 9.21$ due to maximization over $\gamma \in \Gamma$) to ${75.3}$ under the MSA-cluster multiplier bootstrap occurs because $\mathrm{F} _ {n}(\gamma) = n(\widetilde{S} _ {n} - S _ {n}^{\ast}(\gamma))/S _ {n}^{\ast}(\gamma)$ is an *unstudentized* homoskedastic $F$-statistic rather than a cluster-robust Wald statistic: under intra-MSA error correlation across an average of $\bar{n} _ {c} = 35656/104 \approx 342.8$ tracts per MSA, each $\text{fixed-}\gamma$ statistic $\mathrm{F} _ {n}(\gamma)$ converges under $ℍ _ {0}$ to $\lambda _ {1}(\gamma)Z _ {1}^{2} + \lambda _ {2}(\gamma)Z _ {2}^{2}$ ($Z _ {1}, Z _ {2} \stackrel{\text{i.i.d.}}{\sim} \mathrm{N}(0, 1){}$), where $\lambda _ {j}(\gamma)$ are the eigenvalues of $\sigma^{-2}𝑲(\gamma, \gamma)^{-1}\Omega _ {\text{cl}}(\gamma, \gamma)$ inflated by the cluster design effect, and `Procedure (23.8 cluster multiplier bootstrap test for nonlinear components)` consistently replicates this non-pivotal supremum law as $N \to \infty$.

**Note.** Section 23.8 Testing for Nonlinear Components. Source passage: Ch_23/Ch_23.md, lines 409-409, 433-436, 463-463; manuscript p. 784-786.

**Note (references).** (1) Card, David, Alexandre Mas and Jesse Rothstein (2008): “Tipping and the dynamics of segregation,” *Quarterly Journal of Economics*, 123, 177-218. · [DOI 10.1162/qjec.2008.123.1.177](https://doi.org/10.1162/qjec.2008.123.1.177) (2) Card, David, Alexandre Mas, and Jesse Rothstein (2008): “Tipping and the dynamics of segregation,” *Quarterly Journal of Economics*, 123, 177-218. · [DOI 10.1162/qjec.2008.123.1.177](https://doi.org/10.1162/qjec.2008.123.1.177)
