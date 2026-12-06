[Econometrics: records](../README.md) / [`examples_ch15`](README.md)

### Example (Section 15.13 Illustration)

**Depends on:** Definition (15.9 VAR least squares estimator), Definition (15.11 VAR covariance matrix estimators), Definition (15.12 Akaike information criterion for VAR lag selection)

**Statement.**
We estimate a three-variable system which is a simplified version of a model often used to study the impact of monetary policy. The three variables are quarterly from FRED-QD: real GDP growth rate $\left(100 \Delta \log \left(\mathit{GDP} _ {t}\right)\right)$, GDP inflation rate $\left(100 \Delta \log \left(P _ {t}\right)\right)$, and the Federal funds interest rate. VARs from lags 1 through 8 were estimated by least squares. The model with the smallest AIC is the VAR(6). The coefficient estimates and (homoskedastic) standard errors for the VAR(6) are reported in Table 15.1.

Examining the coefficients in the table we can see that GDP displays a moderate degree of serial correlation and shows a large response to the federal funds rate, especially at lags 2 and 3. Inflation also displays serial correlation, shows minimal response to GDP, and also has meaningful response to the federal funds rate. The federal funds rate has the strongest serial correlation. Overall, it is difficult to read too much meaning into the coefficient estimates due to the complexity of the interactions. Because of this difficulty it is typical to focus on other representations of the coefficient estimates such as impulse responses which we discuss in the upcoming sections.

Table 15.1: Vector Autoregression
| &nbsp; | GDP | INF | FF |
| :--- | :--- | :--- | :--- |
| $\mathit{GDP} _ {t-1}$ | 0.25 <br> (0.07) | 0.01 <br> (0.02) | 0.08 <br> (0.02) |
| $\mathit{GDP} _ {t-2}$ | 0.23 <br> (0.07) | -0.02 <br> (0.02) | 0.04 <br> (0.02) |
| $\mathit{GDP} _ {t-3}$ | 0.00 <br> (0.07) | 0.03 <br> (0.02) | 0.01 <br> (0.02) |
| $\mathit{GDP} _ {t-4}$ | 0.14 <br> (0.07) | 0.04 <br> (0.02) | -0.02 <br> (0.02) |
| $\mathit{GDP} _ {t-5}$ | -0.02 <br> (0.07) | -0.03 <br> (0.02) | 0.04 <br> (0.02) |
| $\mathit{GDP} _ {t-6}$ | 0.05 <br> (0.06) | -0.00 <br> (0.02) | -0.01 <br> (0.02) |
| $\mathit{INF} _ {t-1}$ | 0.11 <br> (0.20) | 0.57 <br> (0.07) | 0.01 <br> (0.05) |
| $\mathit{INF} _ {t-2}$ | -0.17 <br> (0.23) | 0.10 <br> (0.08) | 0.17 <br> (0.06) |
| $\mathit{INF} _ {t-3}$ | 0.01 <br> (0.23) | 0.09 <br> (0.08) | -0.05 <br> (0.06) |
| $\mathit{INF} _ {t-4}$ | 0.16 <br> (0.23) | 0.14 <br> (0.08) | -0.05 <br> (0.06) |
| $\mathit{INF} _ {t-5}$ | 0.12 <br> (0.24) | -0.05 <br> (0.08) | -0.05 <br> (0.06) |
| $\mathit{INF} _ {t-6}$ | -0.14 <br> (0.21) | 0.10 <br> (0.07) | 0.09 <br> (0.05) |
| $F F _ {t-1}$ | 0.13 <br> (0.26) | 0.28 <br> (0.08) | 1.14 <br> (0.07) |
| $F F _ {t-2}$ | -1.50 <br> (0.38) | -0.27 <br> (0.12) | -0.53 <br> (0.10) |
| $F F _ {t-3}$ | 1.40 <br> (0.40) | 0.12 <br> (0.13) | 0.53 <br> (0.10) |
| $F F _ {t-4}$ | -0.57 <br> (0.41) | -0.13 <br> (0.13) | -0.28 <br> (0.11) |
| $F F _ {t-5}$ | 0.01 <br> (0.40) | 0.25 <br> (0.13) | 0.28 <br> (0.10) |
| $F F _ {t-6}$ | 0.47 <br> (0.26) | -0.27 <br> (0.08) | -0.24 <br> (0.07) |
| Intercept | 1.15 <br> (0.54) | 0.22 <br> (0.18) | -0.33 <br> (0.14) |

**Referenced equations:**

$$
    \widehat{𝑽} _ {\widehat{a}}^{0}=\widehat{\Sigma} \otimes\left(𝑿^{\prime} 𝑿\right)^{-1} . \qquad (15.9)
$$

**Note (addendum).** Mathematical completion: In this three-variable ($m = 3$) system, each equation of the $\mathop{\mathrm{VAR}}\nolimits(6)$ contains $m p + 1 = 19$ regressors (${18}$ lagged terms plus intercept), for $K(6) = m(6m + 1) = 57$ slope/intercept parameters (plus $m(m + 1)/2 = 6$ distinct elements in $\widehat{\Sigma}$), and valid AIC comparison across $p \in \lbrace1, \dots, 8\rbrace$ requires estimating all eight models over the identical post-lag-8 sample (`Definition (15.12 Akaike information criterion for VAR lag selection)`). Reading the three columns of Table 15.1 as the equations $(Y _ {1t}, Y _ {2t}, Y _ {3t}) = (\mathit{GDP} _ t, \mathit{INF} _ t, FF _ t)$, summing $\widehat{𝑨} _ 1 + \dots + \widehat{𝑨} _ 6$ yields $\widehat{𝑨}(1) = 𝑰 _ 3 - \sum _ {\ell=1}^6 \widehat{𝑨} _ {\ell}$ with rows $(0.35, -0.09, 0.06)$, $(-0.03, 0.05, 0.02)$, and $(-0.14, -0.12, 0.10)$ ($\det\widehat{𝑨}(1) = 0.00406 \ne 0$), and the ${18 \times 18}$ estimated companion matrix $\widehat{𝑭}$ (`Theorem 15.7`) has maximum eigenvalue modulus $\rho(\widehat{𝑭}) \approx 0.9654 \lt 1$, confirming causal stationarity alongside strong persistence driven by the inflation and federal funds equations (own-lag sums ${0.95}$ and ${0.90}$, respectively).

**Note.** Section 15.13 Illustration. Source passage: Ch_15/Ch_15.md, lines 465-467, 497-518; manuscript p. 521-523.
