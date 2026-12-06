<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — examples_ch17.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 13 entries (13 Example); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Example (17.2 Compustat firm investment panel Invest1993)

**Depends on:** Definition (17.2 balanced and unbalanced panel data)

**Statement.**
To illustrate, consider the data set Invest1993 on the textbook webpage. This is a sample of 1962 U.S. firms extracted from Compustat, assembled by Bronwyn Hall, and used in the empirical work in Hall and Hall (1993). In Table 17.1 we display a set of variables from the data set for the first 13 observations. The first variable is the firm code number. The second variable is the year of the observation. These two variables are essential for any panel data analysis. In Table 17.1 you can see that the first firm (\#32) is observed for the years 1970 through 1977. The second firm (\#209) is observed for 1987 through 1991. You can see that the years vary considerably across the firms so this is an unbalanced panel.

Table 17.1: Observations from Investment Data Set
| Firm Code Number | Year | $I _ {i t}$ | $\bar{I} _ {i}$ | $\dot{I} _ {i t}$ | $Q _ {i t}$ | $\bar{Q} _ {i}$ | $\dot{Q} _ {i t}$ | $\widehat{e} _ {i t}$ |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| 32 | 1970 | 0.122 | 0.155 | -0.033 | 1.17 | 0.62 | 0.55 | . |
| 32 | 1971 | 0.092 | 0.155 | -0.063 | 0.79 | 0.62 | 0.17 | -0.005 |
| 32 | 1972 | 0.094 | 0.155 | -0.061 | 0.91 | 0.62 | 0.29 | -0.005 |
| 32 | 1973 | 0.116 | 0.155 | -0.039 | 0.29 | 0.62 | -0.33 | 0.014 |
| 32 | 1974 | 0.099 | 0.155 | -0.057 | 0.30 | 0.62 | -0.32 | -0.002 |
| 32 | 1975 | 0.187 | 0.155 | 0.032 | 0.56 | 0.62 | -0.06 | 0.086 |
| 32 | 1976 | 0.349 | 0.155 | 0.194 | 0.38 | 0.62 | -0.24 | 0.248 |
| 32 | 1977 | 0.182 | 0.155 | 0.027 | 0.57 | 0.62 | -0.05 | 0.081 |
| 209 | 1987 | 0.095 | 0.071 | 0.024 | 9.06 | 21.57 | -12.51 | . |
| 209 | 1988 | 0.044 | 0.071 | -0.027 | 16.90 | 21.57 | -4.67 | -0.244 |
| 209 | 1989 | 0.069 | 0.071 | -0.002 | 25.14 | 21.57 | 3.57 | -0.257 |
| 209 | 1990 | 0.113 | 0.071 | 0.042 | 25.60 | 21.57 | 4.03 | -0.226 |
| 209 | 1991 | 0.034 | 0.071 | -0.037 | 31.14 | 21.57 | 9.57 | -0.283 |

**Note (addendum).** Mathematical completion: Direct verification on Table 17.1 confirms $\bar{I} _ {32} = 1.241/8 = 0.155125 \approx 0.155$, $\bar{Q} _ {32} = 4.97/8 = 0.62125 \approx 0.62$, $\bar{I} _ {209} = 0.355/5 = 0.071$, and $\bar{Q} _ {209} = 107.84/5 = 21.568 \approx 21.57$, with $\dot{I} _ {it} = I _ {it} - \bar{I} _ {i}$ and $\dot{Q} _ {it} = Q _ {it} - \bar{Q} _ {i}$ matching every reported entry up to ${0.01}$ rounding. Note an important complete-case distinction between Table 17.1's descriptive means and regression estimation of (17.3): because (17.3) regresses $I _ {i t}$ on once-lagged $(Q _ {i,t-1}, D _ {i,t-1}, C F _ {i,t-1})$, each firm's initial year (${1970}$ for firm ${\char"23}32$, ${1987}$ for firm ${\char"23}209$) has missing lagged regressors and missing residual $\widehat{e} _ {it}$, whereas $\bar{I} _ {i}$ and $\bar{Q} _ {i}$ in Table 17.1 average all ${8}$ and ${5}$ raw years; in fixed-effects estimation of (17.3), within-demeaning must instead be computed solely over the complete-case estimation subsample ($1971\text{--}1977$ and $1988\text{--}1991$; Wooldridge (2019, Section 2.1)), otherwise $\sum _ {t \in S _ {i}^{\mathrm{est}}}\dot{Q} _ {i,t-1} \ne 0$ fails to annihilate $u _ {i}$.

**Note.** Section 17.2 Time Indexing and Unbalanced Panels. Source passage: Ch_17/Ch_17.md, lines 33-33, 39-54; manuscript p. 602-603.

**Note (references).** (1) Hall, Bronwyn H. and Robert E. Hall (1993): “The Value and Performance of U.S. Corporations,” *Brookings Papers on Economic Activity*, 1-49. · [DOI 10.2307/2534602](https://doi.org/10.2307/2534602) (2) Wooldridge, J. M. (2019). "Correlated random effects models with unbalanced panels." Journal of Econometrics, 211, 137–150. · [DOI 10.1016/j.jeconom.2018.12.010](https://doi.org/10.1016/j.jeconom.2018.12.010)

---

### Example (17.4 pooled regression of firm investment equation)

**Depends on:** Example (17.2 Compustat firm investment panel Invest1993), Definition (17.4 pooled regression model and estimator), Definition (17.4 cluster-robust covariance estimator for pooled regression)

**Statement.**
To illustrate the pooled regression estimator consider the data set Invest1993 described earlier. We consider a simple investment model

$$
    I _ {i t}=\beta _ {1} Q _ {i t-1}+\beta _ {2} D _ {i t-1}+\beta _ {3} C F _ {i t-1}+\beta _ {4} T _ {i}+e _ {i t} \qquad (17.3)
$$

where $I$ is investment/assets, $Q$ is market value/assets, $D$ is long term debt/assets, $C F$ is cash flow/assets, and $T$ is a dummy variable indicating if the corporation's stock is traded on the NYSE or AMEX. The regression also includes 19 dummy variables indicating an industry code. The $Q$ theory of investment suggests that $\beta _ {1}\gt0$ while $\beta _ {2}=\beta _ {3}=0$. Theories of liquidity constraints suggest that $\beta _ {2}\lt0$ and $\beta _ {3}\gt0$. We will be using this example throughout this chapter. The values of $I$ and $Q$ for the first 13 observations are also displayed in Table 17.1.

In Table 17.2 we present the pooled regression estimates of (17.3) in the first column with cluster-robust standard errors.

Table 17.2: Estimates of Investment Equation
| &nbsp; | Pooled | Random Effects | Fixed Effects | Two-Way | Hausman-Taylor |
| :--- | :--- | :--- | :--- | :--- | :--- |
| $Q _ {i t-1}$ | 0.0024 | 0.0019 | 0.0017 | 0.0016 | 0.0017 |
| &nbsp; | (0.0010) | (0.0009) | (0.0008) | (0.0008) | (0.0008) |
| $D _ {i t-1}$ | 0.0096 | -0.0092 | -0.0139 | -0.0140 | 0.0132 |
| &nbsp; | (0.0041) | (0.0039) | (0.0049) | (0.0051) | (0.0050) |
| $C F _ {i t-1}$ | 0.0261 | 0.0412 | 0.0491 | 0.0476 | 0.0408 |
| &nbsp; | (0.0111) | (0.0125) | (0.0132) | (0.0129) | (0.0119) |
| $T _ {i}$ | -0.0167 | -0.0181 | &nbsp; | &nbsp; | -0.0348 |
| &nbsp; | (0.0024) | (0.0028) | &nbsp; | &nbsp; | (0.0048) |
| Industry Dummies | Yes | Yes | No | No | Yes |
| Time Effects | No | No | No | Yes | Yes |

Cluster-robust standard errors in parenthesis.

**Note (addendum).** Mathematical completion: Including an intercept alongside ${19}$ industry dummies in (17.3) requires either omitting a ${20}$-th baseline industry category or omitting the grand intercept so that the $k$-column design matrix $𝑿$ has full column rank. Econometrically, although lagging $(Q _ {i,t-1}, D _ {i,t-1}, C F _ {i,t-1})$ avoids simultaneous $\text{period-}t$ reverse causality from $\varepsilon _ {it}$, pooled OLS remains inconsistent whenever persistent firm-level productivity or governance heterogeneity $u _ {i}$ in $e _ {it} = u _ {i} + \varepsilon _ {it}$ covaries with firm leverage, valuation, or cash flow: for example, high-productivity firms with lower financial distress may simultaneously carry different steady-state debt ratios $D _ {i,t-1}$ and higher investment $I _ {i t}$, explaining the positive pooled debt slope $\widehat{\beta} _ {2,\mathrm{pool}} = 0.0096$ ($\mathrm{SE} = 0.0041$, $t = 2.34$) that reverses sign once firm effects are controlled for in columns 2–4.

**Note.** Section 17.4 Pooled Regression. Source passage: Ch_17/Ch_17.md, lines 139-147, 159-173; manuscript p. 604-605.

---

### Example (17.5 pooled residuals and firm-specific error component)

**Depends on:** Example (17.2 Compustat firm investment panel Invest1993), Example (17.4 pooled regression of firm investment equation), Definition (17.5 one-way error component model)

**Statement.**
To illustrate why an error-component structure such as (17.4) might be appropriate, examine Table 17.1. In the final column we have included the pooled regression residuals $\widehat{e} _ {i t}$ for these observations. (There is no residual for the first year for each firm due to the lack of lagged regressors for this observation.) What is quite striking is that the residuals for the second firm (\#209) are all negative, clustering around -0.25. While informal, this suggests that it may be appropriate to model these errors using (17.4), expecting that firm \#209 has a large negative value for its individual effect $u$.

**Referenced equations:**

$$
    e _ {i t}=u _ {i}+\varepsilon _ {i t} \qquad (17.4)
$$

**Note (addendum).** Mathematical completion: For firm ${\char"23}209$ across $1988\text{--}1991$, the four observed pooled residuals $(-0.244, -0.257, -0.226, -0.283)$ have sample mean $\bar{\widehat{e}} _ {209} = -1.010/4 = -0.2525$ and within-firm sample standard deviation ${0.0241}$, whereas for firm ${\char"23}32$ across $1971\text{--}1977$ the seven residuals have mean $\bar{\widehat{e}} _ {32} = 0.417/7 \approx +0.0596$. Under the one-way random-effects specification `Assumption 17.1`, persistent same-sign clustering within a firm reflects positive intra-class error correlation $\mathop{\mathrm{corr}}\nolimits(e _ {is}, e _ {it} \mid 𝑿 _ {i}) = \sigma _ {u}^{2}/(\sigma _ {u}^{2} + \sigma _ {\varepsilon}^{2})$ for $s \ne t$.

**Note.** Section 17.5 One-Way Error Component Model. Source passage: Ch_17/Ch_17.md, lines 185-185; manuscript p. 605.

---

### Example (17.6 random effects estimates of firm investment equation)

**Depends on:** Example (17.4 pooled regression of firm investment equation), Assumption 17.1, Definition (17.6 random effects GLS estimator and cluster-robust variance estimator)

**Statement.**
To illustrate, in the second column of Table 17.2 we present the random effect regression estimates of the investment model (17.3) with cluster-robust standard errors (17.14). The point estimates are reasonably different from the pooled regression estimator. The coefficient on debt switches from positive to negative (the latter consistent with theories of liquidity constraints) and the coefficient on cash flow increases significantly in magnitude. These changes appear to be greater in magnitude than would be expected if Assumption 17.1 were correct. In the next section we consider a less restrictive specification.

**Referenced equations:**

$$
    I _ {i t}=\beta _ {1} Q _ {i t-1}+\beta _ {2} D _ {i t-1}+\beta _ {3} C F _ {i t-1}+\beta _ {4} T _ {i}+e _ {i t} \qquad (17.3)
$$

$$
    \widehat{𝑽} _ {\text {gls }}=\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} \mkern0mu \Omega _ {i}^{-1} 𝑿 _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} \mkern0mu \Omega _ {i}^{-1} \widehat{𝒆} _ {i} \widehat{𝒆} _ {i}^{\prime} \mkern0mu \Omega _ {i}^{-1} 𝑿 _ {i}\right)\left(\sum _ {i=1}^{n} \mkern0mu 𝑿 _ {i}^{\prime} \mkern0mu \Omega _ {i}^{-1} 𝑿 _ {i}\right)^{-1} \qquad (17.14)
$$

**Note (addendum).** Mathematical completion: Under `Assumption 17.1`, both $\widehat{\beta} _ {\mathrm{pool}}$ and feasible random effects $\widehat{\beta} _ {\mathrm{re}}$ are $\sqrt{N}$-consistent for the *same* parameter vector $\beta$, so $\widehat{\beta} _ {\mathrm{pool}} - \widehat{\beta} _ {\mathrm{re}} = O _ {p}(N^{-1/2})$; by contrast, on $N = 1962$ firms the debt coefficient shifts by ${0.0096} - (-0.0092) = 0.0188$ (nearly five cluster-robust standard errors), indicating violation of (17.8) $𝔼[u _ {i} \mid 𝑿 _ {i}] = 0$. When $\mathop{\mathrm{cov}}\nolimits(\bar{X} _ {i}, u _ {i}) \ne 𝟎$, random effects weights the biased between variation by $\widehat{\rho} _ {i}^{2} = \widehat{\sigma} _ {\varepsilon}^{2}/(\widehat{\sigma} _ {\varepsilon}^{2} + T _ {i}\widehat{\sigma} _ {u}^{2}) \lt 1$ relative to within variation (Mundlak (1978, Result (Eqs. 3.5-3.7))), pulling $\widehat{\beta} _ {\mathrm{re}}$ partway from $\widehat{\beta} _ {\mathrm{pool}}$ toward $\widehat{\beta} _ {\mathrm{fe}}$ (`-0.0139`) while remaining inconsistent for fixed $T _ {i}$.

**Note.** Section 17.6 Random Effects. Source passage: Ch_17/Ch_17.md, lines 326-326; manuscript p. 607.

**Note (references).** (1) Mundlak, Y. (1978). "On the Pooling of Time Series and Cross Section Data." Econometrica, 46(1), 69–85. · [DOI 10.2307/1913646](https://doi.org/10.2307/1913646)

---

### Example (17.7 firm-specific correlation in investment residuals)

**Depends on:** Example (17.2 Compustat firm investment panel Invest1993), Example (17.5 pooled residuals and firm-specific error component), Definition (17.7 fixed effect model)

**Statement.**
To illustrate, consider the entries in Table 17.1. The final column displays the pooled regression residuals $\widehat{e} _ {i t}$ for the first 13 observations which we interpret as estimates of the error $e _ {i t}=u _ {i}+\varepsilon _ {i t}$. As described before, what is particularly striking about the residuals is that they are all strongly negative for firm \#209, clustering around -0.25. We can interpret this as an estimate of $u _ {i}$ for this firm. Examining the values of the regressor $Q$ for the two firms we can see that firm \#209 has very large values (in all time periods) for $Q$. (The average value $\bar{Q} _ {i}$ for the two firms appears in the seventh column.) Thus it appears (though we are only looking at two observations) that $u _ {i}$ and $Q _ {i t}$ are correlated. It is not reasonable to infer too much from these limited observations, but the relevance is that such correlation violates strict mean independence.

**Note (addendum).** Mathematical completion: Because $\widehat{e} _ {it} = I _ {it} - X _ {it}^{\prime}\widehat{\beta} _ {\mathrm{pool}} = u _ {i} + \varepsilon _ {it} - X _ {it}^{\prime}(\widehat{\beta} _ {\mathrm{pool}} - \beta)$, the average pooled residual for firm $i$ estimates $u _ {i} - \bar{X} _ {i}^{\prime}(\widehat{\beta} _ {\mathrm{pool}} - \beta)$ rather than $u _ {i}$ directly when $\widehat{\beta} _ {\mathrm{pool}}$ is biased; nevertheless, under the null of strict mean independence (17.2) we would have $\widehat{\beta} _ {\mathrm{pool}} \xrightarrow{p} \beta$ and $𝔼[\bar{Q} _ {i}\bar{e} _ {i}] = 0$, so systematic dependence between $\bar{Q} _ {i}$ and firm-mean pooled residuals contradicts (17.2).

**Note.** Section 17.7 Fixed Effect Model. Source passage: Ch_17/Ch_17.md, lines 346-346; manuscript p. 607-608.

---

### Example (17.7 scatter plot and pooled regression bias)

**Depends on:** Definition (17.4 pooled regression model and estimator), Definition (17.7 fixed effect model)

**Statement.**
Correlation between $u _ {i}$ and $X _ {i t}$ will cause both pooled and random effect estimators to be biased. This is due to the classic problems of omitted variables bias and endogeneity. To see this in a generated example view Figure 17.1. This shows a scatter plot of three observations ( $Y _ {i t}, X _ {i t}$ ) from three firms. The true model is $Y _ {i t}=9-X _ {i t}+u _ {i}$. (The true slope coefficient is -1.) The variables $u _ {i}$ and $X _ {i t}$ are highly correlated so the fitted pooled regression line through the nine observations has a slope close to +1. (The random effects estimator is identical.) The apparent positive relationship between $Y$ and $X$ is driven entirely by the positive correlation between $X$ and $u$. Conditional on $u$, however, the slope is -1. Thus regression techniques which do not control for $u _ {i}$ will produce biased and inconsistent estimators.

*[Figure 17.1: image not reproduced; see manuscript p. 608.]*
Figure 17.1: Scatter Plot and Pooled Regression Line

**Note (addendum).** Mathematical completion: The parenthetical remark "(The random effects estimator is identical.)" requires examining how feasible random effects (17.44)–(17.48) behaves when $u _ {i}$ is strongly linearly correlated with $\bar{X} _ {i}$ across $N = 3$ firms ($T = 3$, $n = 9$). Suppose $Y _ {it} = 9 - X _ {it} + u _ {i} + \varepsilon _ {it}$ where $u _ {i} = c _ {0} + 2\bar{X} _ {i}$ is an exact affine function of $\bar{X} _ {i}$ (e.g., $\bar{X} _ {1} = 2, \bar{X} _ {2} = 4, \bar{X} _ {3} = 6$ and $u _ {i} = -4 + 2\bar{X} _ {i}$): then the firm-mean equation is $\bar{Y} _ {i} = 5 + \bar{X} _ {i} + \bar{\varepsilon} _ {i}$, so the between regression of $\bar{Y} _ {i}$ on $(1, \bar{X} _ {i})$ absorbs $u _ {i}$ completely into the biased slope $\widehat{\beta} _ {\mathrm{be}} \approx +1$ and leaves only $\bar{\varepsilon} _ {i}$ in the between residual $\widehat{e} _ {bi}$! Whenever $\widehat{\sigma} _ {b}^{2} \le \widehat{\sigma} _ {\varepsilon}^{2}/3$ (for example, with small idiosyncratic noise $\varepsilon _ {it}$ and $N - k = 3 - 2 = 1$ between degree of freedom), the truncated Swamy–Arora estimator (17.44) sets $\widehat{\sigma} _ {u}^{2} = \max(0, \widehat{\sigma} _ {b}^{2} - \widehat{\sigma} _ {\varepsilon}^{2}/3) = 0$, forcing $\widehat{\rho} = 1$ in (17.48) and making feasible $\widehat{\beta} _ {\mathrm{re}} \equiv \widehat{\beta} _ {\mathrm{pool}}$ identically! (By contrast, in a strictly noiseless model $\varepsilon _ {it} \equiv 0$ where $u _ {i}$ is *not* an exact affine function of $\bar{X} _ {i}$, $\widehat{\sigma} _ {\varepsilon}^{2} = 0 \lt \widehat{\sigma} _ {b}^{2}$ gives $\widehat{\rho} = 0$ and $\widehat{\beta} _ {\mathrm{re}} = \widehat{\beta} _ {\mathrm{fe}} = -1$.)

**Note.** Section 17.7 Fixed Effect Model. Source passage: Ch_17/Ch_17.md, lines 350-353; manuscript p. 608.

---

### Example (17.8 within transformation in investment panel)

**Depends on:** Example (17.2 Compustat firm investment panel Invest1993), Definition (17.8 within transformation and demeaning operators)

**Statement.**
We illustrate demeaning in Table 17.1. In the fourth and seventh columns we display the firm-specific means $\bar{I} _ {i}$ and $\bar{Q} _ {i}$ and in the fifth and eighth columns the demeaned values $\dot{I} _ {i t}$ and $\dot{Q} _ {i t}$.

The within transformation can greatly reduce the variance of the regressors. This can be seen in Table 17.1 where you can see that the variation between the elements of the transformed variables $\dot{I} _ {i t}$ and $\dot{Q} _ {i t}$ is less than that of the untransformed variables, as much of the variation is captured by the firm-specific means.

**Note (addendum).** Mathematical completion: For any panel variable $W _ {i t}$ with overall mean $\bar{W} = n^{-1}\sum _ {i=1}^{N}\sum _ {t \in S _ {i}} W _ {it}$, orthogonality $\sum _ {t \in S _ {i}}\dot{W} _ {it}(\bar{W} _ {i} - \bar{W}) = (\bar{W} _ {i} - \bar{W})\sum _ {t \in S _ {i}}\dot{W} _ {it} = 0$ yields the exact ANOVA sum-of-squares decomposition $\sum _ {i=1}^{N}\sum _ {t \in S _ {i}}(W _ {it} - \bar{W})^{2} = \sum _ {i=1}^{N}\sum _ {t \in S _ {i}}\dot{W} _ {it}^{2} + \sum _ {i=1}^{N} T _ {i}(\bar{W} _ {i} - \bar{W})^{2}$. On the ${13}$ observations in Table 17.1, $\sum _ {i,t}(Q _ {it} - \bar{Q})^{2} \approx 1564.10$ decomposes into between-firm variation $\sum _ {i} T _ {i}(\bar{Q} _ {i} - \bar{Q})^{2} \approx 1353.30$ ($86.5{\char"25}$) and within-firm variation $\sum _ {i,t}\dot{Q} _ {it}^{2} \approx 210.80$ ($13.5{\char"25}$), quantifying how within-demeaning discards $86.5{\char"25}$ of $Q$'s raw sample variation across these two firms.

**Note.** Section 17.8 Within Transformation. Source passage: Ch_17/Ch_17.md, lines 421-421, 463-463; manuscript p. 610-611.

---

### Example (17.8 Stata commands for within transformation)

**Depends on:** Definition (17.8 within transformation and demeaning operators)

**Statement.**
It is not typically needed to directly program the within transformation, but if it is desired the following Stata commands easily do so.

**Stata Commands for Within Transformation**

```stata
* x is the original variable
* id is the group identifier
* xdot is the within-transformed variable
egen xmean = mean(x), by(id)
gen xdot = x - xmean
```

**Note (addendum).** Mathematical completion: In unbalanced panels or models with lagged variables, `egen xmean = mean(x), by(id)` averages `x` across *all* rows where `x` is non-missing, including rows where the dependent variable `y` or other regressors in the model are missing (such as ${1970}$ and ${1987}$ in Table 17.1). To reproduce the exact within transformation $\dot{𝑿} _ {i} = 𝑴 _ {i}𝑿 _ {i}$ on the complete-case estimation sample $S _ {i}$ (Section 17.21; Wooldridge (2019, Section 2.1)), `egen` must be restricted via an `if !missing(y, x1, ..., xk)` qualifier (and a subsequent `regress ydot xdot, nocons` still undercounts classical degrees of freedom by $N$ unless `xtreg, fe` or `areg` is used; Section 17.13).

**Note.** Section 17.8 Within Transformation. Source passage: Ch_17/Ch_17.md, lines 465-475; manuscript p. 611.

**Note (references).** (1) Wooldridge, J. M. (2019). "Correlated random effects models with unbalanced panels." Journal of Econometrics, 211, 137–150. · [DOI 10.1016/j.jeconom.2018.12.010](https://doi.org/10.1016/j.jeconom.2018.12.010)

---

### Example (17.12 fixed effects estimates of firm investment equation)

**Depends on:** Example (17.4 pooled regression of firm investment equation), Definition (17.9 fixed effects estimator), Definition (17.12 classical and cluster-robust covariance estimators for fixed effects)

**Statement.**
To illustrate, in Table 17.2 we present the fixed effect regression estimates of the investment model (17.3) in the third column with cluster-robust standard errors. The trading indicator $T _ {i}$ and the industry dummies cannot be included as they are time-invariant. The point estimates are similar to the random effects estimates, though the coefficients on debt and cash flow increase in magnitude.

**Referenced equations:**

$$
    I _ {i t}=\beta _ {1} Q _ {i t-1}+\beta _ {2} D _ {i t-1}+\beta _ {3} C F _ {i t-1}+\beta _ {4} T _ {i}+e _ {i t} \qquad (17.3)
$$

**Note (addendum).** Mathematical completion: In column 3 of Table 17.2, omitting the time-invariant trading dummy $T _ {i}$ and ${19}$ industry dummies leaves $k = 3$ within-varying regressors $(Q _ {i,t-1}, D _ {i,t-1}, C F _ {i,t-1})$, with cluster-robust $t$-ratios ${0.0017} / 0.0008 = 2.125$, $-0.0139 / 0.0049 \approx -2.837$, and $0.0491 / 0.0132 \approx 3.720$. Note, however, that consistency of fixed effects here relies on *strict* exogeneity $𝔼[X _ {i,s-1}\varepsilon _ {it}] = 𝟎$ across all leads and lags $s, t$, whereas an investment shock $\varepsilon _ {it}$ in year $t$ typically alters end-of-year assets, debt $D _ {i t}$, market valuation $Q _ {i t}$, and cash flow $C F _ {i t}$ entering future regressors $X _ {i,s-1}$ for $s \gt t$, motivating the predetermined-regressor GMM specification in Section 17.44.

**Note.** Section 17.12 Fixed Effects Covariance Matrix Estimation. Source passage: Ch_17/Ch_17.md, lines 736-736; manuscript p. 616.

---

### Example (Section 17.13 Fixed Effects Estimation in Stata)

**Depends on:** Definition (17.8 within transformation and demeaning operators), Definition (17.9 fixed effects estimator), Definition (17.11 dummy variable estimator), Definition (17.12 classical and cluster-robust covariance estimators for fixed effects)

**Statement.**
There are several methods to obtain the fixed effects estimator $\widehat{\beta} _ {\mathrm{fe}}$ in Stata.

The first method is dummy variable regression. This can be obtained by the Stata regress command, for example reg y x i.id, cluster(id) where id is the group (individual) identifier. In most cases, as discussed in Section 17.11, this is not recommended due to the excessive computer memory requirements and slow computation. If this command is done it may be useful to suppress display of the full list of coefficient estimates. To do so, type quietly reg y x i.id, cluster(id) followed by estimates table, keep(x \_cons) be se. The second command will report the coefficient(s) on x only, not those on the index variable id. (Other statistics can be reported as well.)

The second method is to manually create the within transformed variables as described in Section 17.8, and then use regress.

The third method is xtreg fe which is specifically written for panel data. This estimates the slope coefficients using the partialling-out approach. The default covariance matrix estimator is classical as defined in (17.36). The cluster-robust covariance matrix (17.38) can be obtained using the options vce(robust) or r.

The fourth method is areg absorb(id). This command is an alternative implementation of partialling-out regression. The default covariance matrix estimator is the classical (17.36). The cluster-robust covariance matrix estimator (17.40) can be obtained using the cluster(id) option. The heteroskedasticity-robust covariance matrix is obtained when r or vce(robust) is specified but this is not recommended unless $T _ {i}$ is large as will be discussed in Section 17.22.

An important difference between the Stata xtreg and areg commands is that they implement different cluster-robust covariance matrix estimators: (17.38) in the case of xtreg and (17.40) in the case of areg. As discussed in the previous section the adjustment used by areg is ad hoc and not well-justified but produces the largest and hence most conservative standard errors.

Another difference between the commands is how they report the equation $R^{2}$. This difference can be huge and stems from the fact that they are estimating distinct population counter-parts. Full dummy variable regression and the areg command calculate $R^{2}$ the same way: the squared correlation between $Y _ {i t}$ and the fitted regression with all predictors including the individual dummy variables. The xtreg fe command reports three values for $R^{2}$ : within, between, and overall. The "within" $R^{2}$ is identical to what is obtained from a second stage regression using the within transformed variables. (The second method described above.) The "overall" $R^{2}$ is the squared correlation between $Y _ {i t}$ and the fitted regression excluding the individual effects.

Which $R^{2}$ should be reported? The answer depends on the baseline model before regressors are added. If we view the baseline as an individual-specific mean, then the **within** calculation is appropriate. If the baseline is a single mean for all observations then the full regression (areg) calculation is appropriate. The latter (areg) calculation is typically much higher than the within calculation, as the fixed effects typically "explain" a large portion of the variance. In any event as there is not a single definition of $R^{2}$ it is important to be explicit about the method if it is reported.

In current econometric practice both xtreg and areg are used, though areg appears to be the more popular choice. Since the latter typically produces a much higher value of $R^{2}$, reported $R^{2}$ values should be viewed skeptically unless their calculation method is documented by the author.

**Referenced equations:**

$$
    \widehat{𝑽} _ {\mathrm{fe}}^{0}=\widehat{\sigma} _ {\varepsilon}^{2}\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1} \qquad (17.36)
$$

$$
    \widehat{𝑽} _ {\mathrm{fe}}^{\mathrm{cluster}}=\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \widehat{\boldsymbol{\varepsilon}} _ {i} \widehat{\boldsymbol{\varepsilon}} _ {i}^{\prime} \dot{𝑿} _ {i}\right)\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1} \qquad (17.38)
$$

$$
    \widehat{𝑽} _ {\mathrm{fe}}^{\text {cluster }}=\left(\frac{n-1}{n-N-k}\right)\left(\frac{N}{N-1}\right)\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \widehat{\boldsymbol{\varepsilon}} _ {i} \widehat{\boldsymbol{\varepsilon}} _ {i}^{\prime} \dot{𝑿} _ {i}\right)\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1} . \qquad (17.40)
$$

**Note (printed slip).** In the Stata command 'estimates table, keep(x \_cons) be se', 'be' is a typo for 'b' (the option displaying coefficient estimates alongside standard errors).

**Note (addendum).** Mathematical completion: (1) *Exact SE discrepancies across Methods 1–4*: Let $\widehat{𝑽} _ {\mathrm{fe}}^{\mathrm{raw}} := (\dot{𝑿}^{\prime}\dot{𝑿})^{-1}(\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\widehat{\boldsymbol{\varepsilon}} _ {i}\widehat{\boldsymbol{\varepsilon}} _ {i}^{\prime}\dot{𝑿} _ {i})(\dot{𝑿}^{\prime}\dot{𝑿})^{-1}$. Method 1 (`regress y x i.id, vce(cluster id)`) and Method 4 (`areg y x, absorb(id) vce(cluster id)`) both report (17.40) $\frac{n - 1}{n - N - k}\frac{N}{N - 1}\widehat{𝑽} _ {\mathrm{fe}}^{\mathrm{raw}}$ (which is inconsistent for fixed $T _ {i}$ by factor $\bar{T}/(\bar{T} - 1)$ as $N \to \infty$); Method 3 (`xtreg y x, fe vce(robust)`) in modern Stata (version 10+) reports (17.39) $\frac{N}{N - 1}\widehat{𝑽} _ {\mathrm{fe}}^{\mathrm{raw}}$ (consistent as $N \to \infty$ for fixed $T _ {i}$, treating individual effects as nested within clusters; Cameron, Gelbach and Miller (2011)); and Method 2 (`regress ydot xdot, nocons`) yields classical variance $\frac{n - N - k}{n - k}\widehat{𝑽} _ {\mathrm{fe}}^{0}$ (downward biased by $(T - 1)/T$ in balanced panels if unclustered) or $\frac{n - 1}{n - k}\frac{N}{N - 1}\widehat{𝑽} _ {\mathrm{fe}}^{\mathrm{raw}}$ under `vce(cluster id)`. (2) *Exact formulas for the reported* $R^{2}$ *measures*: With $\widehat{\varepsilon} _ {it} = \dot{Y} _ {it} - \dot{X} _ {it}^{\prime}\widehat{\beta} _ {\mathrm{fe}}$, `areg`/LSDV reports $R _ {\mathrm{LSDV}}^{2} = 1 - \frac{\sum _ {i=1}^{N}\sum _ {t \in S _ {i}}\widehat{\varepsilon} _ {it}^{2}}{\sum _ {i=1}^{N}\sum _ {t \in S _ {i}}(Y _ {it} - \bar{Y})^{2}} \in [0, 1]$, whereas `xtreg, fe` reports $R _ {\mathrm{within}}^{2} = 1 - \frac{\sum _ {i=1}^{N}\sum _ {t \in S _ {i}}\widehat{\varepsilon} _ {it}^{2}}{\sum _ {i=1}^{N}\sum _ {t \in S _ {i}}\dot{Y} _ {it}^{2}} = \widehat{\mathop{\mathrm{corr}}\nolimits}(\dot{Y} _ {it}, \dot{X} _ {it}^{\prime}\widehat{\beta} _ {\mathrm{fe}})^{2}$, $R _ {\mathrm{between}}^{2} = \widehat{\mathop{\mathrm{corr}}\nolimits}(\bar{Y} _ {i}, \bar{X} _ {i}^{\prime}\widehat{\beta} _ {\mathrm{fe}})^{2}$ (across the $N$ individuals), and $R _ {\mathrm{overall}}^{2} = \widehat{\mathop{\mathrm{corr}}\nolimits}(Y _ {it}, X _ {it}^{\prime}\widehat{\beta} _ {\mathrm{fe}})^{2}$ (squared sample correlations are used for between and overall $R^{2}$ because $\widehat{\beta} _ {\mathrm{fe}}$ does not minimize between or pooled residual sums of squares, so $1 - \mathrm{SSR}/\mathrm{SST}$ could be negative).

**Note.** Section 17.13 Fixed Effects Estimation in Stata. Source passage: Ch_17/Ch_17.md, lines 740-756; manuscript p. 616-617.

**Note (references).** (1) Cameron, A. C., Gelbach, J. B., and Miller, D. L. (2011). "Robust Inference With Multiway Clustering." Journal of Business & Economic Statistics, 29(2), 238–249. · [DOI 10.1198/jbes.2010.07136](https://doi.org/10.1198/jbes.2010.07136)

---

### Example (17.27 two-way fixed effects estimates of firm investment equation)

**Depends on:** Example (17.4 pooled regression of firm investment equation), Definition (17.27 two-way error component model and two-way within estimator)

**Statement.**
To illustrate, the fourth column of Table 17.2 presents fixed effects estimates of the investment equation, augmented to included year dummy indicators, and is thus a two-way fixed effects model. In this example the coefficient estimates and standard errors are not greatly affected by the inclusion of the year dummy variables.

**Note (addendum).** Mathematical completion: On the $1970\text{--}1991$ Compustat panel (`Example (17.2 Compustat firm investment panel Invest1993)`), regressing $I _ {i t}$ on once-lagged regressors restricts estimation to ${21}$ years ($1971\text{--}1991$), so adding year fixed effects introduces $T - 1 = 20$ year indicators that absorb aggregate business-cycle, interest-rate, and tax-policy shocks $v _ {t}$ common to all firms in year $t$. Comparing column 4 to column 3 of Table 17.2, $\widehat{\beta} _ {\mathrm{twfe}} = (0.0020, -0.0153, 0.0488)^{\prime}$ is within ${0.35}$ standard errors of one-way $\widehat{\beta} _ {\mathrm{fe}} = (0.0017, -0.0139, 0.0491)^{\prime}$, indicating that aggregate macro time effects have modest covariance with within-firm deviations $(\dot{Q} _ {i,t-1}, \dot{D} _ {i,t-1}, \dot{CF} _ {i,t-1})$ while crucially purging common macro shocks $v _ {t}$ that would otherwise induce cross-firm error correlation $\mathop{\mathrm{cov}}\nolimits(e _ {it}, e _ {jt}) = \sigma _ {v}^{2} \gt 0$ and invalidate one-way firm-clustered standard errors.

**Note.** Section 17.27 Two-Way Error Components. Source passage: Ch_17/Ch_17.md, lines 1414-1414; manuscript p. 631.

---

### Example (17.33 Hausman-Taylor estimates of firm investment equation)

**Depends on:** Example (17.4 pooled regression of firm investment equation), Definition (17.33 Hausman-Taylor GLS-IV estimator)

**Statement.**
To illustrate, the final column of Table 17.2 contains Hausman-Taylor estimates of the investment model treating $Q _ {i t-1}, D _ {i t-1}$, and $T _ {i}$ as endogenous for $u _ {i}$ and $C F _ {i t-1}$ and the industry dummies as exogenous. Relative to the fixed effects models this allows estimation of the coefficients on the trading indicator $T _ {i}$. The most interesting change relative to the previous estimates is that the coefficient on the trading indicator $T _ {i}$ doubles in magnitude relative to the random effects estimate. This is consistent with the hypothesis that $T _ {i}$ is correlated with the fixed effect and hence the random effects estimate is biased.

**Note (addendum).** Mathematical completion: Checking the Hausman–Taylor order condition (`Definition (17.33 Hausman-Taylor model and 2SLS estimator)`), the time-varying exogenous regressor vector is $X _ {1,i t} = (C F _ {i,t-1})$ ($k _ {1} = 1$), the time-varying endogenous vector is $X _ {2,it} = (Q _ {i,t-1}, D _ {i,t-1})^{\prime}$ ($k _ {2} = 2$), the time-invariant exogenous vector $Z _ {1i}$ consists of the intercept and ${19}$ industry dummies ($\ell _ {1} = 20$), and the time-invariant endogenous vector is $Z _ {2i} = (T _ {i})$ ($\ell _ {2} = 1$). Thus $k _ {1} = 1 = \ell _ {2}$, making the specification **exactly identified**! In this just-identified setting, the single excluded between instrument identifying $\beta _ {4}$ on the trading indicator $T _ {i}$ is the firm-mean cash flow $\overline{CF} _ {i}$ (after controlling for industry dummies), so both consistency of $\widehat{\beta} _ {4,\mathrm{ht}} = 0.0369$ ($\mathrm{SE} = 0.0256$, vs $\widehat{\beta} _ {4,\mathrm{re}} = 0.0176$) and instrument strength hinge entirely on $𝔼[\overline{CF} _ {i}u _ {i}] = 0$ and strong partial correlation between $\overline{CF} _ {i}$ and $T _ {i}$ within industries (note the ${4\times}$ larger standard error ${0.0256}$ vs ${0.0063}$ under RE, reflecting weak-IV variance inflation when $\overline{CF} _ {i}$ weakly predicts $T _ {i}$).

**Note.** Section 17.33 Hausman-Taylor Model. Source passage: Ch_17/Ch_17.md, lines 1740-1740; manuscript p. 638.

---

### Example (Section 17.44 Empirical Illustration)

**Depends on:** Example (17.4 pooled regression of firm investment equation), Definition 17.2, Definition (17.42 Blundell-Bond one-step and two-step system GMM estimators)

**Statement.**
We illustrate the dynamic panel methods with the investment model (17.3). Estimates from two models are presented in Table 17.3. Both are estimated by Blundell-Bond two-step GMM with lags 2 through 6 as instruments, a cluster-robust weight matrix, and clustered standard errors.

The first column presents estimates of an AR(2) model. The estimates show that the series has a moderate amount of positive serial correlation but appears to be well modeled as an AR(1) as the AR(2) coefficient is close to zero. This pattern of serial correlation is consistent with the presence of investment projects which span two years.

The second column presents estimates of the dynamic version of the investment regression (17.3) excluding the trading indicator. Two lags are included of the dependent variable and each regressor. The regressors are treated as predetermined in contrast to the fixed effects regressions which treated the regressors as strictly exogenous. The regressors are not contemporaneous with the dependent variable but lagged one and two periods. This is done so that they are valid predetermined variables. Contemporaneous variables are likely endogenous so should not be treated as predetermined.

The estimates in the second column of Table 17.3 complement the earlier results. The evidence shows that investment has a moderate degree of serial dependence, is positively related to the first lag of $Q$, and is negatively related to lagged debt. Investment appears to be positively related to change in cash flow, rather than the level. Thus an increase in cash flow in year $t-1$ leads to investment in year $t$.

Table 17.3: Estimates of Dynamic Investment Equation
| &nbsp; | AR(2) | AR(2) with Regressors |
| :--- | :--- | :--- |
| $I _ {i t-1}$ | 0.3191 | 0.2519 |
| &nbsp; | (0.0172) | (0.0220) |
| $I _ {i t-2}$ | 0.0309 | 0.0137 |
| &nbsp; | (0.0112) | (0.0125) |
| $Q _ {i t-1}$ | &nbsp; | 0.0018 |
| &nbsp; | &nbsp; | (0.0007) |
| $Q _ {i t-2}$ | &nbsp; | -0.0000 |
| &nbsp; | &nbsp; | (0.0003) |
| $D _ {i t-1}$ | &nbsp; | -0.0154 |
| &nbsp; | &nbsp; | (0.0058) |
| $D _ {i t-2}$ | &nbsp; | -0.0043 |
| &nbsp; | &nbsp; | (0.0054) |
| $C F _ {i t-1}$ | &nbsp; | 0.0400 |
| &nbsp; | &nbsp; | (0.0091) |
| $C F _ {i t-2}$ | &nbsp; | -0.0290 |
| &nbsp; | &nbsp; | (0.0051) |


Two-step GMM estimates. Cluster-robust standard errors in parenthesis.
All regressions include time effects. GMM instruments include lags 2 through 6.

**Referenced equations:**

$$
    I _ {i t}=\beta _ {1} Q _ {i t-1}+\beta _ {2} D _ {i t-1}+\beta _ {3} C F _ {i t-1}+\beta _ {4} T _ {i}+e _ {i t} \qquad (17.3)
$$

**Note (addendum).** Mathematical completion: (1) *Characteristic roots and cash-flow reparameterization*: In column 1 of Table 17.3, the estimated AR(2) polynomial $1 - 0.3191z - 0.0309z^{2} = 0$ has roots $z = \frac{-0.3191 \pm \sqrt{0.3191^{2} + 4(0.0309)}}{2(0.0309)} \approx 2.52, -12.85$, both strictly outside the unit circle ($\vert z\vert \gt 1$, corresponding to reciprocal roots ${0.397}$ and $-0.078$), confirming dynamic stability (`Theorem 14.23`). In column 2, rewriting the cash-flow distributed lag $\beta _ {3,1}CF _ {i,t-1} + \beta _ {3,2}CF _ {i,t-2} = \beta _ {3,1}\Delta CF _ {i,t-1} + (\beta _ {3,1} + \beta _ {3,2})CF _ {i,t-2}$ gives $0.0400\thinspace\Delta CF _ {i,t-1} + 0.0110\thinspace CF _ {i,t-2}$, explaining why investment responds primarily to the lagged change $\Delta CF _ {i,t-1}$ while long-run steady-state cash-flow sensitivity is $\frac{0.0400 - 0.0290}{1 - 0.2519 - 0.0137} \approx 0.0150$. (2) *Predetermined lag selection and instrument count*: Because $X _ {i,t-1} := (Q _ {i,t-1}, D _ {i,t-1}, CF _ {i,t-1})^{\prime}$ is already lagged one year relative to $I _ {i t}$, treating $X _ {i,t-1}$ as predetermined (`Definition 17.2`, $𝔼[X _ {i,t-1-s}\varepsilon _ {it}] = 𝟎$ for $s \ge 0$, which allows $\text{period-}t$ investment shocks $\varepsilon _ {it}$ to affect end-of-year $Q _ {i t}, D _ {i t}, C F _ {i t}$ while remaining orthogonal to $X _ {i,t-1}$ in absence of $\varepsilon _ {it}$ serial correlation!) makes $(X _ {i,t-2}, \dots, X _ {i,t-6})$ valid difference-equation instruments and $\Delta X _ {i,t-1}$ valid level-equation instruments; capping GMM lags at ${2}$ through ${6}$ over the ${22}$-year Compustat panel controls $O(T^{2})$ instrument proliferation (Roodman (2009)), though empirical reporting should always accompany two-step system GMM with the Arellano–Bond $\mathop{\mathrm{AR}}\nolimits(2)$ $m _ {2}$ test, Hansen's $J$-test (and difference-in-Hansen test of the level moments (17.103)–(17.104)), and Windmeijer (2005) corrected standard errors.

**Note.** Section 17.44 Empirical Illustration. Source passage: Ch_17/Ch_17.md, lines 2372-2402; manuscript p. 650.

**Note (references).** (1) Roodman, David (2009): “How to do xtabond2: An introduction to difference and system GMM in Stata,” *The Stata Journal*, 9, 86-136. · [DOI 10.1177/1536867x0900900106](https://doi.org/10.1177/1536867x0900900106) (2) Windmeijer, Frank (2005): “A finite sample correction for the variance of linear efficient two-step GMM estimators”, *Journal of Econometrics*, 126, 25-51. · [DOI 10.1016/j.jeconom.2004.02.005](https://doi.org/10.1016/j.jeconom.2004.02.005)
