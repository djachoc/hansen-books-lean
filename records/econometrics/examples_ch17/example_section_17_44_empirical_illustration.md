[Econometrics: records](../README.md) / [`examples_ch17`](README.md)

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
