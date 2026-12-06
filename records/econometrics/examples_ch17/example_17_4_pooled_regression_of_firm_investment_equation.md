[Econometrics: records](../README.md) / [`examples_ch17`](README.md)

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
