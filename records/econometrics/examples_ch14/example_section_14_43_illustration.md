[Econometrics: records](../README.md) / [`examples_ch14`](README.md)

### Example (Section 14.43 Illustration)

**Depends on:** Definition (14.3 differences and growth rates), Definition (14.35 HAC and Newey-West covariance matrix estimators), Definition (14.41 static distributed lag and AR-DL models)

**Statement.**
We illustrate the models described in the previous section using a classical Phillips curve for inflation prediction. A. W. Phillips (1958) famously observed that the unemployment rate and the wage inflation rate are negatively correlated over time. Equations relating the inflation rate, or the change in the inflation rate, to macroeconomic indicators such as the unemployment rate are typically described as "Phillips curves". A simple Phillips curve takes the form

$$
    \Delta \pi _ {t}=\alpha+\beta U _ {t}+e _ {t} \qquad (14.58)
$$

where $\pi _ {t}$ is price inflation and $U _ {t}$ is the unemployment rate. This specification relates the change in inflation in a given period to the level of the unemployment rate in the previous period.

The least squares estimate of (14.58) using U.S. quarterly series from FRED-QD is reported in the first column of Table 14.3. Both heteroskedasticity-robust and Newey-West standard errors are reported. The Newey-West standard errors are the appropriate choice since the estimated equation is static - no modeling of the serial correlation. In this example the measured impact of the unemployment rate on inflation appears minimal. The estimate is consistent with a small effect of the unemployment rate on the inflation rate but it is not precisely estimated.

A distributed lag (DL) model takes the form

$$
    \Delta \pi _ {t}=\alpha+\beta _ {1} U _ {t-1}+\beta _ {2} U _ {t-2}+\cdots+\beta _ {q} U _ {t-q}+e _ {t} . \qquad (14.59)
$$

The least squares estimate of (14.59) is reported in the second column of Table 14.3. The estimates are quite different from the static model. We see large negative impacts in the first and third periods, countered by a large positive impact in the second period. The model suggests that the unemployment rate has a strong impact on the inflation rate but the long-run impact is mitigated. The long-run multiplier is reported at the bottom of the column. The point estimate of -0.022 is quite small and similar to the static estimate. It implies that an increase in the unemployment rate by 5 percentage points (a typical recession) decreases the long-run annual inflation rate by about a half of a percentage point.

An AR-DL takes the form

$$
    \Delta \pi _ {t}=\alpha _ {0}+\alpha _ {1} \Delta \pi _ {t-1}+\cdots+\alpha _ {p} \Delta \pi _ {t-p}+\beta _ {1} U _ {t-1}+\cdots+\beta _ {q} U _ {t-q}+e _ {t} . \qquad (14.60)
$$

The least squares estimate of (14.60) is reported in the third column of Table 14.3. The coefficient estimates are similar to those from the distributed lag model. The point estimate of the long-run multiplier is also nearly identical but with a smaller standard error.

Table 14.3: Phillips Curve Regressions
| &nbsp; | Static Model | DL Model | AR-DL Model |
| :--- | :--- | :--- | :--- |
| $U _ {t}$ | -0.023 | &nbsp; | &nbsp; |
| &nbsp; | (0.025) | &nbsp; | &nbsp; |
| &nbsp; | [0.017] | &nbsp; | &nbsp; |
| $U _ {t-1}$ | &nbsp; | -0.59 | -0.62 |
| &nbsp; | &nbsp; | (0.20) | (0.16) |
| &nbsp; | &nbsp; | [0.16] | [0.12] |
| $U _ {t-2}$ | &nbsp; | 1.14 | 0.88 |
| &nbsp; | &nbsp; | (0.29) | (0.25) |
| &nbsp; | &nbsp; | [0.28] | [0.21] |
| $U _ {t-3}$ | &nbsp; | -0.68 | -0.36 |
| &nbsp; | &nbsp; | (0.22) | (0.25) |
| &nbsp; | &nbsp; | [0.25] | [0.24] |
| $U _ {t-4}$ | &nbsp; | 0.12 | 0.05 |
| &nbsp; | &nbsp; | (0.11) | (0.12) |
| &nbsp; | &nbsp; | [0.11] | [0.12] |
| $\pi _ {t-1}$ | &nbsp; | &nbsp; | -0.43 |
| &nbsp; | &nbsp; | &nbsp; | (0.08) |
| &nbsp; | &nbsp; | &nbsp; | [0.08] |
| $\pi _ {t-2}$ | &nbsp; | &nbsp; | -0.47 |
| &nbsp; | &nbsp; | &nbsp; | (0.10) |
| &nbsp; | &nbsp; | &nbsp; | [0.09] |
| $\pi _ {t-3}$ | &nbsp; | &nbsp; | -0.14 |
| &nbsp; | &nbsp; | &nbsp; | (0.10) |
| &nbsp; | &nbsp; | &nbsp; | [0.11] |
| $\pi _ {t-4}$ | &nbsp; | &nbsp; | -0.19 |
| &nbsp; | &nbsp; | &nbsp; | (0.08) |
| &nbsp; | &nbsp; | &nbsp; | [0.09] |
| Multiplier | -0.023 | -0.022 | -0.021 |
| &nbsp; | [0.017] | [0.012] | [0.008] |


1. Standard errors robust to heteroskedasticity in parenthesis.
2. Newey-West standard errors in square brackets with $M=5$.

**Note (printed slip).** The prose following static Phillips curve (14.58) ($\Delta \pi _ {t} = \alpha + \beta U _ {t} + e _ {t}$) describes it as relating the change in inflation to the unemployment rate 'in the previous period', whereas (14.58) and Table 14.3 use contemporaneous $U _ {t}$.

**Note (printed slip).** In Table 14.3, the four autoregressive rows of the AR-DL column are labelled $\pi _ {t-1}, \pi _ {t-2}, \pi _ {t-3}, \pi _ {t-4}$, whereas equation (14.60) regresses $\Delta \pi _ {t}$ on lagged inflation changes $\Delta \pi _ {t-1}, \ldots, \Delta \pi _ {t-4}$.

**Note (addendum).** Mathematical completion: Verify the long-run multiplier arithmetic in Table 14.3 from `Definition (14.41 static distributed lag and AR-DL models)`: (1) In the $\mathop{\mathrm{DL}}\nolimits(4)$ column (14.59), the sum of rounded point estimates is $-0.59 + 1.14 - 0.68 + 0.12 = -0.01$ (computed from unrounded OLS estimates as $-0.022$). (2) In the $\mathop{\text{AR-DL}}\nolimits(4, 4)$ column (14.60), $\sum _ {j=1}^4 \widehat{\beta} _ j = -0.62 + 0.88 - 0.36 + 0.05 = -0.05$ and $1 - \sum _ {j=1}^4 \widehat{\alpha} _ j = 1 - (-0.43 - 0.47 - 0.14 - 0.19) = 2.23 \gt 0$ (all companion roots of $1 + 0.43z + 0.47z^2 + 0.14z^3 + 0.19z^4 = 0$ lie strictly outside the unit circle with maximum eigenvalue modulus ${\approx 0.72 \lt 1}$), yielding $\frac{-0.05}{2.23} \approx -0.0224$ ($-0.021$ from unrounded estimates). Note on units: because FRED-QD inflation $\pi _ t$ is quarterly annualized percentage points (or $100\Delta \log P _ t$ quarterly, where $4 \times (-0.022) \times 5 \approx -0.44$ percentage points per year), a permanent ${5}$-percentage-point rise in $U _ t$ shifts $\Delta \pi _ t$ by $5 \times (-0.022) = -0.11$ per quarter (about $-0.44$ percentage points over a four-quarter year).

**Note.** Section 14.43 Illustration. Source passage: Ch_14/Ch_14.md, lines 1972-2033; manuscript p. 494-495.

**Note (references).** (1) Phillips, Alban W. (1958): “The relation between unemployment and the rate of change of money wage rates in the United Kingdom 1861-1957,” *Economica*, 25, 283-299. · [DOI 10.1111/j.1468-0335.1958.tb00003.x](https://doi.org/10.1111/j.1468-0335.1958.tb00003.x)
