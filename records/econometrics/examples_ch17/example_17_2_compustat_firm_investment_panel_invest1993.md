[Econometrics: records](../README.md) / [`examples_ch17`](README.md)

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
