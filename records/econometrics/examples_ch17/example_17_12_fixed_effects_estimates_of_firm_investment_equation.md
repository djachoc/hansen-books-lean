[Econometrics: records](../README.md) / [`examples_ch17`](README.md)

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
