[Econometrics: records](../README.md) / [`examples_ch16`](README.md)

### Example (16.17 US Treasury interest rate spread and error correction)

**Depends on:** Definition (16.13 Augmented Dickey-Fuller statistic), Definition 16.5, Theorem 16.17

**Statement.**
To visualize, examine Figure 16.7(a). This shows two interest rate series. The solid line is the interest rate (quarterly for 1959-2017) on ten-year U.S. Treasury Bonds ${ }^{13}$. The dashed line is the interest rate on 3-month U.S. Treasury Bonds ${ }^{14}$. Over the 59-year period the two series move up and down together. The 10-year rate exceeds the 3-month rate in most time periods. For some periods the two lines pull apart but they always come together again. This indicates that the two time series are tightly tied together. From our unit root analysis we have already determined that the 10-year interest rate is consistent with a unit root process; the same findings apply to the 3-month series. Thus it appears that these are two time series which are individually unit root processes but jointly track each other closely.

To see this further define the **interest rate spread** as the difference between the two interest rates, long (10-year) minus short (3-month). This series is plotted in Figure 16.7(b). The mean of the series is displayed by the dashed line. What we can see is that the spread roughly appears to be mean reverting. With the possible exception of the first decade of the plot we see that that the spread crosses its mean multiple times each decade. The fluctuations appear to be stationary. Applying an ADF unit root test with no trend included to the spread yields $\mathrm{ADF}=-4.0$ which is less than the $1 {\char"25}$ critical value, rejecting the null hypothesis of a unit root. Thus the levels of the two interest rates appear to be non-stationary while the spread is stationary. This suggests that the two interest rate series are cointegrated.

This concept is formalized in the following definition.

*[Figure 16.7: image not reproduced; see manuscript p. 579.]*

Figure 16.7: Cointegration

In the interest rate example of Figure 16.7, there are $m=2$ series and $r=1$ cointegrating relationships. Our discussion assumes that the cointegrating vector is $\beta=(1,-1)^{\prime}$.

*[Figure 16.8: image not reproduced; see manuscript p. 581.]*

Figure 16.8: Error Correction Effect

To understand the error-correction effect examine Figure 16.8. This shows a scatter plot of the historical values of the two interest rate series from Figure 16.7. Also plotted is an estimate ${ }^{15}$ of the linear relation $\beta^{\prime} Y+\mu$ displayed as the solid line. This is the attractor of the system. For values of $Y$ on this line $\beta^{\prime} Y+\mu=0$. For values to the southeast $\beta^{\prime} Y+\mu\lt0$, and for values to the northwest $\beta^{\prime} Y+\mu\gt0$. The components of $\alpha$ dictate how these values impact the expected direction of $\Delta Y$. The arrows indicate these directions ${ }^{16}$. When $\beta^{\prime} Y+\mu\gt0$ the error correction decreases the 3-month rate and increases the 10-year rate, pushing $Y$ towards the line of attraction. When $\beta^{\prime} Y+\mu\lt0$ the error correction increases the 3-month rate and decreases the 10-year rate, again pushing $Y$ towards the line of attraction. In this particular example the two effects are similar in magnitude so the arrows show that both variables move towards the attractor in response to deviations.

**Note (addendum).** Mathematical completion: Letting $Y _ {t} = (R _ {3m,t},\thinspace R _ {10y,t})^{\prime}$ (or $(R _ {10y,t},\thinspace R _ {3m,t})^{\prime}$; in Figure 16.8 and Section 16.20's Table 16.4, $\beta = (1, -1)^{\prime}$ orders $Y _ {1t} = R _ {3m,t}$ on the vertical/first axis and $Y _ {2t} = R _ {10y,t}$ on the horizontal/second axis so $R _ {3m,t} - R _ {10y,t} + \mu = 0$ with ${\mu \approx 1.6 \gt 0}$, placing points with $R _ {3m,t} \gt R _ {10y,t} - \mu$ to the northwest where $\beta^{\prime}Y _ {t} + \mu \gt 0$!), stability of the error-correction mechanism in $\Delta Y _ {t} = \alpha(\beta^{\prime}Y _ {t-1} + \mu) + e _ {t}$ requires $\beta^{\prime}\alpha \lt 0$ (more precisely $-2 \lt \beta^{\prime}\alpha \lt 0$ in discrete time so $\vert1 + \beta^{\prime}\alpha\vert \lt 1$): with $\beta = (1, -1)^{\prime}$ and $\alpha = (\alpha _ {1}, \alpha _ {2})^{\prime}$ having $\alpha _ {1} \lt 0$ and $\alpha _ {2} \gt 0$ (e.g., $\widehat{\alpha} = (-0.09, 0.07)^{\prime}$ in Table 16.5), $\beta^{\prime}\alpha = \alpha _ {1} - \alpha _ {2} \approx -0.16 \in (-2, 0)$, so the equilibrium error $Z _ {t} + \mu = \beta^{\prime}Y _ {t} + \mu$ mean-reverts geometrically toward ${0}$ at rate $1 + \beta^{\prime}\alpha \approx 0.84$ per quarter while the orthogonal common-trend combination $\alpha _ {\perp}^{\prime}Y _ {t} \propto (0.07\thinspace R _ {3m,t} + 0.09\thinspace R _ {10y,t})$ behaves as the permanent $I(1)$ level factor (Gonzalo and Granger (1995)). Notice also why testing the *known* spread $(1, -1)Y _ {t}$ uses the standard univariate `Theorem 16.14` Intercept $1{\char"25}$ critical value $-3.43$ ($\mathrm{ADF} = -4.0 \lt -3.43$), whereas estimating $\widehat{\beta}$ requires the stricter Table 16.3 ($-3.89$) critical value.

**Note.** Examines quarterly 10-year and 3-month U.S. Treasury interest rates (1959-2017), showing that their spread is rejected for a unit root ($\mathrm{ADF} = -4.0$, Figure 16.7) and illustrating error-correction adjustment toward the cointegrating attractor line in Figure 16.8. Section 16.17 Cointegration. Source passage: Ch_16/Ch_16.md, lines 974-982, 986-986, 1029-1033; manuscript p. 578-582.

**Note (references).** (1) Gonzalo, Jesús and Clive W. J. Granger (1995): “Estimation of common long-memory components in cointegrated systems,” *Journal of Business and Economic Statistics*, 13, 27-35. · [DOI 10.1080/07350015.1995.10524576](https://doi.org/10.1080/07350015.1995.10524576)
