[Econometrics: records](../README.md) / [`examples_ch23`](README.md)

### Example (23.1 Reinhart-Rogoff regression kink)

**Depends on:** Definition (23.1 regression kink model)

**Statement.**
We illustrate the regression kink model with an application from B. E. Hansen (2017) which is a formalization of Reinhart and Rogoff (2010). The data are a time-series of annual observations on U.S. real GDP growth $Y _ {t}$ and the ratio of federal debt to GDP $X _ {t}$ for the years 1791-2009. Reinhart-Rogoff were interested in the hypothesis that the growth rate of GDP slows when the level of debt exceeds a threshold. To illustrate, Figure 23.1(b) displays the regression kink function. The kink $c=44$ is marked by the square. You can see that the function is upward sloped for $X\lt c$ and downward sloped for $X\gt c$.

**Note (addendum).** Mathematical completion: Under the signed convention $(a) _ {-} = \min(a, 0)$ and $(a) _ {+} = \max(a, 0)$ in (23.4), holding $Y _ {t-1}$ fixed gives piecewise-linear CEF $\beta _ {4} + \beta _ {3}Y _ {t-1} + \beta _ {1}(X _ {t-1} - c)$ for $X _ {t-1} \lt c$ (upward sloped when $\beta _ {1} \gt 0$) and $\beta _ {4} + \beta _ {3}Y _ {t-1} + \beta _ {2}(X _ {t-1} - c)$ for $X _ {t-1} \gt c$ (downward sloped when $\beta _ {2} \lt 0$), meeting continuously at $X _ {t-1} = c$. Because $(Y _ {t}, X _ {t})$ is a single annual macroeconomic time series ($t = 1791, \dots, 2009$, $n = 218$ effective lagged observations) containing the lagged dependent variable $Y _ {t-1}$, asymptotic validity of NLLS and heteroskedasticity-robust standard errors requires stationarity/ergodicity ($\vert\beta _ {3}\vert \lt 1$), martingale-difference errors $𝔼[e _ {t} \mid ℱ _ {t-1}] = 0$ ($ℱ _ {t-1} := \sigma(Y _ {s}, X _ {s} : s \le t - 1){}$), and a true kink $\beta _ {1} \ne \beta _ {2}$ at an interior debt ratio $c _ {0}$ where $X _ {t-1}$ has positive continuous density (Hansen (2017)).

**Note.** Section 23.1 Introduction. Source passage: Ch_23/Ch_23.md, lines 71-71; manuscript p. 773.

**Note (references).** (1) Hansen, Bruce E. (2017): “Regression kink with an unknown threshold,” *Journal of Business and Economic Statistics*, 35, 228-240. · [DOI 10.1080/07350015.2015.1073595](https://doi.org/10.1080/07350015.2015.1073595) (2) Reinhart, Carmen M. and Kenneth S. Rogoff (2010): “Growth in a time of debt,” *American Economic Review: Papers and Proceedings*, 100, 573-578. · [DOI 10.1257/aer.100.2.573](https://doi.org/10.1257/aer.100.2.573)
