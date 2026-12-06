[Econometrics: records](../README.md) / [`ch14`](README.md)

### Procedure (14.46 recursive bootstrap)

**Depends on:** Definition (14.25 AR(p) process and companion matrix), Definition (14.30 least squares estimator of AR(p) model)

**Statement.**
**Recursive Bootstrap**

1. Estimate a complete model such as an AR(p) producing coefficient estimates $\widehat{\alpha}$ and residuals $\widehat{e} _ {t}$.
2. Fix the initial condition $\left(Y _ {-p+1}, Y _ {-p+2}, \ldots, Y _ {0}\right)$.
3. Simulate i.i.d. draws $e _ {t}^{\ast}$ from the empirical distribution of the residuals $\left\lbrace\widehat{e} _ {1}, \ldots, \widehat{e} _ {n}\right\rbrace$.
4. Create the bootstrap series $Y _ {t}^{\ast}$ by the recursive formula

$$
    Y _ {t}^{\ast}=\widehat{\alpha} _ {0}+\widehat{\alpha} _ {1} Y _ {t-1}^{\ast}+\widehat{\alpha} _ {2} Y _ {t-2}^{\ast}+\cdots+\widehat{\alpha} _ {p} Y _ {t-p}^{\ast}+e _ {t}^{\ast} .
$$

This construction creates bootstrap samples $Y _ {t}^{\ast}$ with the stochastic properties of the estimated AR(p) model including the auxiliary assumption that the errors are i.i.d. This method can work well if the true process is an AR(p). One flaw is that it imposes homoskedasticity on the errors $e _ {t}^{\ast}$ which may be different than the properties of the actual $e _ {t}$. Another limitation is that it is inappropriate for AR-DL models unless the conditioning variables are strictly exogenous.

There are alternative versions of this basic method. First, instead of fixing the initial conditions at the sample values a random block can be drawn from the sample. The difference is that this produces an unconditional distribution rather than a conditional one. Second, instead of drawing the errors from the residuals a parametric (typically normal) distribution can be used. This can improve precision when sample sizes are small but otherwise is not recommended.

**Note (addendum).** Mathematical completion: Two mathematical conditions govern first-order asymptotic validity ($\sup _ x \vert ℙ^\ast(\sqrt{n}(\widehat{\alpha}^\ast - \widehat{\alpha}) \le x) - ℙ(\sqrt{n}(\widehat{\alpha} - \alpha) \le x)\vert \xrightarrow{p} 0$) of the recursive $\mathop{\mathrm{AR}}\nolimits(p)$ bootstrap (Bose (1988), Kreiss and Franke (1992), Gonçalves and Kilian (2004, Theorem 2.1)): (1) *Residual recentering*: When the $\mathop{\mathrm{AR}}\nolimits(p)$ regression includes an intercept $\alpha _ 0$, OLS normal equations enforce $\sum _ {t=p+1}^n \widehat{e} _ t = 0$ automatically so $𝔼^\ast[e _ t^\ast] = 0$; if NO intercept is estimated, one MUST recenter $\widetilde{e} _ t := \widehat{e} _ t - \frac{1}{n-p}\sum _ {s=p+1}^n \widehat{e} _ s$ before i.i.d. resampling so $𝔼^\ast[e _ t^\ast] = 0$, and causal stability requires $\widehat{\alpha}$ to have roots strictly outside the unit circle (guaranteed w.p.a. 1 when causal $\alpha$ has roots outside $\vert z\vert \le 1$, `Theorem 14.29`; note recursive bootstrap fails at/near a unit root $\alpha _ 1 = 1$, Basawa, Mallik, McCormick, Reeves, and Taylor (1991)!). (2) *Failure under conditional heteroskedasticity*: Because $e _ t^\ast$ is drawn i.i.d. from the empirical distribution of residuals independently of $X _ t^\ast = (1, Y _ {t-1}^\ast, \dots, Y _ {t-p}^\ast)'$, conditional on the data $𝔼^\ast[X _ t^\ast X _ t^{\ast\prime} e _ t^{\ast2}] = \widehat{\sigma}^2 𝔼^\ast[X _ t^\ast X _ t^{\ast\prime}] \xrightarrow{p} \sigma^2 𝑸$. Under conditional heteroskedasticity (e.g. ARCH/GARCH errors), the true meat matrix is $\Sigma = 𝔼[X _ t X _ t' e _ t^2] \ne \sigma^2𝑸$ (`Theorem 14.30`), so the unstudentized (and homoskedastic-studentized) recursive i.i.d. bootstrap converges to $\mathrm{N}(0, 𝑸^{-1}\sigma^2) \ne \mathrm{N}(0, 𝑸^{-1}\Sigma 𝑸^{-1})$ and is **inconsistent** (Gonçalves and Kilian (2004, Theorem 2.1); replacing i.i.d. resampling with recursive *wild* shocks $e _ t^\ast = \widehat{e} _ t \xi _ t^\ast$ restores consistency!).

**Note.** Section 14.46 Bootstrap for Time Series. Source passage: Ch_14/Ch_14.md, lines 2135-2147; manuscript p. 497-498.

**Note (references).** (1) Basawa, I. V., A. K. Mallik, W. P. McCormick, J. H. Reeves, and R. L. Taylor (1991): “Bootstrapping unstable first-order autoregressive processes,” *The Annals of Statistics*, 19, 1098-1101. · [DOI 10.1214/aos/1176348142](https://doi.org/10.1214/aos/1176348142) (2) Bose, Arup (1988): “Edgeworth correction by bootstrap in autoregressions,” *The Annals of Statistics*, 16, 1709-1722. · [DOI 10.1214/aos/1176351063](https://doi.org/10.1214/aos/1176351063) (3) Gonçalves, Sílvia and Lutz Kilian (2004): “Bootstrapping autoregressions with conditional heteroskedasticity of unknown form,” *Journal of Econometrics*, 123, 89-120. · [DOI 10.1016/j.jeconom.2003.10.030](https://doi.org/10.1016/j.jeconom.2003.10.030) (4) Kreiss, Jens-Peter and Jürgen Franke (1992): “Bootstrapping stationary autoregressive moving-average models,” *Journal of Time Series Analysis*, 13, 297-317. · [DOI 10.1111/j.1467-9892.1992.tb00109.x](https://doi.org/10.1111/j.1467-9892.1992.tb00109.x)
