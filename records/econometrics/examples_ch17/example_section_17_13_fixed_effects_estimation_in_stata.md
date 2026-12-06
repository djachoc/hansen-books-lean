[Econometrics: records](../README.md) / [`examples_ch17`](README.md)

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
