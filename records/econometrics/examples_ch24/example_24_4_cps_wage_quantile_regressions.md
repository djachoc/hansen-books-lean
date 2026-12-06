[Econometrics: records](../README.md) / [`examples_ch24`](README.md)

### Example (24.4 CPS wage quantile regressions)

**Depends on:** Definition 24.2, Definition (24.4 quantile regression function), Result (24.4 monotone equivariance of conditional quantiles)

**Statement.**
*[Figure 24.2: image not reproduced; see manuscript p. 793.]*
(a) Wage Quantile Regression; (b) Log Wage Quantile Regression
Figure 24.2: Quantile Regressions

To illustrate we display in Figure 24.2(a) the conditional quantile function of U.S. wages ${ }^{2}$ as a function of education, for $\tau=0.1,0.3,0.5,0.7$, and 0.9 . The five lines plotted are the quantile regression functions $q _ {\tau}(x)$ with wage on the $y$-axis and education on the $x$-axis. For each level of education the conditional quantiles $q _ {\tau}(x)$ are strictly ranked in $\tau$, though for low levels of education they are close to one another. The five quantile regression functions are (generally) increasing in education, though not monotonically. The quantile regression functions also spread out as education increases; thus the gap between the quantiles increases with education. These quantile regression functions provide a summary of the conditional distribution of wages given education.

For example, the quantile regression of log wages on education is the logarithm of the quantile regression of wages on eduction. This is displayed in Figure 24.2(b). Interestingly, the quantile regression functions of log wages are roughly parallel with one another and are roughly linear in education for levels above 12 years.

**Note (printed slip).** Footnote 2 ("Calculated using the full cps90mar dataset.") prints "cps90mar"; read "cps09mar", the March 2009 CPS dataset used throughout the book and in Section 24.10 for the linear approximations to Figure 24.2(a).

**Note (addendum).** Mathematical completion: At the population level, $ℚ _ {\tau}[\log Y \mid X = x] = \log(ℚ _ {\tau}[Y \mid X = x])$ holds by `Result (24.4 monotone equivariance of conditional quantiles)` provided $ℙ[Y \gt 0 \mid X = x] = 1$ (since $\phi(y) = \log y$ is continuous and strictly increasing on $(0, \infty){}$). In finite samples, exact equivariance $\widehat{q} _ {\tau}^{\log Y}(x) = \log\widehat{q} _ {\tau}^{Y}(x)$ holds in Figure 24.2 because education takes finitely many discrete values and the nonparametric specification is fully *saturated* (computing separate univariate sample quantiles within each education cell); by contrast, for a restricted linear specification $X _ {i}^{\prime}\widehat{\beta} _ {\tau}$ (as in Section 24.10), $\mathop{\mathrm{argmin}}\nolimits _ {\beta}\sum _ {i=1}^{n}\rho _ {\tau}(\log Y _ {i} - X _ {i}^{\prime}\beta)$ does *not* equal $\log(X _ {i}^{\prime}\widehat{\beta} _ {\tau}^{Y})$ because $x \mapsto \log(x^{\prime}\beta)$ is nonlinear.

**Note.** Section 24.4 Quantile Regression. Source passage: Ch_24/Ch_24.md, lines 167-171, 174-174; manuscript p. 793-794.
