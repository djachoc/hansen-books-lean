[Econometrics: records](../README.md) / [`ch17`](README.md)

### Definition (17.17 least squares estimators of individual fixed effects)

**Depends on:** Definition (17.9 fixed effects estimator), Definition (17.11 dummy variable estimator), Definition (17.16 intercept estimator in fixed effects regression)

**Statement.**
For most applications researchers are interested in the coefficients $\beta$ not the fixed effects $u _ {i}$. But in some cases the fixed effects themselves are interesting. This arises when we want to measure the distribution of $u _ {i}$ to understand its heterogeneity. It also arises in the context of prediction. As discussed in Section 17.11 the fixed effects estimate $\widehat{u}$ is obtained by least squares applied to the regression (17.33). To find their solution, replace $\beta$ in (17.33) with the least squares minimizer $\widehat{\beta} _ {\mathrm{fe}}$ and apply least squares. Since this is the individual-specific intercept the solution is

$$
    \widehat{u} _ {i}=\frac{1}{T _ {i}} \sum _ {t \in S _ {i}}\left(Y _ {i t}-X _ {i t}^{\prime} \widehat{\beta} _ {\mathrm{fe}}\right)=\bar{Y} _ {i}-\bar{X} _ {i}^{\prime} \widehat{\beta} _ {\mathrm{fe}} . \qquad (17.51)
$$

Alternatively, using (17.34) this is

$$
    \begin{aligned}
    \widehat{u} & =\left(𝑫^{\prime} 𝑫\right)^{-1} 𝑫^{\prime}\left(𝒀-𝑿 \widehat{\beta} _ {\mathrm{fe}}\right) \cr
    & =\mathop{\mathrm{diag}}\nolimits\left\lbrace T _ {i}^{-1}\right\rbrace \sum _ {i=1}^{N} d _ {i} 𝟏 _ {i}^{\prime}\left(𝒀 _ {i}-𝑿 _ {i} \widehat{\beta} _ {\mathrm{fe}}\right) \cr
    & =\sum _ {i=1}^{N} d _ {i}\left(\bar{Y} _ {i}-\bar{X} _ {i}^{\prime} \widehat{\beta} _ {\mathrm{fe}}\right) \cr
    & =\left(\widehat{u} _ {1}, \ldots, \widehat{u} _ {N}\right)^{\prime} .
    \end{aligned}
$$

Thus the least squares estimates of the fixed effects can be obtained from the individual-specific means and does not require a regression with $N+k$ regressors.

If an intercept has been estimated (as discussed in the previous section) it should be subtracted from (17.51). In this case the estimated fixed effects are

$$
    \widehat{u} _ {i}=\bar{Y} _ {i}-\bar{X} _ {i}^{\prime} \widehat{\beta} _ {\mathrm{fe}}-\widehat{\alpha} _ {\mathrm{fe}} . \qquad (17.52)
$$

With either estimator when the number of time series observations $T _ {i}$ is small $\widehat{u} _ {i}$ will be an imprecise estimator of $u _ {i}$. Thus calculations based on $\widehat{u} _ {i}$ should be interpreted cautiously.

The fixed effects (17.52) may be obtained in Stata after ivreg, fe using the predict u command or after areg using the predict d command.

**Referenced equations:**

$$
    Y _ {i t}=X _ {i t}^{\prime} \beta+d _ {i}^{\prime} u+\varepsilon _ {i t} \qquad (17.33)
$$

$$
    𝒀=𝑿 \beta+𝑫 u+\boldsymbol{\varepsilon} . \qquad (17.34)
$$

**Note (printed slip).** The Stata note prints 'after ivreg, fe using the predict u command'; Stata's ivreg has no fe option (read 'xtreg, fe').

**Note (addendum).** Mathematical completion: Substituting $Y _ {it} = X _ {it}^{\prime}\beta + u _ {i} + \varepsilon _ {it}$ into (17.51) yields the exact error decomposition $\widehat{u} _ {i} - u _ {i} = \bar{\varepsilon} _ {i} - \bar{X} _ {i}^{\prime}(\widehat{\beta} _ {\mathrm{fe}} - \beta)$. Under `Assumption 17.2` or `Assumption 17.3` as $N \to \infty$ with $T _ {i}$ fixed, $\widehat{\beta} _ {\mathrm{fe}} - \beta = O _ {p}(N^{-1/2}) \xrightarrow{p} 𝟎$, so $\widehat{u} _ {i} - u _ {i} = \bar{\varepsilon} _ {i} + O _ {p}(N^{-1/2})$ does *not* converge in probability to ${0}$ ($\mathop{\mathrm{var}}\nolimits[\widehat{u} _ {i} - u _ {i} \mid 𝑿] = T _ {i}^{-2}𝟏 _ {i}^{\prime}\boldsymbol{\Sigma} _ {i}𝟏 _ {i} + O(N^{-1}) = \sigma _ {\varepsilon}^{2}/T _ {i} + O(N^{-1})$ under (17.25)–(17.26), requiring $T _ {i} \to \infty$ for consistency of $\widehat{u} _ {i}$). Consequently, plugging $\widehat{u} _ {i}$ directly into nonlinear functionals or empirical moments induces Neyman–Scott incidental-parameters bias: for instance, in a balanced panel with i.i.d. individuals and homoskedastic serially uncorrelated $\varepsilon _ {it}$ uncorrelated with $u _ {i}$, the sample variance of $\widehat{u} _ {i}$ satisfies $N^{-1}\sum _ {i=1}^{N}(\widehat{u} _ {i} - \bar{\widehat{u}})^{2} \xrightarrow{p} \mathop{\mathrm{var}}\nolimits(u _ {i}) + \sigma _ {\varepsilon}^{2}/T \gt \mathop{\mathrm{var}}\nolimits(u _ {i})$, inflating measured cross-sectional heterogeneity by noise variance $\sigma _ {\varepsilon}^{2}/T$ unless bias-corrected.

**Note.** Section 17.17 Estimation of Fixed Effects. Source passage: Ch_17/Ch_17.md, lines 912-939; manuscript p. 620.
