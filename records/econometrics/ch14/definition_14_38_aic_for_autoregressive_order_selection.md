[Econometrics: records](../README.md) / [`ch14`](README.md)

### Definition (14.38 AIC for autoregressive order selection)

**Depends on:** Definition (14.30 least squares estimator of AR(p) model)

**Statement.**
A good choice is to minimize the Akaike information criterion (AIC)

$$
    \mathop{\mathrm{AIC}}\nolimits(p)=n \log \widehat{\sigma}^{2}(p)+2 p
$$

where $\widehat{\sigma}^{2}(p)$ is the estimated residual variance from an AR(p). The AIC is a penalized version of the Gaussian log-likelihood function for the estimated regression model. It is an estimator of the divergence between the fitted model and the true conditional density (see Section 28.4). By selecting the model with the smallest value of the AIC you select the model with the smallest estimated divergence - the highest estimated fit between the estimated and true densities.

The AIC is also a monotonic transformation of an estimator of the one-step-ahead forecast mean squared error. Thus selecting the model with the smallest value of the AIC you are selecting the model with the smallest estimated forecast error.

One possible hiccup in computing the AIC criterion for multiple models is that the sample size available for estimation changes as $p$ changes. (If you increase $p$, you need more initial conditions.) This renders AIC comparisons inappropriate. The same sample - the same number of observations - should be used for estimation of all models. This is because AIC is a penalized likelihood, and if the samples are different then the likelihoods are not the same. The appropriate remedy is to fix a upper value $\bar{p}$, and then reserve the first $\bar{p}$ as initial conditions. Then estimate the models AR(1), AR(2), ..., AR($\bar{p}$) on this (unified) sample.

The AIC of an estimated regression model can be displayed in Stata by using the `estimates stats` command.

**Note (addendum).** Mathematical completion: Two precision points are essential when comparing $\mathop{\mathrm{AIC}}\nolimits(p) = n\log\widehat{\sigma}^2(p) + 2(p + 1)$ across candidate orders $p \in \lbrace0, 1, \dots, \bar{p}\rbrace$: (1) *Common estimation sample*: All candidate models $p \in \lbrace0, \dots, \bar{p}\rbrace$ MUST be estimated on the identical post-initial sample $t = \bar{p} + 1, \dots, n$ (effective sample size $N = n - \bar{p}$, with $\widehat{\sigma}^2(p) = N^{-1}\sum _ {t=\bar{p}+1}^n \widehat{e} _ {t,p}^2 \gt 0$); if each $\mathop{\mathrm{AR}}\nolimits(p)$ dropped only $p$ initial observations, $n\log\widehat{\sigma}^2(p)$ would compare likelihoods across different sample sizes and data points! On a common sample, nested OLS projection guarantees $\widehat{\sigma}^2(p + 1) \le \widehat{\sigma}^2(p)$. (2) *Asymptotic selection vs prediction optimality*: If the true data-generating process is a finite-order causal $\mathop{\mathrm{AR}}\nolimits(p _ 0)$ ($0 \le p _ 0 \lt \bar{p}$), $\mathop{\mathrm{AIC}}\nolimits$ is **not** model-selection consistent: because $N\log(\widehat{\sigma}^2(p _ 0)/\widehat{\sigma}^2(p)) \xrightarrow{d} \chi _ {p - p _ 0}^2$ for $p \gt p _ 0$, $\lim _ {n \to \infty} ℙ(\mathop{\mathrm{AIC}}\nolimits(p _ 0 + 1) \lt \mathop{\mathrm{AIC}}\nolimits(p _ 0)) = ℙ(\chi _ 1^2 \gt 2) \approx 0.1573 \gt 0$ (Shibata (1976)), so $\widehat{p} _ {\mathrm{AIC}}$ asymptotically never underfits ($ℙ(\widehat{p} _ {\mathrm{AIC}} \lt p _ 0) \to 0$) but overfits with positive probability, whereas Shibata (1980) proved $\mathop{\mathrm{AIC}}\nolimits$ is asymptotically mean-square forecast efficient when the true process is a genuinely infinite-order $\mathop{\mathrm{AR}}\nolimits(\infty)$ (by contrast, Schwarz's $\mathop{\mathrm{BIC}}\nolimits(p) = N\log\widehat{\sigma}^2(p) + (\log N)(p + 1)$ satisfies $ℙ(\widehat{p} _ {\mathrm{BIC}} = p _ 0) \to 1$ for finite $p _ 0$, Hannan and Quinn (1979)).

**Note.** Section 14.38 Model Selection. Source passage: Ch_14/Ch_14.md, lines 1663-1675; manuscript p. 487.

**Note (references).** (1) Hannan, Edward J. and Barry G. Quinn (1979): “The determination of the order of an autoregression,” *Journal of the Royal Statistical Society: Series B*, 41, 190-195. · [DOI 10.1111/j.2517-6161.1979.tb01072.x](https://doi.org/10.1111/j.2517-6161.1979.tb01072.x) (2) Shibata, Ritei (1976): “Selection of the order of an autoregressive model by Akaike’s information criterion,” *Biometrika*, 63, 117-126. · [DOI 10.1093/biomet/63.1.117](https://doi.org/10.1093/biomet/63.1.117) (3) Shibata, Ritei (1980): “Asymptotically efficient selection of the order of the model for estimating parameters of a linear process,” *The Annals of Statistics*, 8, 147-164. · [DOI 10.1214/aos/1176344897](https://doi.org/10.1214/aos/1176344897)
