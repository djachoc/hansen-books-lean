[Econometrics: records](../README.md) / [`ch15`](README.md)

### Definition (15.17 Durbin and Chang-Sakata residual regression estimators)

**Depends on:** Definition (15.4 multivariate Wold lag polynomial), Definition (15.5 impulse response function), Definition (15.9 VAR least squares estimator), Definition (15.11 VAR covariance matrix estimators), Definition (15.14 least squares predictive VAR estimator)

**Statement.**
If the innovations $e _ {t}$ were observed it would be natural to directly estimate the coefficients of the multivariate Wold decomposition. We would pick a maximum horizon $h$ and then estimate the equation

$$
    Y _ {t}=\mu+\Theta _ {1} e _ {t-1}+\Theta _ {2} e _ {t-2}+\cdots+\Theta _ {h} e _ {t-h}+u _ {t}
$$

where

$$
    u _ {t}=e _ {t}+\sum _ {\ell=h+1}^{\infty} \Theta _ {\ell} e _ {t-\ell} .
$$

The variables $\left(e _ {t-1}, \ldots, e _ {t-h}\right)$ are uncorrelated with $u _ {t}$ so the least squares estimator of the coefficients is consistent and asymptotically normal. Since $u _ {t}$ is serially correlated the Newey-West method should be used to calculate standard errors.

In practice the innovations $e _ {t}$ are not observed. If they are replaced by the residuals $\widehat{e} _ {t}$ from an estimated VAR(p) then we can estimate the coefficients by least squares applied to the equation

$$
    Y _ {t}=\mu+\Theta _ {1} \widehat{e} _ {t-1}+\Theta _ {2} \widehat{e} _ {t-2}+\cdots+\Theta _ {h} \widehat{e} _ {t-h}+\widehat{u} _ {t} .
$$

This idea originated with Durbin (1960).

This is a two-step estimator with generated regressors. (See Section 12.26.) The impulse response estimators are consistent and asymptotically normal but with a non-standard covariance matrix due to the two-step estimation. Conventional, robust, and Newey-West standard errors do not account for this without modification.

Chang and Sakata (2007) proposed a simplified version of the Durbin regression. Notice that for any horizon $h$ we can rewrite the Wold decomposition as

$$
    Y _ {t+h}=\mu+\Theta _ {h} e _ {t}+v _ {t+h}
$$

where

$$
    v _ {t}=\sum _ {\ell=0}^{h-1} \Theta _ {\ell} e _ {t-\ell}+\sum _ {\ell=h+1}^{\infty} \Theta _ {\ell} e _ {t-\ell} .
$$

The regressor $e _ {t}$ is uncorrelated with $v _ {t+h}$. Thus $\Theta _ {h}$ can be estimated by a regression of $Y _ {t+h}$ on $e _ {t}$. In practice we can replace $e _ {t}$ by the least squares residual $\widehat{e} _ {t}$ from an estimated VAR(p) to estimate the regression

$$
    Y _ {t+h}=\mu+\Theta _ {h} \widehat{e} _ {t}+\widehat{v} _ {t+h} . \qquad (15.14)
$$

Similar to the Durbin regression the Chang-Sakata estimator is a two-step estimator with a generated regressor. However, as it takes the form studied in Section 12.27 it can be shown that the Chang-Sakata two-step estimator has the same asymptotic distribution as the idealized one-step estimator as if $e _ {t}$ were observed. Thus the standard errors do not need to be adjusted for generated regressors which is an advantage. The errors are serially correlated so Newey-West standard errors should be used. The variance of the error $v _ {t+h}$ is larger than the variance of the error $u _ {t}$ in the Durbin regression so the Chang-Sakata estimator may be less precise than the Durbin estimator.

Chang and Sakata (2007) also point out the following implication of the FWL theorem. The least squares slope estimator in (15.14) is algebraically identical ${ }^{1}$ to the slope estimator $\widehat{𝑩} _ {1}$ in a predictive regression with $p-1$ lags. Thus the Chang-Sakata estimator is similar to a local projection estimator.

**Referenced equations:**

$$
    Y _ {t}=\mu+\sum _ {\ell=0}^{\infty} \Theta _ {\ell} e _ {t-\ell} \qquad (15.3)
$$

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{a}} & =\left(𝑰 _ {n} \otimes\left(𝑿^{\prime} 𝑿\right)^{-1}\right) \widehat{\Omega} _ {M}\left(𝑰 _ {n} \otimes\left(𝑿^{\prime} 𝑿\right)^{-1}\right) \cr
    \widehat{\Omega} _ {M} & =\sum _ {\ell=-M}^{M} w _ {\ell} \sum _ {1 \leq t-\ell \leq n}\left(\widehat{e} _ {t-\ell} \otimes X _ {t-\ell}\right)\left(\widehat{e} _ {t}^{\prime} \otimes X _ {t}^{\prime}\right) \cr
    w _ {\ell} & =1-\frac{\vert\ell\vert}{M+1} .
    \end{aligned}
    \qquad (15.11)
$$

$$
    Y _ {t+h}=\widehat{b} _ {0}+\widehat{𝑩} _ {1} Y _ {t}+\cdots+\widehat{𝑩} _ {p} Y _ {t-p+1}+\widehat{u} _ {t} . \qquad (15.13)
$$

**Note (addendum).** Mathematical completion: Two exact algebraic and asymptotic points clarify the Chang-Sakata regression (15.14) ($Y _ {t+h} = \mu + \Theta _ h \widehat{e} _ t + \widehat{v} _ {t+h}$, where $\widehat{e} _ t = Y _ t - \widehat{𝑨}^{\prime}X _ t$ is the OLS residual from a $\mathop{\mathrm{VAR}}\nolimits(p)$ on $X _ t = (1, Y _ {t-1}^{\prime}, \dots, Y _ {t-p}^{\prime})^{\prime}$). First (**FWL lag count**): because $X _ t$ contains an intercept and **$p$ lags** $(Y _ {t-1}, \dots, Y _ {t-p})$, $\sum _ {t=1}^n X _ t \widehat{e} _ t^{\prime} = 𝟎$ (in particular $\sum _ {t=1}^n \widehat{e} _ t = 𝟎$); by the Frisch-Waugh-Lovell theorem (`Theorem 3.2`) on the common sample $t = 1, \dots, n - h$, the OLS slope $\widehat{\Theta} _ h = (\sum _ t Y _ {t+h}\widehat{e} _ t^{\prime})(\sum _ t \widehat{e} _ t \widehat{e} _ t^{\prime})^{-1}$ in (15.14) is algebraically identical to the leading slope $\widehat{𝑩} _ 1$ on $Y _ t$ in the predictive regression $Y _ {t+h} = \widetilde{b} _ 0 + \widetilde{𝑩} _ 1 Y _ t + \widetilde{𝑩} _ 2 Y _ {t-1} + \dots + \widetilde{𝑩} _ {p+1}Y _ {t-p} + \widetilde{u} _ t$ containing **$p$ lags beyond $Y _ t$**—which is predictive $\mathop{\mathrm{VAR}}\nolimits(p + 1)$ in the indexing of (15.12) (i.e., Montiel Olea and Plagborg-Møller (2021, Proposition 1)'s lag-augmented local projection, rather than $p - 1$ lags; a $(p - 1)$-lag predictive regression after $Y _ t$ corresponds to first-stage $\mathop{\mathrm{VAR}}\nolimits(p - 1)$ residuals). Second (**generated-regressor asymptotics vs `Theorem 12.12`**): in $Y _ {t+h} = \mu + \Theta _ h e _ t + v _ {t+h}$, the error $v _ {t+h} = \sum _ {\ell=0}^{h-1} \Theta _ {\ell}e _ {t+h-\ell} + \sum _ {k=1}^{\infty} \Theta _ {h+k}e _ {t-k}$ generally satisfies $𝔼[v _ {t+h}X _ t^{\prime}] \ne 𝟎$ whenever $\Theta _ {h+1} \ne 𝟎$ (unlike `Theorem 12.12`, where *both* $\widehat{W} _ i = \widehat{𝑨}^{\prime}Z _ i$ and $\widehat{u} _ i$ are included in the second-stage regression so the error is orthogonal to $Z _ i$). Expanding $\sqrt{n}(\widehat{\Theta} _ h - \Theta _ h) = \big(\frac{1}{\sqrt{n}}\sum _ t v _ {t+h}e _ t^{\prime} - (\frac{1}{n}\sum _ t v _ {t+h}X _ t^{\prime})\sqrt{n}(\widehat{𝑨} - 𝑨)\big)\widehat{\Sigma}^{-1}$ shows that replacing $e _ t$ by $\widehat{e} _ t$ projects $v _ {t+h}$ off $X _ t$, replacing $v _ {t+h}$ in the asymptotic score by $u _ {t,\mathrm{LP}(p+1)} := v _ {t+h} - 𝒫[v _ {t+h} \mid X _ t]$ (which equals $\sum _ {\ell=0}^{h-1} \Theta _ {\ell}e _ {t+h-\ell}$ when $Y _ t$ is a $\mathop{\mathrm{VAR}}\nolimits(p)$, giving *smaller* asymptotic variance than idealized regression on true $e _ t$ without $X _ t$, while naive Newey-West applied directly to $\widehat{v} _ {t+h}\widehat{e} _ t^{\prime}$ in (15.14) without controlling for $X _ t$ is conservative whenever $𝔼[v _ {t+h}X _ t^{\prime}] \ne 𝟎$).

**Note.** Footnote 1 notes that the Frisch-Waugh-Lovell algebraic equivalence between the slope estimator in (15.14) and $\widehat{𝑩} _ 1$ in a $(p - 1)$-lag predictive regression holds if the sample lengths are adjusted. Section 15.17 Regression on Residuals. Source passage: Ch_15/Ch_15.md, lines 574-618; manuscript p. 526-527.

**Note (references).** (1) Chang, Pao Li and Shinichi Sakata (2007): “Estimation of impulse response functions using long autoregression,” *Econometrics Journal*, 10, 453-469. · [DOI 10.1111/j.1368-423x.2007.00216.x](https://doi.org/10.1111/j.1368-423x.2007.00216.x) (2) Durbin, James (1960): “The fitting of time-series models,” *Revue de l’Institut International de Statistique*, 28, 233-44. · [DOI 10.2307/1401322](https://doi.org/10.2307/1401322) (3) Montiel Olea, José Luis and Mikkel Plagborg-Møller (2021): “Local projection inference is simpler and more robust than you think,” *Econometrica*, 89, 1789-1823. · [DOI 10.3982/ecta18756](https://doi.org/10.3982/ecta18756)
