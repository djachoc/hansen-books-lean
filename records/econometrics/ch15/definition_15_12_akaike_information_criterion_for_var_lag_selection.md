[Econometrics: records](../README.md) / [`ch15`](README.md)

### Definition (15.12 Akaike information criterion for VAR lag selection)

**Depends on:** Definition (15.9 VAR least squares estimator)

**Statement.**
For a data-dependent rule to pick the lag length $p$ it is recommended to minimize an information criterion. The formula for the AIC is

$$
    \begin{aligned}
    \mathop{\mathrm{AIC}}\nolimits(p) & =n \mathop{\mathrm{logdet}}\nolimits \widehat{\Sigma}(p)+2 K(p) \cr
    \widehat{\Sigma}(p) & =\frac{1}{n} \sum _ {t=1}^{n} \widehat{e} _ {t}(p) \widehat{e} _ {t}(p)^{\prime} \cr
    K(p) & =m(p m+1)
    \end{aligned}
$$

where $K(p)$ is the number of parameters and $\widehat{e} _ {t}(p)$ is the OLS residual vector from the model with $p$ lags. The log determinant is the criterion from the multivariate normal likelihood.

In Stata the AIC for a set of estimated VAR models can be compared using the `varsoc` command. It should be noted, however, that the Stata routine actually displays $\mathop{\mathrm{AIC}}\nolimits(p) / n=\mathop{\mathrm{logdet}}\nolimits \widehat{\Sigma}(p)+2 K(p) / n$. This does not affect the ranking of the models but makes the differences between models appear misleadingly small.

**Referenced equations:**

$$
    \widehat{\Sigma}=\frac{1}{n} \sum _ {t=1}^{n} \widehat{e} _ {t} \widehat{e} _ {t}^{\prime} . \qquad (15.8)
$$

**Note (addendum).** Mathematical completion: Well-posedness of $\mathop{\mathrm{AIC}}\nolimits(p) = n\mathop{\mathrm{logdet}}\nolimits\widehat{\Sigma}(p) + 2m(pm + 1)$ across candidate orders $p \in \lbrace0, 1, \dots, \bar{p}\rbrace$ requires two conditions (Lütkepohl (2005, Section 4.3)): (i) **common estimation sample**: given raw observations $Y _ 1, \dots, Y _ N$, all candidate models $0 \le p \le \bar{p}$ must be estimated on the identical effective sample $t = \bar{p} + 1, \dots, N$ of length $n = N - \bar{p}$ (comparing $\mathop{\mathrm{AIC}}\nolimits(p)$ computed on varying sample sizes $N - p$ invalidates likelihood comparison); and (ii) **strict positive definiteness** $\widehat{\Sigma}(p) \gt 0$ ($\det\widehat{\Sigma}(p) \gt 0$, requiring $n \ge m(\bar{p} + 1) + 1$). Under conditional Gaussianity $e _ t \mid ℱ _ {t-1} \sim \mathrm{N}(0, \Sigma)$, the conditional log-likelihood is $\ell _ n(𝑨, \Sigma) = -\frac{nm}{2}\log(2\pi) - \frac{n}{2}\mathop{\mathrm{logdet}}\nolimits\Sigma - \frac{1}{2}\sum _ {t=1}^n (Y _ t - 𝑨^{\prime}X _ t)^{\prime}\Sigma^{-1}(Y _ t - 𝑨^{\prime}X _ t)$; profiling at $(\widehat{𝑨}(p), \widehat{\Sigma}(p))$ gives $\sum _ {t=1}^n \widehat{e} _ t(p)^{\prime}\widehat{\Sigma}(p)^{-1}\widehat{e} _ t(p) = n\mathop{\mathrm{tr}}\nolimits(\widehat{\Sigma}(p)^{-1}\widehat{\Sigma}(p)) = nm$, so $-2\ell _ n(\widehat{𝑨}(p), \widehat{\Sigma}(p)) = nm(1 + \log(2\pi)) + n\mathop{\mathrm{logdet}}\nolimits\widehat{\Sigma}(p)$, dropping the additive constant $nm(1 + \log(2\pi))$ and adding ${2}K(p)$ (excluding the $m(m+1)/2$ covariance parameters, which are constant across $p$). Asymptotically, for a true $\mathop{\mathrm{VAR}}\nolimits(p _ 0)$ with $p _ 0 \le \bar{p}$, AIC satisfies $\lim _ {n \to \infty}ℙ[\widehat{p} _ {\mathrm{AIC}} \lt p _ 0] = 0$ but $\lim _ {n \to \infty}ℙ[\widehat{p} _ {\mathrm{AIC}} \gt p _ 0] \gt 0$ (Lütkepohl (2005, Corollary 4.3.1)), whereas BIC/SC ($n\mathop{\mathrm{logdet}}\nolimits\widehat{\Sigma}(p) + K(p)\log n$) and Hannan-Quinn ($n\mathop{\mathrm{logdet}}\nolimits\widehat{\Sigma}(p) + 2K(p)\log\log n$) achieve weak consistency $\widehat{p} \xrightarrow{p} p _ 0$ (Lütkepohl (2005, Corollary 4.2.2)).

**Note.** Section 15.12 Selection of Lag Length in an VAR. Source passage: Ch_15/Ch_15.md, lines 449-461; manuscript p. 521.

**Note (references).** (1) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)
