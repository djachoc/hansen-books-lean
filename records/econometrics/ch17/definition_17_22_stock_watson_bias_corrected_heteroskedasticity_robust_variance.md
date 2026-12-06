[Econometrics: records](../README.md) / [`ch17`](README.md)

### Definition (17.22 Stock-Watson bias-corrected heteroskedasticity-robust variance estimator)

**Depends on:** Definition (17.9 fixed effects estimator)

**Statement.**
To correct the bias for the case $T\gt2$, Stock and Watson (2008) proposed the estimator

$$
    \begin{aligned}
    \widetilde{𝑽} _ {\mathrm{fe}} & =\left(\frac{T-1}{T-2}\right) \widehat{𝑽} _ {\mathrm{fe}}-\frac{1}{T-1} \widehat{𝑩} _ {\mathrm{fe}}  \qquad (17.58)\cr
    \widehat{𝑩} _ {\mathrm{fe}} & =\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i} \widehat{\sigma} _ {i}^{2}\right)\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1}
    \end{aligned}
$$

$$
    \begin{aligned}
    \widehat{\sigma} _ {i}^{2} & =\frac{1}{T-1} \sum _ {t=1}^{T} \widehat{\varepsilon} _ {i t}^{2} . \qquad (17.59)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: **Critical printed-formula correction in (17.58)**: As printed, $\widetilde{𝑽} _ {\mathrm{fe}} = (\frac{T - 1}{T - 2})\widehat{𝑽} _ {\mathrm{fe}} - \frac{1}{T - 1}\widehat{𝑩} _ {\mathrm{fe}}$ has $-\frac{1}{T - 1}$ instead of $-\frac{1}{T - 2}$ on $\widehat{𝑩} _ {\mathrm{fe}}$! Indeed, since $𝔼[\widehat{𝑽} _ {\mathrm{fe}} \mid 𝑿] = \frac{T - 2}{T - 1}𝑽 _ {\mathrm{fe}} + \frac{1}{T - 1}𝑩 _ {\mathrm{fe}}$ (at $k = 0$, where $𝑩 _ {\mathrm{fe}} := (\dot{𝑿}^{\prime}\dot{𝑿})^{-1}(\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i}\bar{\sigma} _ {i}^{2})(\dot{𝑿}^{\prime}\dot{𝑿})^{-1}$) and $𝔼[\widehat{𝑩} _ {\mathrm{fe}} \mid 𝑿] = 𝑩 _ {\mathrm{fe}}$, multiplying $\widehat{𝑽} _ {\mathrm{fe}}$ by $\frac{T - 1}{T - 2}$ produces expectation $𝑽 _ {\mathrm{fe}} + \frac{1}{T - 2}𝑩 _ {\mathrm{fe}}$, so one must subtract $\frac{1}{T - 2}\widehat{𝑩} _ {\mathrm{fe}}$—giving $\widetilde{𝑽} _ {\mathrm{fe}}^{\mathrm{SW}} = (\frac{T - 1}{T - 2})\widehat{𝑽} _ {\mathrm{fe}} - \frac{1}{T - 2}\widehat{𝑩} _ {\mathrm{fe}}$ (Stock and Watson (2008, Eq. 6), which also matches Hansen's own unbalanced formula (17.60) when $T _ {i} \equiv T \gt 2$ and $k = 0$: $\frac{T - 1}{T - 2}\frac{T}{T - 1}\widehat{\varepsilon} _ {it}^{2} - \frac{1}{T - 2}\widehat{\sigma} _ {i}^{2} = \frac{T\widehat{\varepsilon} _ {it}^{2} - \widehat{\sigma} _ {i}^{2}}{T - 2}$!), whereas printed (17.58) leaves a residual bias of $+\frac{1}{(T - 1)(T - 2)}𝑩 _ {\mathrm{fe}}$! Note also two practical caveats for $T \gt 2$: (i) because $\widetilde{𝑽} _ {\mathrm{fe}}^{\mathrm{SW}}$ subtracts a positive semidefinite matrix, it is not guaranteed to be positive semidefinite in small samples (though $N\widetilde{𝑽} _ {\mathrm{fe}}^{\mathrm{SW}} \xrightarrow{p} 𝑽 _ {\beta} \gt 𝟎$ w.p.a. 1 as $N \to \infty$ under zero serial correlation), and (ii) $\widetilde{𝑽} _ {\mathrm{fe}}^{\mathrm{SW}}$ is inconsistent whenever $\varepsilon _ {it}$ is serially correlated across $t$, so individual-level cluster-robust (17.38)/(17.39) (Arellano (1987)) dominates in $\text{fixed-}T$, $\text{large-}N$ practice.

**Note.** Section 17.22 Heteroskedasticity-Robust Covariance Matrix Estimation. Source passage: Ch_17/Ch_17.md, lines 1220-1233; manuscript p. 626-627.

**Note (references).** (1) Arellano, Manuel (1987): “Computing standard errors for robust within-groups estimators,” *Oxford Bulletin of Economics and Statistics*, 49, 431-434. · [DOI 10.1111/j.1468-0084.1987.mp49004006.x](https://doi.org/10.1111/j.1468-0084.1987.mp49004006.x) (2) Stock, James H. and Mark W. Watson (2008): “Heteroskedasticity-robust standard errors for fixed effects panel data regression,” *Econometrica*, 76, 155-174. · [DOI 10.1111/j.0012-9682.2008.00821.x](https://doi.org/10.1111/j.0012-9682.2008.00821.x)
