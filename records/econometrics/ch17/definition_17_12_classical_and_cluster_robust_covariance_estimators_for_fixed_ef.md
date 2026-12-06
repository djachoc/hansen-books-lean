[Econometrics: records](../README.md) / [`ch17`](README.md)

### Definition (17.12 classical and cluster-robust covariance estimators for fixed effects)

**Depends on:** Definition (17.9 fixed effects estimator)

**Statement.**
First consider estimation of the classical covariance matrix $𝑽 _ {\mathrm{fe}}^{0}$ as defined in (17.27). This is

$$
    \widehat{𝑽} _ {\mathrm{fe}}^{0}=\widehat{\sigma} _ {\varepsilon}^{2}\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1} \qquad (17.36)
$$

with

$$
    \widehat{\sigma} _ {\varepsilon}^{2}=\frac{1}{n-N-k} \sum _ {i=1}^{n} \sum _ {t \in S _ {i}} \widehat{\varepsilon} _ {i t}^{2}=\frac{1}{n-N-k} \sum _ {i=1}^{n} \widehat{\boldsymbol{\varepsilon}} _ {i}^{\prime} \widehat{\boldsymbol{\varepsilon}} _ {i} . \qquad (17.37)
$$

The classical covariance matrix estimator (17.36) for the fixed effects estimator is valid when the errors $\varepsilon _ {i t}$ are homoskedastic and serially uncorrelated but is invalid otherwise. A covariance matrix estimator which allows $\varepsilon _ {i t}$ to be heteroskedastic and serially correlated across $t$ is the cluster-robust covariance matrix estimator, clustered by individual

$$
    \widehat{𝑽} _ {\mathrm{fe}}^{\mathrm{cluster}}=\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \widehat{\boldsymbol{\varepsilon}} _ {i} \widehat{\boldsymbol{\varepsilon}} _ {i}^{\prime} \dot{𝑿} _ {i}\right)\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1} \qquad (17.38)
$$

where $\widehat{\boldsymbol{\varepsilon}} _ {i}$ as the fixed effects residuals as defined in (17.23). (17.38) was first proposed by Arellano (1987). As in (4.55) $\widehat{𝑽} _ {\text {fe }}^{\text {cluster }}$ can be multiplied by a degree-of-freedom adjustment. The adjustment recommended by the theory of C. Hansen (2007) is

$$
    \widehat{𝑽} _ {\mathrm{fe}}^{\text {cluster }}=\left(\frac{N}{N-1}\right)\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \widehat{\boldsymbol{\varepsilon}} _ {i} \widehat{\boldsymbol{\varepsilon}} _ {i}^{\prime} \dot{𝑿} _ {i}\right)\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1} \qquad (17.39)
$$

and that corresponding to (4.55) is

$$
    \widehat{𝑽} _ {\mathrm{fe}}^{\text {cluster }}=\left(\frac{n-1}{n-N-k}\right)\left(\frac{N}{N-1}\right)\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \widehat{\boldsymbol{\varepsilon}} _ {i} \widehat{\boldsymbol{\varepsilon}} _ {i}^{\prime} \dot{𝑿} _ {i}\right)\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1} . \qquad (17.40)
$$

These estimators are convenient because they are simple to apply and allow for unbalanced panels.

**Referenced equations:**

$$
    \widehat{𝑽} _ {\widehat{\beta}}=a _ {n}\left(𝑿^{\prime} 𝑿\right)^{-1} \widehat{\Omega} _ {n}\left(𝑿^{\prime} 𝑿\right)^{-1} \qquad (4.55)
$$

$$
    \begin{aligned}
    \widehat{\varepsilon} _ {i t} & =\dot{Y} _ {i t}-\dot{X} _ {i t}^{\prime} \widehat{\beta} _ {\mathrm{fe}} \cr
    \widehat{\boldsymbol{\varepsilon}} _ {i} & =\dot{𝒀} _ {i}-\dot{𝑿} _ {i} \widehat{\beta} _ {\mathrm{fe}} . \qquad (17.23)
    \end{aligned}
$$

$$
    𝑽 _ {\mathrm{fe}}^{0}=\sigma _ {\varepsilon}^{2}\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i}\right)^{-1} . \qquad (17.27)
$$

**Note (printed slip).** In equation (17.37), both sums over individuals $i$ print upper summation limit $n$ instead of $N$.

**Note (addendum).** Mathematical completion: (1) *Degrees of freedom and Neyman–Scott incidental-parameters bias*: Well-posedness of (17.37) (reading upper limit $N$ in both sums) requires $n - N - k = \sum _ {i=1}^{N}(T _ {i} - 1) - k \gt 0$ and $\dot{𝑿}^{\prime}\dot{𝑿} \gt 𝟎$. Dividing by $n - N - k$ rather than $n$ or $n - k$ is essential even asymptotically as $N \to \infty$ with $T$ fixed: in a balanced panel under Gaussian errors, the joint maximum likelihood estimator of $\sigma _ {\varepsilon}^{2}$ in (17.34) is $\widehat{\sigma} _ {\varepsilon,\mathrm{MLE}}^{2} = (NT)^{-1}\sum _ {i=1}^{N}\sum _ {t=1}^{T}\widehat{\varepsilon} _ {it}^{2} = \frac{NT - N - k}{NT}\widehat{\sigma} _ {\varepsilon}^{2} \xrightarrow{p} \frac{T - 1}{T}\sigma _ {\varepsilon}^{2} \ne \sigma _ {\varepsilon}^{2}$ (Neyman and Scott (1948)), underestimating $\sigma _ {\varepsilon}^{2}$ by $50{\char"25}$ at $T = 2$ and $33{\char"25}$ at $T = 3$ because estimating $N$ incidental parameters $u _ {i}$ consumes $N$ degrees of freedom (${1}/T$ of the sample!). (2) *Cluster-robust asymptotics and nested-FE adjustment*: Under `Assumption 17.2` or `Assumption 17.3` (or non-identically distributed independent clusters with $\max _ {i \le N} T _ {i}^{2}/n \to 0$ and uniform moments of some order $2s \gt 4$; Arellano (1987); Hansen (2007, Theorem 1); Hansen and Lee (2019, Theorem 9)), $N\widehat{𝑽} _ {\mathrm{fe}}^{\mathrm{cluster}}$ in (17.38) and (17.39) satisfies $N\widehat{𝑽} _ {\mathrm{fe}}^{\mathrm{cluster}} \xrightarrow{p} 𝑽 _ {\beta} = 𝑸 _ {T}^{-1}\boldsymbol{\Omega} _ {T}𝑸 _ {T}^{-1}$ as $N \to \infty$ for fixed $T \ge 2$ (requiring $N \ge k + 1$ for potential nonsingularity, since $\mathop{\mathrm{rank}}\nolimits(\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\widehat{\boldsymbol{\varepsilon}} _ {i}\widehat{\boldsymbol{\varepsilon}} _ {i}^{\prime}\dot{𝑿} _ {i}) \le \min(k, N){}$). By contrast, (17.40) converges in probability after $N$-scaling to $\frac{\bar{T}}{\bar{T} - 1}𝑽 _ {\beta}$ for fixed $T _ {i}$ (inconsistent by a factor of ${2}$ when $T = 2$!), because it treats the $N$ individual fixed effects as global parameters rather than parameters nested within individual clusters (Cameron, Gelbach and Miller (2011, Section 2.3); Stata's `xtreg, fe vce(cluster id)` and `reghdfe` omit $N$ from the degrees-of-freedom denominator so $a _ {n} = \frac{n - 1}{n - k}\frac{N}{N - 1} \to 1$).

**Note.** Section 17.12 Fixed Effects Covariance Matrix Estimation. Source passage: Ch_17/Ch_17.md, lines 684-694, 700-718; manuscript p. 615-616.

**Note (references).** (1) Arellano, Manuel (1987): “Computing standard errors for robust within-groups estimators,” *Oxford Bulletin of Economics and Statistics*, 49, 431-434. · [DOI 10.1111/j.1468-0084.1987.mp49004006.x](https://doi.org/10.1111/j.1468-0084.1987.mp49004006.x) (2) Cameron, A. C., Gelbach, J. B., and Miller, D. L. (2011). "Robust Inference With Multiway Clustering." Journal of Business & Economic Statistics, 29(2), 238–249. · [DOI 10.1198/jbes.2010.07136](https://doi.org/10.1198/jbes.2010.07136) (3) Hansen, Bruce E. and Seojeong Lee (2019): “Asymptotic Theory for Clustered Samples,” *Journal of Econometrics*, 210, 268-290. · [DOI 10.1016/j.jeconom.2019.02.001](https://doi.org/10.1016/j.jeconom.2019.02.001) (4) Hansen, Christian B. (2007): “Asymptotic properties of a robust variance matrix estimator for panel data when *T* is large,” *Journal of Econometrics*, 141, 597-620. · [DOI 10.1016/j.jeconom.2006.10.009](https://doi.org/10.1016/j.jeconom.2006.10.009) (5) Neyman, Jerzy and Elizabeth L. Scott (1948): “Consistent estimates based on partially consistent observations,” *Econometrica*, 16, 1-32. · [DOI 10.2307/1914288](https://doi.org/10.2307/1914288)
