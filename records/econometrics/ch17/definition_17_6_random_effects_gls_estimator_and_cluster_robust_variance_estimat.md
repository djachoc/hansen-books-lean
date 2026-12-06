[Econometrics: records](../README.md) / [`ch17`](README.md)

### Definition (17.6 random effects GLS estimator and cluster-robust variance estimator)

**Depends on:** Definition (17.6 random effects error covariance and equi-correlation model)

**Statement.**
Given the error structure the natural estimator for $\beta$ is GLS. Suppose $\sigma _ {u}^{2}$ and $\sigma _ {\varepsilon}^{2}$ are known. The GLS estimator of $\beta$ is

$$
    \widehat{\beta} _ {\mathrm{gls}}=\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} \mkern0mu \Omega _ {i}^{-1} 𝑿 _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} \mkern0mu \Omega _ {i}^{-1} 𝒀 _ {i}\right) .
$$

A feasible GLS estimator replaces the unknown $\sigma _ {u}^{2}$ and $\sigma _ {\varepsilon}^{2}$ with estimators. See Section 17.15.

Under the assumption that the random effects model is a useful approximation but not literally true then we may consider a cluster-robust covariance matrix estimator such as

$$
    \widehat{𝑽} _ {\text {gls }}=\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} \mkern0mu \Omega _ {i}^{-1} 𝑿 _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} \mkern0mu \Omega _ {i}^{-1} \widehat{𝒆} _ {i} \widehat{𝒆} _ {i}^{\prime} \mkern0mu \Omega _ {i}^{-1} 𝑿 _ {i}\right)\left(\sum _ {i=1}^{n} \mkern0mu 𝑿 _ {i}^{\prime} \mkern0mu \Omega _ {i}^{-1} 𝑿 _ {i}\right)^{-1} \qquad (17.14)
$$

where $\widehat{𝒆} _ {i}=𝒀 _ {i}-𝑿 _ {i} \widehat{\beta} _ {\text {gls }}$. This may be re-scaled by a degree of freedom adjustment if desired.

**Note (printed slip).** In equation (17.14), the third factor sums over $i = 1, \ldots, n$ instead of $i = 1, \ldots, N$.

**Note (addendum).** Mathematical completion: For $\sigma _ {\varepsilon}^{2} \gt 0$ and $\sigma _ {u}^{2} \ge 0$, $\boldsymbol{\Omega} _ {i} = 𝑴 _ {i} + \rho _ {i}^{-2}𝑷 _ {i}$ (Section 17.15, with $\rho _ {i}^{2} = \sigma _ {\varepsilon}^{2}/(\sigma _ {\varepsilon}^{2} + T _ {i}\sigma _ {u}^{2}) \in (0, 1]$) is symmetric positive definite with $\lambda _ {\min}(\boldsymbol{\Omega} _ {i}^{-1}) = \rho _ {i}^{2} \gt 0$. Consequently, $\sum _ {i=1}^{N}𝑿 _ {i}^{\prime}\boldsymbol{\Omega} _ {i}^{-1}𝑿 _ {i} = \sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} + \sum _ {i=1}^{N} T _ {i}\rho _ {i}^{2}\bar{X} _ {i}\bar{X} _ {i}^{\prime} \ge (\min _ {1 \le i \le N}\rho _ {i}^{2})𝑿^{\prime}𝑿$, so $\widehat{\beta} _ {\mathrm{gls}}$ is uniquely defined if and only if $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$—unlike fixed effects, random effects GLS identifies coefficients on time-invariant regressors whenever $\sum _ {i=1}^{N}\bar{X} _ {i}\bar{X} _ {i}^{\prime} \gt 0$. In (17.14) (reading upper limit $N$ in the third factor), the sandwich estimator $\widehat{𝑽} _ {\mathrm{gls}}$ is consistent for $\mathop{\mathrm{var}}\nolimits(\widehat{\beta} _ {\mathrm{gls}} \mid 𝑿)$ under arbitrary conditional heteroskedasticity and within-individual serial correlation of $𝒆 _ {i}$ (Hansen and Lee (2019, Theorem 9) applied to transformed data $(\boldsymbol{\Omega} _ {i}^{-1/2}𝒀 _ {i}, \boldsymbol{\Omega} _ {i}^{-1/2}𝑿 _ {i}){}$), *provided* the orthogonality condition $𝔼[𝑿 _ {i}^{\prime}\boldsymbol{\Omega} _ {i}^{-1}𝒆 _ {i}] = 𝟎$ continues to hold (which fails if $\mathop{\mathrm{cov}}\nolimits(\bar{X} _ {i}, u _ {i}) \ne 0$).

**Note.** Section 17.6 Random Effects. Source passage: Ch_17/Ch_17.md, lines 276-282, 316-322; manuscript p. 606-607.

**Note (references).** (1) Hansen, Bruce E. and Seojeong Lee (2019): “Asymptotic Theory for Clustered Samples,” *Journal of Econometrics*, 210, 268-290. · [DOI 10.1016/j.jeconom.2019.02.001](https://doi.org/10.1016/j.jeconom.2019.02.001)
