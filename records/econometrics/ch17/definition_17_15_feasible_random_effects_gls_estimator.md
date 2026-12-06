[Econometrics: records](../README.md) / [`ch17`](README.md)

### Definition (17.15 feasible random effects GLS estimator)

**Depends on:** Definition (17.6 random effects GLS estimator and cluster-robust variance estimator), Definition (17.12 classical and cluster-robust covariance estimators for fixed effects), Definition (17.14 between estimator and individual-effect variance estimator)

**Statement.**
The transformation as written depends on $\rho _ {i}$ which is unknown. It can be replaced by the estimator

$$
    \widehat{\rho} _ {i}=\frac{\widehat{\sigma} _ {\varepsilon}}{\sqrt{\widehat{\sigma} _ {\varepsilon}^{2}+T _ {i} \widehat{\sigma} _ {u}^{2}}} \qquad (17.48)
$$

where the estimators $\widehat{\sigma} _ {\varepsilon}^{2}$ and $\widehat{\sigma} _ {u}^{2}$ are given in (17.37) and (17.44). We obtain the feasible transformations

$$
    \widetilde{𝒀} _ {i}=𝒀 _ {i}-\left(1-\widehat{\rho} _ {i}\right) 𝟏 _ {i} \bar{Y} _ {i} \qquad (17.49)
$$

and

$$
    \widetilde{𝑿} _ {i}=𝑿 _ {i}-\left(1-\widehat{\rho} _ {i}\right) 𝟏 _ {i} \bar{X} _ {i}^{\prime} . \qquad (17.50)
$$

The feasible random effects estimator is (17.45) using (17.49) and (17.50).

**Referenced equations:**

$$
    \widehat{\sigma} _ {\varepsilon}^{2}=\frac{1}{n-N-k} \sum _ {i=1}^{n} \sum _ {t \in S _ {i}} \widehat{\varepsilon} _ {i t}^{2}=\frac{1}{n-N-k} \sum _ {i=1}^{n} \widehat{\boldsymbol{\varepsilon}} _ {i}^{\prime} \widehat{\boldsymbol{\varepsilon}} _ {i} . \qquad (17.37)
$$

$$
    \widehat{\sigma} _ {u}^{2}=\max \left[0, \widehat{\sigma} _ {b}^{2}-\frac{\widehat{\sigma} _ {\varepsilon}^{2}}{\bar{T}}\right] . \qquad (17.44)
$$

$$
    \widehat{\beta} _ {\mathrm{re}}=\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} \mkern0mu \Omega _ {i}^{-1} 𝑿 _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} \mkern0mu \Omega _ {i}^{-1} 𝒀 _ {i}\right)=\left(\sum _ {i=1}^{N} \mkern0mu \widetilde{𝑿} _ {i}^{\prime} \widetilde{𝑿} _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu \widetilde{𝑿} _ {i}^{\prime} \widetilde{𝒀} _ {i}\right) \qquad (17.45)
$$

**Note (addendum).** Mathematical completion: Well-posedness of (17.48)–(17.50) and (17.45) in finite samples requires $\widehat{\sigma} _ {\varepsilon}^{2} \gt 0$ (a.s. under continuous idiosyncratic errors when $n - N - k \gt 0$), $\widehat{\sigma} _ {u}^{2} \ge 0$ (guaranteed by the truncation at ${0}$ in (17.44)), and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ (since $\widehat{\rho} _ {i} \in (0, 1]$ ensures $\sum _ {i=1}^{N}\widetilde{𝑿} _ {i}^{\prime}\widetilde{𝑿} _ {i} = \sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} + \sum _ {i=1}^{N} T _ {i}\widehat{\rho} _ {i}^{2}\bar{X} _ {i}\bar{X} _ {i}^{\prime} \gt 𝟎$ whenever $𝑿^{\prime}𝑿 \gt 𝟎$). Note that in a balanced panel with $\sum _ {i=1}^{N}\bar{X} _ {i}\bar{X} _ {i}^{\prime} \gt 𝟎$ and $\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} \gt 𝟎$, (17.45) admits the exact Maddala–Mundlak matrix-weighted average representation $\widehat{\beta} _ {\mathrm{re}} = (𝑰 _ {k} - \widehat{\boldsymbol{\Lambda}})\widehat{\beta} _ {\mathrm{fe}} + \widehat{\boldsymbol{\Lambda}}\widehat{\beta} _ {\mathrm{be}}$ where $\widehat{\boldsymbol{\Lambda}} := (\dot{𝑿}^{\prime}\dot{𝑿} + T\widehat{\rho}^{2}\sum _ {i=1}^{N}\bar{X} _ {i}\bar{X} _ {i}^{\prime})^{-1}(T\widehat{\rho}^{2}\sum _ {i=1}^{N}\bar{X} _ {i}\bar{X} _ {i}^{\prime})$ (Maddala (1971); Mundlak (1978, Eq. 3.5)). Under `Assumption 17.1` with i.i.d. individuals ($T _ {i} \le T$ fixed as $N \to \infty$), $𝔼[𝑿 _ {i}^{\prime}\boldsymbol{\Omega} _ {i}^{-1}𝑿 _ {i}] \gt 𝟎$, and finite fourth moments $𝔼[\Vert X _ {it}\Vert^{4} + \varepsilon _ {it}^{4} + u _ {i}^{4}] \lt \infty$, consistency $(\widehat{\sigma} _ {\varepsilon}^{2}, \widehat{\sigma} _ {u}^{2}) \xrightarrow{p} (\sigma _ {\varepsilon}^{2}, \sigma _ {u}^{2})$ implies $\max _ {1 \le i \le N}\vert\widehat{\rho} _ {i}^{2} - \rho _ {i}^{2}\vert \xrightarrow{p} 0$, whence $\frac{1}{N}\sum _ {i=1}^{N}\widetilde{𝑿} _ {i}^{\prime}\widetilde{𝑿} _ {i} - \frac{1}{N}\sum _ {i=1}^{N}𝑿 _ {i}^{\prime}\boldsymbol{\Omega} _ {i}^{-1}𝑿 _ {i} = \frac{1}{N}\sum _ {i=1}^{N} T _ {i}(\widehat{\rho} _ {i}^{2} - \rho _ {i}^{2})\bar{X} _ {i}\bar{X} _ {i}^{\prime} \xrightarrow{p} 𝟎$ and $\frac{1}{\sqrt{N}}\sum _ {i=1}^{N}(\widetilde{𝑿} _ {i}^{\prime}\widetilde{𝒆} _ {i} - 𝑿 _ {i}^{\prime}\boldsymbol{\Omega} _ {i}^{-1}𝒆 _ {i}) = \sum _ {r=1}^{T} r(\widehat{\rho} _ {(r)}^{2} - \rho _ {(r)}^{2})\bigl(\frac{1}{\sqrt{N}}\sum _ {i: T _ {i}=r}\bar{X} _ {i}(u _ {i} + \bar{\varepsilon} _ {i})\bigr) = o _ {p}(1) \cdot O _ {p}(1) = o _ {p}(1)$ (even at the boundary $\sigma _ {u}^{2} = 0$!), proving $\sqrt{N}(\widehat{\beta} _ {\mathrm{re}} - \widehat{\beta} _ {\mathrm{gls}}) \xrightarrow{p} 𝟎$ and $\sqrt{N}(\widehat{\beta} _ {\mathrm{re}} - \beta) \xrightarrow{d} \mathrm{N}(𝟎, \sigma _ {\varepsilon}^{2}(𝔼[𝑿 _ {i}^{\prime}\boldsymbol{\Omega} _ {i}^{-1}𝑿 _ {i}])^{-1})$ (Swamy and Arora (1972)).

**Note.** Section 17.15 Feasible GLS. Source passage: Ch_17/Ch_17.md, lines 868-886; manuscript p. 619.

**Note (references).** (1) Maddala, G. S. (1971): “The use of variance components models in pooling cross section and time series data,” *Econometrica*, 39, 341-358. · [DOI 10.2307/1913349](https://doi.org/10.2307/1913349) (2) Mundlak, Y. (1978). "On the Pooling of Time Series and Cross Section Data." Econometrica, 46(1), 69–85. · [DOI 10.2307/1913646](https://doi.org/10.2307/1913646) (3) Swamy, P. A. V. B. and S. S. Arora (1972): “The exact finite sample properties of the estimators of coefficients in the error components regression models,” *Econometrica*, 40, 261-275. · [DOI 10.2307/1909405](https://doi.org/10.2307/1909405)
