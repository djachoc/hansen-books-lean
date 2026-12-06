[Econometrics: records](../README.md) / [`ch17`](../ch17.md) / part 11 of 12

### Definition (17.38 Anderson-Hsiao IV estimator)

**Depends on:** Definition 17.1, Definition (17.10 first-differencing transformation and differenced estimator), Definition (17.36 dynamic panel autoregression model)

**Statement.**
The method first eliminates the individual effect $u _ {i}$ by first-differencing (17.81) for $t \geq p+1$

$$
    \Delta Y _ {i t}=\alpha _ {1} \Delta Y _ {i, t-1}+\alpha _ {2} \Delta Y _ {i, t-2}+\cdots+\alpha _ {p} \Delta Y _ {i, t-p}+\Delta X _ {i t}^{\prime} \beta+\Delta \varepsilon _ {i t} . \qquad (17.87)
$$

This eliminates the individual effect $u _ {i}$. The challenge is that first-differencing induces correlation between $\Delta Y _ {i t-1}$ and $\Delta \varepsilon _ {i t}$ :

$$
    𝔼\left[\Delta Y _ {i, t-1} \Delta \varepsilon _ {i t}\right]=𝔼\left[\left(Y _ {i, t-1}-Y _ {i, t-2}\right)\left(\varepsilon _ {i t}-\varepsilon _ {i t-1}\right)\right]=-\sigma _ {\varepsilon}^{2} .
$$

The other regressors are not correlated with $\Delta \varepsilon _ {i t}$. For $s\gt1, 𝔼\left[\Delta Y _ {i t-s} \Delta \varepsilon _ {i t}\right]=0$, and when $X _ {i t}$ is strictly exogenous $𝔼\left[\Delta X _ {i t} \Delta \varepsilon _ {i t}\right]=0$.

The correlation between $\Delta Y _ {i t-1}$ and $\Delta \varepsilon _ {i t}$ is endogeneity. One solution to endogeneity is to use an instrument. Anderson-Hsiao pointed out that $Y _ {i t-2}$ is a valid instrument because it is correlated with $\Delta Y _ {i, t-1}$ yet uncorrelated with $\Delta \varepsilon _ {i t}$.

$$
    𝔼\left[Y _ {i, t-2} \Delta \varepsilon _ {i t}\right]=𝔼\left[Y _ {i, t-2} \varepsilon _ {i t}\right]-𝔼\left[Y _ {i, t-2} \varepsilon _ {i t-1}\right]=0 . \qquad (17.88)
$$

The Anderson-Hsiao estimator is IV using $Y _ {i, t-2}$ as an instrument for $\Delta Y _ {i, t-1}$. Equivalently, this is IV using the instruments $\left(Y _ {i, t-2}, \ldots, Y _ {i, t-p-1}\right)$ for $\left(\Delta Y _ {i, t-1}, \ldots, \Delta Y _ {i, t-p}\right)$. The estimator requires $T \geq p+2$.

**Referenced equations:**

$$
    Y _ {i t}=\alpha _ {1} Y _ {i, t-1}+\cdots+\alpha _ {p} Y _ {i, t-p}+X _ {i t}^{\prime} \beta+u _ {i}+\varepsilon _ {i t} . \qquad (17.81)
$$

**Note (addendum).** Mathematical completion: (1) *Exact exogeneity assumptions*: Validity of (17.88) $𝔼[Y _ {i,t-2}\Delta\varepsilon _ {it}] = 0$ (and $𝔼[\Delta Y _ {i,t-s}\Delta\varepsilon _ {it}] = 0$ for $s \ge 2$) in (17.87) requires **absence of serial correlation in the level errors $\varepsilon _ {it}$**, specifically sequential/predetermined orthogonality $𝔼[\varepsilon _ {it} \mid u _ {i}, Y _ {i1}, \dots, Y _ {i,t-1}, 𝑿 _ {i}] = 0$ (if $\varepsilon _ {it}$ follows an $\mathop{\mathrm{MA}}\nolimits(1)$, $\mathop{\mathrm{cov}}\nolimits(Y _ {i,t-2}, \varepsilon _ {i,t-1}) \ne 0$ invalidates $Y _ {i,t-2}$ and requires $Y _ {i,t-3}$ or deeper lags!), while $𝔼[\Delta X _ {it}^{\prime}\Delta\varepsilon _ {it}] = 0$ holds under strict exogeneity (17.17) (or local 3-period exogeneity $𝔼[X _ {is}\varepsilon _ {it}] = 𝟎$ for $\vert s - t\vert \le 1$). (2) *Lag-level* $Y _ {i,t-2}$ *vs lag-difference* $\Delta Y _ {i,t-2}$ *instruments (Anderson and Hsiao (1981, 1982))*: Notice a subtlety in the final two sentences: for $p \ge 2$, $(\Delta Y _ {i,t-2}, \dots, \Delta Y _ {i,t-p})$ in (17.87) are *already exogenous* ($𝔼[\Delta Y _ {i,t-s}\Delta\varepsilon _ {it}] = 0$ for $s \ge 2$), so instrumenting $(\Delta Y _ {i,t-1}, \Delta Y _ {i,t-2}, \dots, \Delta Y _ {i,t-p})$ with $(Y _ {i,t-2}, \Delta Y _ {i,t-2}, \dots, \Delta Y _ {i,t-p})$ is **algebraically identical** to instrumenting with $(Y _ {i,t-2}, Y _ {i,t-3}, \dots, Y _ {i,t-p-1})$ via the invertible bidiagonal transformation $(Y _ {i,t-2}, Y _ {i,t-2} - Y _ {i,t-3}, \dots)$, requiring $T \ge p + 2$ ($t = p + 2, \dots, T$). By contrast, Anderson and Hsiao (1981) also proposed using the *differenced* instrument $\Delta Y _ {i,t-2} = Y _ {i,t-2} - Y _ {i,t-3}$ for $\Delta Y _ {i,t-1}$ (requiring one extra period $T \ge p + 3$), which has higher asymptotic variance than the level instrument $Y _ {i,t-2}$ under stationarity (Arellano (1989) showed that $\Delta Y _ {i,t-2}$ even has a singularity when $X _ {i t}$ has AR dynamics, whereas $Y _ {i,t-2}$ does not, though $Y _ {i,t-2}$ still becomes weak as ${\alpha \to 1}$ in Section 17.40). (3) *Pooled IV when* $T \gt p + 2$: Stacking (17.87) over $t = p + 2, \dots, T$ produces serially correlated MA(1) errors $\Delta\varepsilon _ {it}$ ($\mathop{\mathrm{cov}}\nolimits(\Delta\varepsilon _ {it}, \Delta\varepsilon _ {i,t-1}) = -\sigma _ {\varepsilon}^{2}$), so standard errors for pooled Anderson–Hsiao IV **must** be clustered at the individual level $i$!

**Note.** Section 17.38 Anderson-Hsiao Estimator. Source passage: Ch_17/Ch_17.md, lines 1887-1907; manuscript p. 641-642.

**Note (references).** (1) Anderson, Theodore W. and Cheng Hsiao (1981): “Estimation of dynamic models with error components,” *Journal of the American Statistical Association*, 76, 598-606. · [DOI 10.1080/01621459.1981.10477691](https://doi.org/10.1080/01621459.1981.10477691) (2) Anderson, Theodore W. and Cheng Hsiao (1982): “Formulation and estimation of dynamic models using panel data,” *Journal of Econometrics*, 18, 47-82. · [DOI 10.1016/0304-4076(82)90095-1](https://doi.org/10.1016/0304-4076%2882%2990095-1) (3) Arellano, Manuel (1989): “A note on the Anderson-Hsiao estimator for panel data,” *Economics Letters*, 31, 337-341. · [DOI 10.1016/0165-1765(89)90025-6](https://doi.org/10.1016/0165-1765%2889%2990025-6)

---

### Result (17.38 consistency of Anderson-Hsiao IV estimator)

**Depends on:** Definition (17.38 Anderson-Hsiao IV estimator)

**Regime.** balanced dynamic AR(1) panel with T = 3, serially uncorrelated varepsilon\_{it}, E[Y\_{i1} Delta Y\_{i2}] != 0, and N -> infinity

**Delivers.** consistency of the Anderson-Hsiao IV estimator for alpha

**Statement.**
Under the assumption that $\varepsilon _ {i t}$ is serially uncorrelated, (17.88) shows that $𝔼\left[Y _ {i 1} \Delta \varepsilon _ {i 3}\right]=0$. In general, $𝔼\left[Y _ {i 1} \Delta Y _ {i 2}\right] \neq 0$. As $N \rightarrow \infty$

$$
    \widehat{\alpha} _ {\mathrm{iv}} \underset{p}{\longrightarrow} \alpha-\frac{𝔼\left[Y _ {i 1} \Delta \varepsilon _ {i 3}\right]}{𝔼\left[Y _ {i 1} \Delta Y _ {i 2}\right]}=\alpha .
$$

Thus the IV estimator is consistent for $\alpha$.

**Referenced equations:**

$$
    𝔼\left[Y _ {i, t-2} \Delta \varepsilon _ {i t}\right]=𝔼\left[Y _ {i, t-2} \varepsilon _ {i t}\right]-𝔼\left[Y _ {i, t-2} \varepsilon _ {i t-1}\right]=0 . \qquad (17.88)
$$

**Proof.**
To show that this estimator is consistent, for simplicity assume we have a balanced panel with $T=3$, $p=1$, and no regressors. In this case the Anderson-Hsiao IV estimator is

$$
    \widehat{\alpha} _ {\mathrm{iv}}=\left(\sum _ {i=1}^{N} Y _ {i 1} \Delta Y _ {i 2}\right)^{-1}\left(\sum _ {i=1}^{N} Y _ {i 1} \Delta Y _ {i 3}\right)=\alpha+\left(\sum _ {i=1}^{N} Y _ {i 1} \Delta Y _ {i 2}\right)^{-1}\left(\sum _ {i=1}^{N} Y _ {i 1} \Delta \varepsilon _ {i 3}\right) .
$$

**Note (printed slip).** In the probability limit display for $\widehat{\alpha} _ {\mathrm{iv}}$, a minus sign is printed before $𝔼[Y _ {i 1} \Delta \varepsilon _ {i 3}] / 𝔼[Y _ {i 1} \Delta Y _ {i 2}]$ instead of a plus sign (the numerator is zero, so the limit $\alpha$ is unaffected).

**Note (addendum).** Mathematical completion (rigorous proof of consistency, $\sqrt{N}$-asymptotic normality, and $\text{general-}(T, p)$ conditions): For the $T = 3, p = 1$ balanced panel (17.82) ($Y _ {it} = \alpha Y _ {i,t-1} + u _ {i} + \varepsilon _ {it}$, reading $+$ in place of the printed $-$ before $𝔼[Y _ {i1}\Delta\varepsilon _ {i3}]/𝔼[Y _ {i1}\Delta Y _ {i2}]$), assume $(Y _ {i1}, u _ {i}, \varepsilon _ {i2}, \varepsilon _ {i3}) _ {i=1}^{N}$ are i.i.d. across $i$ with: (i) $𝔼[Y _ {i1}^{2}] \lt \infty$, $𝔼[u _ {i}^{2}] \lt \infty$, $𝔼[\varepsilon _ {it}^{2}] = \sigma _ {\varepsilon}^{2} \lt \infty$ ($t = 2, 3$, ensuring $𝔼\vert Y _ {i1}\Delta Y _ {i2}\vert \lt \infty$ and $𝔼\vert Y _ {i1}\Delta\varepsilon _ {i3}\vert \lt \infty$ by Cauchy–Schwarz); (ii) orthogonality $𝔼[Y _ {i1}\varepsilon _ {i2}] = 𝔼[Y _ {i1}\varepsilon _ {i3}] = 0$ (hence $𝔼[Y _ {i1}\Delta\varepsilon _ {i3}] = 0$); and (iii) **relevance $𝔼[Y _ {i1}\Delta Y _ {i2}] \ne 0$**. Let us verify explicitly when (iii) holds and when it **fails**: under the stationary representation (17.83) (${\vert\alpha\vert \lt 1}$), $\Delta Y _ {i2} = (\alpha - 1)Y _ {i1} + u _ {i} + \varepsilon _ {i2}$ gives $𝔼[Y _ {i1}\Delta Y _ {i2}] = (\alpha - 1)(\frac{\sigma _ {u}^{2}}{(1-\alpha)^{2}} + \frac{\sigma _ {\varepsilon}^{2}}{1-\alpha^{2}}) + \frac{\sigma _ {u}^{2}}{1-\alpha} = -\frac{\sigma _ {\varepsilon}^{2}}{1 + \alpha} \lt 0$ whenever $\sigma _ {\varepsilon}^{2} \gt 0$! *Counterexample where relevance fails*: If $\alpha = 1$ (unit root $Y _ {it} = Y _ {i,t-1} + \varepsilon _ {it}$ with $u _ {i} \equiv 0$ and $𝔼[Y _ {i1}\varepsilon _ {i2}] = 0$), then $\Delta Y _ {i2} = \varepsilon _ {i2}$ satisfies $𝔼[Y _ {i1}\Delta Y _ {i2}] = 0$, so $N^{-1}\sum _ {i=1}^{N} Y _ {i1}\Delta Y _ {i2} \xrightarrow{p} 0$ and $\widehat{\alpha} _ {\mathrm{iv}}$ converges in distribution to a non-degenerate Cauchy-type ratio of normals rather than $\alpha$! Under (i)–(iii), `Theorem 6.1` gives $N^{-1}\sum _ {i=1}^{N} Y _ {i1}\Delta Y _ {i2} \xrightarrow{p} 𝔼[Y _ {i1}\Delta Y _ {i2}] \ne 0$ and $N^{-1}\sum _ {i=1}^{N} Y _ {i1}\Delta\varepsilon _ {i3} \xrightarrow{p} 0$, so `Theorem 6.6` proves $\widehat{\alpha} _ {\mathrm{iv}} \xrightarrow{p} \alpha$ (`Theorem 12.1`). If in addition $𝔼[Y _ {i1}^{2}(\Delta\varepsilon _ {i3})^{2}] \lt \infty$ (e.g., $𝔼[Y _ {i1}^{4} + \varepsilon _ {i2}^{4} + \varepsilon _ {i3}^{4}] \lt \infty$), `Theorem 6.3` and `Theorem 6.7` yield $\sqrt{N}(\widehat{\alpha} _ {\mathrm{iv}} - \alpha) \xrightarrow{d} \mathrm{N}\bigl(0, \frac{𝔼[Y _ {i1}^{2}(\Delta\varepsilon _ {i3})^{2}]}{(𝔼[Y _ {i1}\Delta Y _ {i2}])^{2}}\bigr)$ (which under stationary i.i.d. homoskedastic errors equals $\frac{2\sigma _ {\varepsilon}^{2}[\sigma _ {u}^{2}/(1-\alpha)^{2} + \sigma _ {\varepsilon}^{2}/(1-\alpha^{2})]}{[\sigma _ {\varepsilon}^{2}/(1+\alpha)]^{2}} = 2(1 + \alpha)^{2}\bigl[\frac{\sigma _ {u}^{2}/\sigma _ {\varepsilon}^{2}}{(1-\alpha)^{2}} + \frac{1}{1-\alpha^{2}}\bigr] \to \infty$ at rate $(1 - \alpha)^{-2}$ as ${\alpha \uparrow 1}$!). More generally, for stacked (17.87) ($T \ge p + 2$) with instrument vector $Z _ {it}^{\mathrm{AH}} := (Y _ {i,t-2}, \dots, Y _ {i,t-p-1}, \Delta X _ {it}^{\prime})^{\prime} \in ℝ^{p+k}$, $\widehat{\theta} _ {\mathrm{AH}} \xrightarrow{p} \theta$ and is $\sqrt{N}$-asymptotically normal whenever $\sum _ {t=p+2}^{T}𝔼[Z _ {it}^{\mathrm{AH}}\Delta\varepsilon _ {it}] = 𝟎$, $\sum _ {t=p+2}^{T}𝔼[Z _ {it}^{\mathrm{AH}}\Delta W _ {it}^{\prime}]$ is nonsingular, and fourth moments are finite.

**Note.** Derived via the sample linear representation immediately preceding the probability limit display. Section 17.38 Anderson-Hsiao Estimator. Source passage: Ch_17/Ch_17.md, lines 1915-1921; proof lines 1909-1913; manuscript p. 642.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/Dynamic.lean#L14-L70)

---

### Definition (17.39 Arellano-Bond one-step and two-step GMM estimators)

**Depends on:** Definition (17.10 first-differencing transformation and differenced estimator), Definition (17.36 dynamic panel autoregression model), Definition (17.38 Anderson-Hsiao IV estimator)

**Statement.**
It will be useful to first write the model in vector notation. Stack the differenced regressors ( $\Delta Y _ {i, t-1}, \ldots$, $\Delta Y _ {i, t-p}, \Delta X _ {i t}^{\prime}$ ) into a matrix $\Delta 𝑿 _ {i}$ and the coefficients into a vector $\theta$. We can write (17.87) as $\Delta 𝒀 _ {i}=$ $\Delta 𝑿 _ {i} \theta+\Delta \boldsymbol{\varepsilon} _ {i}$. Stacking all $N$ individuals this can be written as $\Delta 𝒀=\Delta 𝑿 \theta+\Delta \boldsymbol{\varepsilon}$.

For period $t=p+2$ we have $p+k$ valid instruments $\left[Y _ {i 1} \ldots, Y _ {i p}, \Delta X _ {i, p+2}\right]$. For period $t=p+3$ there are $p+1+k$ valid instruments $\left[Y _ {i 1} \ldots, Y _ {i p+1}, \Delta X _ {i, p+3}\right]$. For period $t=p+4$ there are $p+2+k$ instruments. In general, for any $t \geq p+2$ there are $t-2$ instruments [ $Y _ {i 1}, \ldots, Y _ {i, t-2}, \Delta X _ {i t}$ ]. Similarly to (17.53) we can define the instrument matrix for individual $i$ as

$$
    𝒁 _ {i}=\left[\begin{array}{cccc}
    {\left[Y _ {i 1}, \ldots, Y _ {i p}, \Delta X _ {i, p+2}^{\prime}\right]} & 0 & & 0 \cr
    0 & {\left[Y _ {i 1}, \ldots, Y _ {i, p+1}, \Delta X _ {i, p+3}^{\prime}\right]} & & 0 \cr
    & & \ddots & \cr
    0 & 0 & & {\left[Y _ {i 1}, Y _ {i 2}, \ldots, Y _ {i, T-2}, \Delta X _ {i, T}^{\prime}\right]}
    \end{array}\right] . \qquad (17.89)
$$

This is $(T-p-1) \times \ell$ where $\ell=k(T-p-1)+((T-2)(T-1)-(p-2)(p-1)) / 2$. This instrument matrix consists of all lagged values $Y _ {i, t-2}, Y _ {i, t-3}, \ldots$ which are available in the data set plus the differenced strictly exogenous regressors.

The $\ell$ moment conditions are

$$
    𝔼\left[𝒁 _ {i}^{\prime}\left(\Delta 𝒀 _ {i}-\Delta 𝑿 _ {i} \alpha\right)\right]=0 . \qquad (17.90)
$$

If $T\gt p+2$ then $\ell\gt p$ and the model is overidentified. Define the $\ell \times \ell$ covariance matrix for the moment conditions

$$
    \Omega=𝔼\left[𝒁 _ {i}^{\prime} \Delta \boldsymbol{\varepsilon} _ {i} \Delta \boldsymbol{\varepsilon} _ {i}^{\prime} 𝒁 _ {i}\right] .
$$

Let $𝒁$ denote $𝒁 _ {i}$ stacked into a $(T-p-1) N \times \ell$ matrix. The efficient GMM estimator of $\alpha$ is

$$
    \widehat{\alpha} _ {\mathrm{gmm}}=\left(\Delta 𝑿^{\prime} 𝒁 \Omega^{-1} 𝒁^{\prime} \Delta 𝑿\right)^{-1}\left(\Delta 𝑿^{\prime} 𝒁 \Omega^{-1} 𝒁^{\prime} \Delta 𝒀\right) .
$$

If the errors $\varepsilon _ {i t}$ are conditionally homoskedastic then

$$
    \Omega=𝔼\left[𝒁 _ {i}^{\prime} 𝑯 𝒁 _ {i}\right] \sigma _ {\varepsilon}^{2}
$$

where $𝑯$ is given in (17.31). In this case set

$$
    \widehat{\Omega} _ {1}=\sum _ {i=1}^{N} 𝒁 _ {i}^{\prime} 𝑯 𝒁 _ {i}
$$

as a (scaled) estimate of $\Omega$. Under these assumptions an asymptotically efficient GMM estimator is

$$
    \widehat{\alpha} _ {1}=\left(\Delta 𝑿^{\prime} 𝒁 \widehat{\Omega} _ {1}^{-1} 𝒁^{\prime} \Delta 𝑿\right)^{-1}\left(\Delta 𝑿^{\prime} 𝒁 \widehat{\Omega} _ {1}^{-1} 𝒁^{\prime} \Delta 𝒀\right) . \qquad (17.91)
$$

Estimator (17.91) is known as the **one-step Arellano-Bond GMM estimator**.

Under the assumption that the error $\varepsilon _ {i t}$ is homoskedastic and serially uncorrelated, a classical covariance matrix estimator for $\widehat{\alpha} _ {1}$ is

$$
    \widehat{𝑽} _ {1}^{0}=\left(\Delta 𝑿^{\prime} 𝒁 \widehat{\Omega} _ {1}^{-1} 𝒁^{\prime} \Delta 𝑿\right)^{-1} \widehat{\sigma} _ {\varepsilon}^{2} \qquad (17.92)
$$

where $\widehat{\sigma} _ {\varepsilon}^{2}$ is the sample variance of the one-step residuals $\widehat{\boldsymbol{\varepsilon}} _ {i}=\Delta 𝒀 _ {i}-\Delta 𝑿 _ {i} \widehat{\alpha}$. A covariance matrix estimator which is robust to violation of these assumptions is

$$
    \widehat{𝑽} _ {1}=\left(\Delta 𝑿^{\prime} 𝒁 \widehat{\Omega} _ {1}^{-1} 𝒁^{\prime} \Delta 𝑿\right)^{-1}\left(\Delta 𝑿^{\prime} 𝒁 \widehat{\Omega} _ {1}^{-1} 𝒁^{\prime} \widehat{\Omega} _ {2} 𝒁 \widehat{\Omega} _ {1}^{-1} 𝒁^{\prime} \Delta 𝑿\right)\left(\Delta 𝑿^{\prime} 𝒁 \widehat{\Omega} _ {1}^{-1} 𝒁^{\prime} \Delta 𝑿\right)^{-1} \qquad (17.93)
$$

where

$$
    \widehat{\Omega} _ {2}=\sum _ {i=1}^{N} 𝒁 _ {i}^{\prime} \widehat{\boldsymbol{\varepsilon}} _ {i} \widehat{\boldsymbol{\varepsilon}} _ {i}^{\prime} 𝒁 _ {i}
$$

is a (scaled) cluster-robust estimator of $\Omega$ using the one-step residuals.

An asymptotically efficient two-step GMM estimator which allows heterskedasticity is

$$
    \widehat{\alpha} _ {2}=\left(\Delta 𝑿^{\prime} 𝒁 \widehat{\Omega} _ {2}^{-1} 𝒁^{\prime} \Delta 𝑿\right)^{-1}\left(\Delta 𝑿^{\prime} 𝒁 \widehat{\Omega} _ {2}^{-1} 𝒁^{\prime} \Delta 𝒀\right) . \qquad (17.94)
$$

Estimator (17.94) is known as the **two-step Arellano-Bond GMM estimator**. An appropriate robust covariance matrix estimator for $\widehat{\alpha} _ {2}$ is

$$
    \widehat{𝑽} _ {2}=\left(\Delta 𝑿^{\prime} 𝒁 \widehat{\Omega} _ {2}^{-1} 𝒁^{\prime} \Delta 𝑿\right)^{-1}\left(\Delta 𝑿^{\prime} 𝒁 \widehat{\Omega} _ {2}^{-1} 𝒁^{\prime} \widehat{\Omega} _ {3} 𝒁 \widehat{\Omega} _ {2}^{-1} 𝒁^{\prime} \Delta 𝑿\right)\left(\Delta 𝑿^{\prime} 𝒁 \widehat{\Omega} _ {2}^{-1} 𝒁^{\prime} \Delta 𝑿\right)^{-1} \qquad (17.95)
$$

where

$$
    \widehat{\Omega} _ {3}=\sum _ {i=1}^{N} 𝒁 _ {i}^{\prime} \widehat{\boldsymbol{\varepsilon}} _ {i} \widehat{\boldsymbol{\varepsilon}} _ {i}^{\prime} 𝒁 _ {i}
$$

is a (scaled) cluster-robust estimator of $\Omega$ using the two-step residuals $\widehat{\boldsymbol{\varepsilon}} _ {i}=\Delta 𝒀 _ {i}-\Delta 𝑿 _ {i} \widehat{\alpha} _ {2}$. Asymptotically, $\widehat{𝑽} _ {2}$ is equivalent to

$$
    \widetilde{𝑽} _ {2}=\left(\Delta 𝑿^{\prime} 𝒁 \widehat{\Omega} _ {2}^{-1} 𝒁^{\prime} \Delta 𝑿\right)^{-1} . \qquad (17.96)
$$

The GMM estimator can be iterated until convergence to produce an iterated GMM estimator.

**Referenced equations:**

$$
    𝑯=𝑫 _ {i} 𝑫 _ {i}^{\prime}=\left(\begin{array}{cccc}
    2 & -1 & 0 & 0 \cr
    -1 & 2 & \ddots & 0 \cr
    0 & \ddots & \ddots & -1 \cr
    0 & 0 & -1 & 2
    \end{array}\right) . \qquad (17.31)
$$

$$
    \overline{𝑿} _ {i}=\left(\begin{array}{cccc}
    \dot{X} _ {i 1}^{\prime} & 0 & \cdots & 0 \cr
    \vdots & \dot{X} _ {i 2}^{\prime} & & \vdots \cr
    0 & 0 & \cdots & \dot{X} _ {i T}^{\prime}
    \end{array}\right) . \qquad (17.53)
$$

$$
    \Delta Y _ {i t}=\alpha _ {1} \Delta Y _ {i, t-1}+\alpha _ {2} \Delta Y _ {i, t-2}+\cdots+\alpha _ {p} \Delta Y _ {i, t-p}+\Delta X _ {i t}^{\prime} \beta+\Delta \varepsilon _ {i t} . \qquad (17.87)
$$

**Note (printed slip).** Before equation (17.89), 'there are $t - 2$ instruments $[Y _ {i1}, \ldots, Y _ {i,t-2}, \Delta X _ {it}]$' omits $+ k$ (there are $t - 2 + k$ instruments), and after (17.89) the instrument count $\ell$ prints $-(p - 2)(p - 1)$ instead of $-p(p - 1)$ inside the numerator (which differs for $p \geq 2$).

**Note (printed slip).** Equations (17.90), (17.91), and (17.94) write $\alpha$, $\widehat{\alpha} _ {1}$, and $\widehat{\alpha} _ {2}$ for the full parameter vector denoted $\theta$ in the stacked equation $\Delta 𝒀 _ {i} = \Delta 𝑿 _ {i} \theta + \Delta \boldsymbol{\varepsilon} _ {i}$.

**Note (printed slip).** In the robust covariance formulas (17.93) and (17.95), the middle factors print $𝒁^{\prime} \widehat{\Omega} _ {2} 𝒁$ and $𝒁^{\prime} \widehat{\Omega} _ {3} 𝒁$, which are non-conformable because $\widehat{\Omega} _ {2}$ and $\widehat{\Omega} _ {3}$ are already $\ell \times \ell$; read $\widehat{\Omega} _ {2}$ and $\widehat{\Omega} _ {3}$ without the surrounding $𝒁^{\prime} \cdots 𝒁$.

**Note (addendum).** Mathematical completion: Beyond the three slip notes (instrument count $\ell = k(T - p - 1) + \frac{(T - 2)(T - 1) - p(p - 1)}{2}$, full parameter vector $\theta = (\alpha _ {1}, \dots, \alpha _ {p}, \beta^{\prime})^{\prime}$ in (17.90)–(17.91) and (17.94), and dropping the non-conformable $𝒁^{\prime}\cdots 𝒁$ around $\widehat{\boldsymbol{\Omega}} _ {2}$ and $\widehat{\boldsymbol{\Omega}} _ {3}$ in (17.93) and (17.95)), four mathematical points are essential for Arellano and Bond (1991): (1) **Critical $\text{factor-of-}{2}$ variance scaling in (17.92)**: The text states that $\widehat{\sigma} _ {\varepsilon}^{2}$ in (17.92) is "the sample variance of the one-step residuals $\widehat{\boldsymbol{\varepsilon}} _ {i} = \Delta 𝒀 _ {i} - \Delta 𝑿 _ {i}\widehat{\theta} _ {1}$"; however, $\widehat{\boldsymbol{\varepsilon}} _ {i}$ estimates the **first-differenced** error $\Delta\boldsymbol{\varepsilon} _ {i}$ whose variance under spherical level errors is $\mathop{\mathrm{var}}\nolimits(\Delta\varepsilon _ {it}) = 2\sigma _ {\varepsilon}^{2}$ ($\mathop{\mathrm{var}}\nolimits(\Delta\boldsymbol{\varepsilon} _ {i}) = \sigma _ {\varepsilon}^{2}𝑯$)! Thus the raw sample variance of $\widehat{\boldsymbol{\varepsilon}} _ {i}$ converges to $2\sigma _ {\varepsilon}^{2}$, overstating $\widehat{𝑽} _ {1}^{0}$ by a factor of ${2}$ unless one defines $\widehat{\sigma} _ {\varepsilon}^{2} := \frac{1}{2N(T - p - 1)}\sum _ {i=1}^{N}\widehat{\boldsymbol{\varepsilon}} _ {i}^{\prime}\widehat{\boldsymbol{\varepsilon}} _ {i}$ or the GLS quadratic form $\frac{1}{N(T - p - 1) - (p + k)}\sum _ {i=1}^{N}\widehat{\boldsymbol{\varepsilon}} _ {i}^{\prime}𝑯^{-1}\widehat{\boldsymbol{\varepsilon}} _ {i}$! (2) *Existence, asymptotics, and strictly exogenous* $X$: Finite-sample invertibility requires $\widehat{\boldsymbol{\Omega}} _ {1} \gt 𝟎$, $\widehat{\boldsymbol{\Omega}} _ {2} \gt 𝟎$ (necessitating $N \ge \ell$, since $\mathop{\mathrm{rank}}\nolimits(\widehat{\boldsymbol{\Omega}} _ {2}) \le \min(\ell, N)$!), and $\mathop{\mathrm{rank}}\nolimits(𝒁^{\prime}\Delta 𝑿) = p + k$; note also that under *strict* exogeneity (17.17) the full regressor history $(X _ {i1}^{\prime}, \dots, X _ {iT}^{\prime})$ is valid in every row of (17.89), whereas (17.89) uses the parsimonious contemporaneous difference $\Delta X _ {it}^{\prime}$ (`xtabond`'s `ivstyle` option). Under i.i.d. individuals as $N \to \infty$ with $T \ge p + 2$ fixed, $𝔼[\varepsilon _ {it} \mid u _ {i}, Y _ {i1}, \dots, Y _ {i,t-1}, 𝑿 _ {i}] = 0$, $\mathop{\mathrm{rank}}\nolimits(𝔼[𝒁 _ {i}^{\prime}\Delta 𝑿 _ {i}]) = p + k$, $\boldsymbol{\Omega} = 𝔼[𝒁 _ {i}^{\prime}\Delta\boldsymbol{\varepsilon} _ {i}\Delta\boldsymbol{\varepsilon} _ {i}^{\prime}𝒁 _ {i}] \gt 𝟎$, and finite ${4}\text{th}$ moments, `Theorem 13.4` yields $\sqrt{N}(\widehat{\theta} _ {2} - \theta) \xrightarrow{d} \mathrm{N}(𝟎, (𝑸^{\prime}\boldsymbol{\Omega}^{-1}𝑸)^{-1})$ with $𝑸 := 𝔼[𝒁 _ {i}^{\prime}\Delta 𝑿 _ {i}]$. (3) **Arellano–Bond $\mathop{\mathrm{AR}}\nolimits(1)\text{/}\mathop{\mathrm{AR}}\nolimits(2)$ serial-correlation tests (Arellano and Bond (1991, pp. 281–282))**: Because validity of $Y _ {i,t-2}$ requires *zero* serial correlation in $\varepsilon _ {it}$, first-differenced errors $\Delta\varepsilon _ {it} = \varepsilon _ {it} - \varepsilon _ {i,t-1}$ **must** exhibit negative first-order autocorrelation ($\mathop{\mathrm{corr}}\nolimits(\Delta\varepsilon _ {it}, \Delta\varepsilon _ {i,t-1}) = -1/2$ under homoskedasticity) and **zero second-order autocorrelation** ($𝔼[\Delta\varepsilon _ {it}\Delta\varepsilon _ {i,t-2}] = 0$, whereas if $\varepsilon _ {it}$ is $\mathop{\mathrm{MA}}\nolimits(1)$ or $\mathop{\mathrm{AR}}\nolimits(1)$ then $𝔼[\Delta\varepsilon _ {it}\Delta\varepsilon _ {i,t-2}] \ne 0$)! Hence one tests $H _ {0}: 𝔼[\Delta\varepsilon _ {it}\Delta\varepsilon _ {i,t-2}] = 0$ via Arellano and Bond's standardized $m _ {2}$ statistic on $\sum _ {i=1}^{N}\sum _ {t=p+4}^{T}\widehat{\varepsilon} _ {i,t-2}\widehat{\varepsilon} _ {it} \xrightarrow{d} \mathrm{N}(0, 1)$ (requiring $T \ge p + 4$, e.g. $T \ge 5$ for $p = 1$, alongside the $J$-statistic $N^{-1}(\Delta 𝒀 - \Delta 𝑿\widehat{\theta} _ {2})^{\prime}𝒁(N^{-1}\widehat{\boldsymbol{\Omega}} _ {2})^{-1}𝒁^{\prime}(\Delta 𝒀 - \Delta 𝑿\widehat{\theta} _ {2}) \xrightarrow{d} \chi _ {\ell-(p+k)}^{2}$). (4) *Windmeijer SE correction and* $O(T^{2})$ *instrument proliferation*: In finite samples, plugging random one-step residuals into $\widehat{\boldsymbol{\Omega}} _ {2}$ makes conventional two-step variance (17.96) severely downward biased (Windmeijer (2005) supplies the first-order Taylor finite-sample correction), and because $\ell = O(T^{2})$ grows quadratically with $T$, using all available lags when $T$ is moderate overfits $\widehat{\boldsymbol{\Omega}} _ {2}$ (singular once $\ell \gt N$!) and drives $J$-test $p$-values spuriously toward ${1}$, motivating lag truncation $\lbrace t - 2, \dots, t - L\rbrace$ or collapsed instruments (Roodman (2009)).

**Note.** Section 17.39 Arellano-Bond Estimator. Source passage: Ch_17/Ch_17.md, lines 1931-2028; manuscript p. 642-644.

**Note (references).** (1) Arellano, Manuel and Stephen Bond (1991): “Some tests of specification for panel data: Monte Carlo evidence and an application to employment equations,” *Review of Economic Studies*, 58, 277-297. · [DOI 10.2307/2297968](https://doi.org/10.2307/2297968) (2) Roodman, David (2009): “How to do xtabond2: An introduction to difference and system GMM in Stata,” *The Stata Journal*, 9, 86-136. · [DOI 10.1177/1536867x0900900106](https://doi.org/10.1177/1536867x0900900106) (3) Windmeijer, Frank (2005): “A finite sample correction for the variance of linear efficient two-step GMM estimators”, *Journal of Econometrics*, 126, 25-51. · [DOI 10.1016/j.jeconom.2004.02.005](https://doi.org/10.1016/j.jeconom.2004.02.005)

---

### Result (17.40 weak-instrument reduced-form coefficient in Anderson-Hsiao Eq. 17.97)

**Depends on:** Result (17.36 stationary representation and conditional moments of panel AR(1)), Definition (17.38 Anderson-Hsiao IV estimator)

**Regime.** stationary panel AR(1) model (17.82)-(17.83) with &#124;alpha&#124; < 1, E[u_i^2] = sigma_u^2, and E[varepsilon\_{it}^2] = sigma_varepsilon^2

**Delivers.** closed-form projection slope (17.97) of Delta Y\_{i,t-1} on Y\_{i,t-2} showing identification failure as alpha -> 1 or sigma_u^2 / sigma_varepsilon^2 -> infinity

**Statement.**

$$
    \gamma=(\alpha-1)\left(\frac{k}{k+\sigma _ {u}^{2} / \sigma _ {\varepsilon}^{2}}\right) \qquad (17.97)
$$

where $k=(1-\alpha) /(1+\alpha)$.

The Anderson-Hsiao instrument $Y _ {i, t-2}$ is weak if $\gamma$ is close to zero. From (17.97) we see that $\gamma=0$ when either $\alpha=1$ (a unit root) or $\sigma _ {u}^{2} / \sigma _ {\varepsilon}^{2}=\infty$ (the idiosyncratic effect is small relative to the individual-specific effect). In either case the coefficient $\alpha$ is not identified. We know from our earlier study of the weak instruments problem (Section 12.36) that when $\gamma$ is close to zero then $\alpha$ is weakly identified and the estimators will perform poorly. This means that when the autoregressive coefficient $\alpha$ is large or the individual-specific effect dominates the idiosyncratic effect these estimators will be weakly identified, have poor performance, and conventional inference methods will be misleading. Since the value of $\alpha$ and the relative variances are unknown a priori this means that we should generically treat this class of estimators as weakly identified.

**Referenced equations:**

$$
    Y _ {i t}=\sum _ {j=0}^{\infty} \alpha^{j}\left(u _ {i}+\varepsilon _ {i t}\right)=(1-\alpha)^{-1} u _ {i}+\sum _ {j=0}^{\infty} \alpha^{j} \varepsilon _ {i, t-j} . \qquad (17.83)
$$

**Proof.**
Blundell and Bond (1998) pointed out that the Anderson-Hsiao and Arellano-Bond estimators suffer from weak instruments. This can be seen easiest in the AR(1) model with the Anderson-Hsiao estimator which uses $Y _ {i, t-2}$ as an instrument for $\Delta Y _ {i, t-1}$. The reduced form equation for $\Delta Y _ {i t-1}$ is

$$
    \Delta Y _ {i, t-1}=Y _ {i, t-2} \gamma+v _ {i t} .
$$

The reduced form coefficient $\gamma$ is defined by projection. Using $\Delta Y _ {i, t-1}=(\alpha-1) Y _ {i, t-2}+u _ {i}+\varepsilon _ {i, t-1}$ and $𝔼\left[Y _ {i t-2} \varepsilon _ {i, t-1}\right]=0$ we calculate that

$$
    \gamma=\frac{𝔼\left[Y _ {i, t-2} \Delta Y _ {i, t-1}\right]}{𝔼\left[Y _ {i t-2}^{2}\right]}=(\alpha-1)+\frac{𝔼\left[Y _ {i, t-2} u _ {i}\right]}{𝔼\left[Y _ {i, t-2}^{2}\right]} .
$$

Assuming stationarity so that (17.83) holds,

$$
    𝔼\left[Y _ {i, t-2} u _ {i}\right]=𝔼\left[\left(\frac{u _ {i}}{1-\alpha}+\sum _ {j=0}^{\infty} \alpha^{j} \varepsilon _ {i, t-2-j}\right) u _ {i}\right]=\frac{\sigma _ {u}^{2}}{1-\alpha}
$$

and

$$
    𝔼\left[Y _ {i, t-2}^{2}\right]=𝔼\left[\left(\frac{u _ {i}}{1-\alpha}+\sum _ {j=0}^{\infty} \alpha^{j} \varepsilon _ {i t-2-j}\right)^{2}\right]=\frac{\sigma _ {u}^{2}}{(1-\alpha)^{2}}+\frac{\sigma _ {\varepsilon}^{2}}{\left(1-\alpha^{2}\right)}
$$

where $\sigma _ {u}^{2}=𝔼\left[u _ {i}^{2}\right]$ and $\sigma _ {\varepsilon}^{2}=𝔼\left[\varepsilon _ {i t}^{2}\right]$. Using these expressions and a fair amount of algebra, Blundell and Bond (1998) found that the reduced form coefficient equals

**Note (addendum).** Mathematical completion (complete skipped algebra for (17.97) and comparison with lag-difference $\Delta Y _ {i,t-2}$): Assume (17.82)–(17.83) with ${\vert\alpha\vert \lt 1}$, $\sigma _ {\varepsilon}^{2} \gt 0$, $\sigma _ {u}^{2} \ge 0$, $𝔼[u _ {i}\varepsilon _ {is}] = 0$ ($\forall s$), and $𝔼[\varepsilon _ {is}\varepsilon _ {it}] = 0$ ($s \ne t$). (1) *Skipped algebra from* $\gamma = (\alpha - 1) + \frac{𝔼[Y _ {i,t-2}u _ {i}]}{𝔼[Y _ {i,t-2}^{2}]}$ *to (17.97) (Blundell and Bond (1998, Section 2.1))*: Using $1 - \alpha^{2} = (1 - \alpha)(1 + \alpha)$ and setting $k := \frac{1 - \alpha}{1 + \alpha} \gt 0$ and $\lambda := \frac{\sigma _ {u}^{2}}{\sigma _ {\varepsilon}^{2}} \ge 0$, write $𝔼[Y _ {i,t-2}^{2}] = \frac{\sigma _ {u}^{2}}{(1 - \alpha)^{2}} + \frac{\sigma _ {\varepsilon}^{2}}{(1 - \alpha)(1 + \alpha)} = \frac{\sigma _ {\varepsilon}^{2}}{(1 - \alpha)^{2}}\bigl[\frac{\sigma _ {u}^{2}}{\sigma _ {\varepsilon}^{2}} + \frac{1 - \alpha}{1 + \alpha}\bigr] = \frac{\sigma _ {\varepsilon}^{2}}{(1 - \alpha)^{2}}(\lambda + k) \gt 0$. Dividing $𝔼[Y _ {i,t-2}u _ {i}] = \frac{\sigma _ {u}^{2}}{1 - \alpha}$ by $𝔼[Y _ {i,t-2}^{2}]$ cancels $\sigma _ {\varepsilon}^{2}/(1 - \alpha)$ to yield $\frac{𝔼[Y _ {i,t-2}u _ {i}]}{𝔼[Y _ {i,t-2}^{2}]} = \frac{(1 - \alpha)\lambda}{\lambda + k}$. Adding $(\alpha - 1)$ gives $\gamma = (\alpha - 1) + (1 - \alpha)\frac{\lambda}{\lambda + k} = (\alpha - 1)\bigl(1 - \frac{\lambda}{\lambda + k}\bigr) = (\alpha - 1)\bigl(\frac{k}{k + \lambda}\bigr) = (\alpha - 1)\bigl(\frac{k}{k + \sigma _ {u}^{2}/\sigma _ {\varepsilon}^{2}}\bigr)$, establishing (17.97)! Even more transparently, the *population first-stage partial* $R^{2}$ of $\Delta Y _ {i,t-1}$ on $Y _ {i,t-2}$ is $R _ {\mathrm{FS}}^{2} = \frac{(𝔼[Y _ {i,t-2}\Delta Y _ {i,t-1}])^{2}}{𝔼[Y _ {i,t-2}^{2}]𝔼[(\Delta Y _ {i,t-1})^{2}]} = \frac{[\sigma _ {\varepsilon}^{2}/(1+\alpha)]^{2}}{\bigl[\frac{\sigma _ {\varepsilon}^{2}}{(1-\alpha)^{2}}(\lambda + k)\bigr]\bigl[\frac{2\sigma _ {\varepsilon}^{2}}{1+\alpha}\bigr]} = \frac{(1 - \alpha)^{2}}{2(1 + \alpha)(k + \lambda)} = \frac{(1 + \alpha)k^{2}}{2(k + \sigma _ {u}^{2}/\sigma _ {\varepsilon}^{2})}$, which vanishes at **quadratic** rate $O((1 - \alpha)^{2})$ when $\sigma _ {u}^{2} \gt 0$ as ${\alpha \uparrow 1}$ (and at linear rate $\frac{1 - \alpha}{2}$ even when $\sigma _ {u}^{2} = 0$!). (2) *Comparison with lag-difference instrument* $\Delta Y _ {i,t-2}$: If one instruments $\Delta Y _ {i,t-1}$ with $\Delta Y _ {i,t-2}$ instead of $Y _ {i,t-2}$, $u _ {i}$ drops out of *both* variables, giving projection slope $\gamma _ {\Delta} = \frac{𝔼[\Delta Y _ {i,t-2}\Delta Y _ {i,t-1}]}{𝔼[(\Delta Y _ {i,t-2})^{2}]} = -\frac{1 - \alpha}{2}$ and $R _ {\mathrm{FS},\Delta}^{2} = \frac{1}{4}(1 - \alpha)^{2}$, which avoids $\sigma _ {u}^{2}/\sigma _ {\varepsilon}^{2} \to \infty$ degradation but **still vanishes as ${\alpha \to 1}$**—proving that *any* difference-equation GMM estimator (Section 17.39) becomes weakly identified near a unit root!

**Note.** Derived in the preceding paragraphs by evaluating $𝔼[Y _ {i,t-2} u _ i]$ and $𝔼[Y _ {i,t-2}^2]$ under the stationary representation (17.83). Section 17.40 Weak Instruments. Source passage: Ch_17/Ch_17.md, lines 2066-2072; proof lines 2040-2064; manuscript p. 644-645.

**Note (references).** (1) Blundell, Richard and Stephen Bond (1998): “Initial conditions and moment restrictions in dynamic panel data models,” *Journal of Econometrics*, 87, 115-143. · [DOI 10.1016/s0304-4076(98)00009-8](https://doi.org/10.1016/s0304-4076%2898%2900009-8)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/Dynamic.lean#L72-L113)

---

[Previous part](part_10.md) · [Next part](part_12.md)
