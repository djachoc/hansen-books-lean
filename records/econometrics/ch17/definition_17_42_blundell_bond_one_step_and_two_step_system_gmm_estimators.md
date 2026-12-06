[Econometrics: records](../README.md) / [`ch17`](README.md)

### Definition (17.42 Blundell-Bond one-step and two-step system GMM estimators)

**Depends on:** Definition (17.39 Arellano-Bond one-step and two-step GMM estimators), Definition 17.2

**Statement.**
Now consider the full model (17.81) with predetermined regressors. Consider the assumption that the regressors have constant correlation with the individual effect

$$
    𝔼\left[X _ {i t} u _ {i}\right]=𝔼\left[X _ {i s} u _ {i}\right]
$$

for all $s$. This implies

$$
    𝔼\left[\Delta X _ {i t} u _ {i}\right]=0 \qquad (17.102)
$$

which means that the differenced predetermined regressors $\Delta X _ {i t}$ can also be used as instruments for the level equation.

Using (17.100) and (17.102) Blundell and Bond propose the following moment conditions for GMM estimation

$$
    \begin{gathered}
    𝔼\left[\Delta Y _ {i, t-1}\left(Y _ {i t}-\alpha _ {1} Y _ {i, t-1}-\cdots-\alpha _ {p} Y _ {i, t-p}-X _ {i t}^{\prime} \beta\right)\right]=0  \qquad (17.103)
    \end{gathered}
$$

$$
    \begin{gathered}
    𝔼\left[\Delta X _ {i, t}\left(Y _ {i t}-\alpha _ {1} Y _ {i, t-1}-\cdots-\alpha _ {p} Y _ {i, t-p}-X _ {i t}^{\prime} \beta\right)\right]=0 \qquad (17.104)
    \end{gathered}
$$

for $t=p+2, \ldots, T$. Notice that these are for the levels (undifferenced) equation while the Arellano-Bond (17.90) moments are for the differenced equation (17.87). We can write (17.103)-(17.104) in vector notation if we set $𝒁 _ {2 i}=\mathop{\mathrm{diag}}\nolimits\left(\Delta Y _ {i 2}, \ldots, \Delta Y _ {i T-1}, \Delta X _ {i 3}, \ldots, \Delta X _ {i T}\right)$. Then (17.103)-(17.104) equals

$$
    𝔼\left[𝒁 _ {2 i}\left(𝒀 _ {i}-𝑿 _ {i} \theta\right)\right]=0 . \qquad (17.105)
$$

Blundell and Bond proposed combining the $\ell$ Arellano-Bond moments with the levels moments. This can be done by stacking the moment conditions (17.90) and (17.105). Recall from Section 17.39 the variables $\Delta 𝒀 _ {i}, \Delta 𝑿 _ {i}$, and $𝒁 _ {i}$. Define the stacked variables $\overline{𝒀} _ {i}=\left(\Delta 𝒀 _ {i}^{\prime}, 𝒀 _ {i}^{\prime}\right)^{\prime}, \overline{𝑿} _ {i}=\left(\Delta 𝑿 _ {i}^{\prime}, 𝑿 _ {i}^{\prime}\right)^{\prime}$ and $\overline{𝒁} _ {i}=$ $\mathop{\mathrm{diag}}\nolimits\left(𝒁 _ {i}, 𝒁 _ {2 i}\right)$. The stacked moment conditions are

$$
    𝔼\left[\overline{𝒁} _ {i}\left(\overline{𝒀} _ {i}-\overline{𝑿} _ {i} \theta\right)\right]=0 .
$$

The Blundell-Bond estimator is found by applying GMM to this equation. They call this a systems GMM estimator. Let $\overline{𝒀}, \overline{𝑿}$, and $\overline{𝒁}$ denote $\overline{𝒀} _ {i}, \overline{𝑿} _ {i}$, and $\overline{𝒁} _ {i}$ stacked into matrices. Define $\overline{𝑯}=\mathop{\mathrm{diag}}\nolimits\left(𝑯, 𝑰 _ {T-2}\right)$ where $𝑯$ is from (17.31) and set

$$
    \widehat{\Omega} _ {1}=\sum _ {i=1}^{N} \overline{𝒁} _ {i}^{\prime} \overline{𝑯} \overline{𝒁} _ {i} .
$$

The **Blundell-Bond one-step GMM estimator** is

$$
    \widehat{\theta} _ {1}=\left(\overline{𝑿}^{\prime} \overline{𝒁} \widehat{\Omega} _ {1}^{-1} \overline{𝒁}^{\prime} \overline{𝑿}\right)^{-1}\left(\overline{𝑿}^{\prime} \overline{𝒁} \widehat{\Omega} _ {1}^{-1} \overline{𝒁}^{\prime} \overline{𝒀}\right) . \qquad (17.106)
$$

The systems residuals are $\widehat{\boldsymbol{\varepsilon}} _ {i}=\overline{𝒀} _ {i}-\overline{𝑿} _ {i} \widehat{\theta} _ {1}$. A robust covariance matrix estimator is

$$
    \widehat{𝑽} _ {1}=\left(\overline{𝑿}^{\prime} \overline{𝒁} \widehat{\Omega} _ {1}^{-1} \overline{𝒁}^{\prime} \overline{𝑿}\right)^{-1}\left(\overline{𝑿}^{\prime} \overline{𝒁} \widehat{\Omega} _ {1}^{-1} \overline{𝒁}^{\prime} \widehat{\Omega} _ {2} \overline{𝒁} \widehat{\Omega} _ {1}^{-1} \overline{𝒁}^{\prime} \overline{𝑿}\right)\left(\overline{𝑿}^{\prime} \overline{𝒁} \widehat{\Omega} _ {1}^{-1} \overline{𝒁}^{\prime} \overline{𝑿}\right)^{-1} \qquad (17.107)
$$

where

$$
    \widehat{\Omega} _ {2}=\sum _ {i=1}^{N} \overline{𝒁} _ {i}^{\prime} \widehat{\boldsymbol{\varepsilon}} _ {i} \widehat{\boldsymbol{\varepsilon}} _ {i}^{\prime} \overline{𝒁} _ {i} .
$$

The **Blundell-Bond two-step GMM estimator** is

$$
    \widehat{\theta} _ {2}=\left(\overline{𝑿}^{\prime} \overline{𝒁} \widehat{\Omega} _ {2}^{-1} \overline{𝒁}^{\prime} \overline{𝑿}\right)^{-1}\left(\overline{𝑿}^{\prime} \overline{𝒁} \widehat{\Omega} _ {2}^{-1} \overline{𝒁}^{\prime} \overline{𝒀}\right) . \qquad (17.108)
$$

The two-step systems residuals are $\widehat{\boldsymbol{\varepsilon}} _ {i}=\overline{𝒀} _ {i}-\overline{𝑿} _ {i} \widehat{\theta} _ {2}$. A robust covariance matrix estimator is

$$
    \widehat{𝑽} _ {2}=\left(\overline{𝑿}^{\prime} \overline{𝒁} \widehat{\Omega} _ {2}^{-1} \overline{𝒁}^{\prime} \overline{𝑿}\right)^{-1}\left(\overline{𝑿}^{\prime} \overline{𝒁} \widehat{\Omega} _ {2}^{-1} \overline{𝒁}^{\prime} \widehat{\Omega} _ {3} \overline{𝒁} \widehat{\Omega} _ {2}^{-1} \overline{𝒁}^{\prime} \overline{𝑿}\right)\left(\overline{𝑿}^{\prime} \overline{𝒁} \widehat{\Omega} _ {2}^{-1} \overline{𝒁}^{\prime} \overline{𝑿}\right)^{-1} \qquad (17.109)
$$

where

$$
    \widehat{\Omega} _ {3}=\sum _ {i=1}^{N} \overline{𝒁} _ {i}^{\prime} \widehat{\boldsymbol{\varepsilon}} _ {i} \widehat{\boldsymbol{\varepsilon}} _ {i}^{\prime} \overline{𝒁} _ {i} .
$$

Asymptotically, $\widehat{𝑽} _ {2}$ is equivalent to

$$
    \widetilde{𝑽} _ {2}=\left(\overline{𝑿}^{\prime} \overline{𝒁} \widehat{\Omega} _ {2}^{-1} \overline{𝒁}^{\prime} \overline{𝑿}\right)^{-1} . \qquad (17.110)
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
    Y _ {i t}=\alpha _ {1} Y _ {i, t-1}+\cdots+\alpha _ {p} Y _ {i, t-p}+X _ {i t}^{\prime} \beta+u _ {i}+\varepsilon _ {i t} . \qquad (17.81)
$$

$$
    \Delta Y _ {i t}=\alpha _ {1} \Delta Y _ {i, t-1}+\alpha _ {2} \Delta Y _ {i, t-2}+\cdots+\alpha _ {p} \Delta Y _ {i, t-p}+\Delta X _ {i t}^{\prime} \beta+\Delta \varepsilon _ {i t} . \qquad (17.87)
$$

$$
    𝔼\left[𝒁 _ {i}^{\prime}\left(\Delta 𝒀 _ {i}-\Delta 𝑿 _ {i} \alpha\right)\right]=0 . \qquad (17.90)
$$

$$
    𝔼\left[\Delta Y _ {i t-1} u _ {i}\right]=0 . \qquad (17.100)
$$

**Note (printed slip).** Equation (17.105) and the stacked moment display omit transpose primes on $𝒁 _ {2 i}$ and $\overline{𝒁} _ {i}$; read $𝔼[𝒁 _ {2 i}^{\prime}(𝒀 _ {i} - 𝑿 _ {i} \theta)] = 0$ and $𝔼[\overline{𝒁} _ {i}^{\prime}(\overline{𝒀} _ {i} - \overline{𝑿} _ {i} \theta)] = 0$.

**Note (printed slip).** In $\overline{𝑯} = \mathop{\mathrm{diag}}\nolimits(𝑯, 𝑰 _ {T-2})$, the identity block has dimension $T - p - 1$ for general autoregressive order $p$ (matching $T - 2$ when $p = 1$).

**Note (printed slip).** In the robust covariance formulas (17.107) and (17.109), the middle factors print non-conformable $\overline{𝒁}^{\prime} \widehat{\Omega} _ {2} \overline{𝒁}$ and $\overline{𝒁}^{\prime} \widehat{\Omega} _ {3} \overline{𝒁}$; read $\widehat{\Omega} _ {2}$ and $\widehat{\Omega} _ {3}$ without the surrounding $\overline{𝒁}^{\prime} \cdots \overline{𝒁}$.

**Note (addendum).** Mathematical completion: In addition to the three slip notes (missing transposes $𝒁 _ {2i}^{\prime}$ and $\overline{𝒁} _ {i}^{\prime}$, identity block $𝑰 _ {T-p-1}$ in $\overline{𝑯}$, and dropping $\overline{𝒁}^{\prime}\cdots\overline{𝒁}$ in (17.107) and (17.109)), four structural properties are vital for Lean 4 formalization of Blundell and Bond (1998) and Arellano and Bover (1995): (1) *Conformable block structure of* $𝒁 _ {2i}$*, general* $p \ge 1$ *initial conditions, and intercept*: For the $(T - p - 1)$ stacked level equations $t = p + 2, \dots, T$, row $r = t - p - 1$ has ${1} + k$ (or $p + k$, or ${2} + k$ with an intercept ${1}$—which **must** be included whenever $𝔼[u _ {i}] \ne 0$ or variables are uncentered!) instruments $[\Delta Y _ {i,t-1}, \Delta X _ {it}^{\prime}] \in ℝ^{1 \times (1+k)}$, so $𝒁 _ {2i} = \mathop{\mathrm{diag}}\nolimits([\Delta Y _ {i,p+1}, \Delta X _ {i,p+2}^{\prime}], \dots, [\Delta Y _ {i,T-1}, \Delta X _ {iT}^{\prime}]) \in ℝ^{(T-p-1) \times (T-p-1)(1+k)}$ (rather than a ${2}(T - 2)$-row diagonal matrix separating $\Delta Y$ and $\Delta X$); for $p \ge 2$, validity of (17.103) additionally requires all $p$ initial deviations $(Y _ {i1} - \mu _ {i}, \dots, Y _ {ip} - \mu _ {i})$ ($\mu _ {i} := (1 - \sum _ {j=1}^{p}\alpha _ {j})^{-1}(u _ {i} + 𝔼[X _ {it} \mid u _ {i}]^{\prime}\beta)$ under mean-stationary $X _ {i t}$) to be uncorrelated with $u _ {i}$ plus $𝔼[\Delta X _ {is}u _ {i}] = 𝟎$ ((17.102)). (2) **Why only ONE lag $\Delta Y _ {i,t-1}$ (and $\Delta X _ {it}$) is included per level period $t$**: Why not include earlier differences $\Delta Y _ {i,t-2}, \dots, \Delta Y _ {i2}$ in row $t$ of $𝒁 _ {2i}$? Because for any $s \le t - 2$, $\Delta Y _ {is} = Y _ {is} - Y _ {i,s-1}$ and the level-equation error can be rewritten via (17.89): $𝔼[\Delta Y _ {is}e _ {it}] - 𝔼[\Delta Y _ {is}e _ {i,t-1}] = 𝔼[(Y _ {is} - Y _ {i,s-1})\Delta\varepsilon _ {it}] = 0$ is **already a linear combination of the Arellano–Bond difference moments (17.90)** together with the $\text{period-}(t - 1)$ level moment $𝔼[\Delta Y _ {i,t-2}e _ {i,t-1}] = 0$ (Blundell and Bond (1998, Section 3)), so adding deeper lagged differences in $𝒁 _ {2i}$ would make $\overline{𝒁} _ {i}$ collinear and $\boldsymbol{\Omega}$ singular! (3) *Why system GMM cures the* ${\alpha \to 1}$ *weak-IV problem*: In the AR(1) level equation $Y _ {i3} = \alpha Y _ {i2} + u _ {i} + \varepsilon _ {i3}$ under stationarity ((17.83)), the reduced-form projection of $Y _ {i2}$ on the level instrument $\Delta Y _ {i2}$ has slope $\frac{𝔼[\Delta Y _ {i2}Y _ {i2}]}{𝔼[(\Delta Y _ {i2})^{2}]} = \frac{𝔼[\Delta Y _ {i2}(\xi _ {i2} + (1-\alpha)^{-1}u _ {i})]}{𝔼[(\Delta Y _ {i2})^{2}]} = \frac{\sigma _ {\varepsilon}^{2}/(1 + \alpha)}{2\sigma _ {\varepsilon}^{2}/(1 + \alpha)} = \frac{1}{2} \ne 0$—**completely independent of both $\alpha \in (-1, 1)$ and $\sigma _ {u}^{2}/\sigma _ {\varepsilon}^{2}$** (Blundell and Bond (1998, Eq. 3.4)), remaining strongly relevant even as ${\alpha \uparrow 1}$! (4) *Why* $\overline{𝑯} = \mathop{\mathrm{diag}}\nolimits(𝑯, 𝑰 _ {T-p-1})$ *is only a working one-step matrix*: Because the true stacked error $\overline{𝒆} _ {i} = (\Delta\boldsymbol{\varepsilon} _ {i}^{\prime}, (𝟏u _ {i} + \boldsymbol{\varepsilon} _ {i,\mathrm{lev}})^{\prime})^{\prime}$ has $\mathop{\mathrm{var}}\nolimits(𝟏u _ {i} + \boldsymbol{\varepsilon} _ {i,\mathrm{lev}}) = \sigma _ {u}^{2}𝟏𝟏^{\prime} + \sigma _ {\varepsilon}^{2}𝑰$ and nonzero cross-covariance $\mathop{\mathrm{cov}}\nolimits(\Delta\boldsymbol{\varepsilon} _ {i}, 𝟏u _ {i} + \boldsymbol{\varepsilon} _ {i,\mathrm{lev}}) \ne 𝟎$, $\overline{𝑯}$ is *not* proportional to $\mathop{\mathrm{var}}\nolimits(\overline{𝒆} _ {i})$ even under homoskedastic spherical errors whenever $\sigma _ {u}^{2} \gt 0$, so one-step system GMM **always** requires the cluster-robust sandwich covariance (17.107) (and two-step (17.108) achieves asymptotic efficiency under `Theorem 13.4`, with Windmeijer (2005) finite-sample SE correction).

**Note.** Section 17.42 Blundell-Bond Estimator. Source passage: Ch_17/Ch_17.md, lines 2200-2288; manuscript p. 647-648.

**Note (references).** (1) Arellano, Manuel and Olympia Bover (1995): “Another look at the instrumental variable estimation of error-components models,” *Journal of Econometrics*, 68, 29-51. · [DOI 10.1016/0304-4076(94)01642-d](https://doi.org/10.1016/0304-4076%2894%2901642-d) (2) Blundell, Richard and Stephen Bond (1998): “Initial conditions and moment restrictions in dynamic panel data models,” *Journal of Econometrics*, 87, 115-143. · [DOI 10.1016/s0304-4076(98)00009-8](https://doi.org/10.1016/s0304-4076%2898%2900009-8) (3) Windmeijer, Frank (2005): “A finite sample correction for the variance of linear efficient two-step GMM estimators”, *Journal of Econometrics*, 126, 25-51. · [DOI 10.1016/j.jeconom.2004.02.005](https://doi.org/10.1016/j.jeconom.2004.02.005)
