[Econometrics: records](../README.md) / [`ch17`](README.md)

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
