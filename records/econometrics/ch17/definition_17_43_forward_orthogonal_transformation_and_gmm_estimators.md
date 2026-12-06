[Econometrics: records](../README.md) / [`ch17`](README.md)

### Definition (17.43 forward orthogonal transformation and GMM estimators)

**Depends on:** Definition (17.8 within transformation and demeaning operators), Definition (17.36 dynamic panel autoregression model), Definition (17.39 Arellano-Bond one-step and two-step GMM estimators), Definition (17.41 Arellano-Bond GMM instrument matrix with predetermined regressors)

**Statement.**
Arellano and Bover (1995) proposed an alternative transformation which eliminates the individual-specific effect and may have advantages in dynamic panel models. The **forward orthogonal transformation** is

$$
    Y _ {i t}^{\ast}=c _ {i t}\left(Y _ {i t}-\frac{1}{T _ {i}-t}\left(Y _ {i, t+1}+\cdots+Y _ {i T _ {i}}\right)\right) \qquad (17.111)
$$

where $c _ {i t}^{2}=\left(T _ {i}-t\right) /\left(T _ {i}-t+1\right)$. This can be applied to all but the final observation (which is lost). Essentially, $Y _ {i t}^{\ast}$ subtracts from $Y _ {i t}$ the average of the remaining values and then rescales so that the variance is constant under the assumption of homoskedastic errors. The transformation (17.111) was originally proposed for time-series observations by Hayashi and Sims (1983).

At the level of the individual this can be written as $𝒀 _ {i}^{\ast}=𝑨 _ {i} 𝒀 _ {i}$ where $𝑨 _ {i}$ is the $\left(T _ {i}-1\right) \times T _ {i}$ orthogonal deviation operator

$$
    𝑨 _ {i}=\mathop{\mathrm{diag}}\nolimits\left(\sqrt{\frac{T _ {i}-1}{T _ {i}}}, \ldots, \sqrt{\frac{1}{2}}\right)\left[\begin{array}{ccccccc}
    1 & -\frac{1}{T _ {i}-1} & -\frac{1}{T _ {i}-1} & \cdots & -\frac{1}{T _ {i}-1} & -\frac{1}{T _ {i}-1} & -\frac{1}{T _ {i}-1} \cr
    0 & 1 & -\frac{1}{T _ {i}-2} & \cdots & -\frac{1}{T _ {i}-2} & -\frac{1}{T _ {i}-2} & -\frac{1}{T _ {i}-2} \cr
    \vdots & \vdots & \vdots & & \vdots & \vdots & \vdots \cr
    0 & 0 & 0 & \cdots & 1 & -\frac{1}{2} & -\frac{1}{2} \cr
    0 & 0 \vdots & 0 & \cdots & 0 & -1 & 1
    \end{array}\right] .
$$

Important properties of the matrix $𝑨 _ {i}$ are that $𝑨 _ {i} 𝟏 _ {i}=0$ (so it eliminates individual effects), $𝑨 _ {i}^{\prime} 𝑨 _ {i}=𝑴 _ {i}$, and $𝑨 _ {i} 𝑨 _ {i}^{\prime}=𝑰 _ {T _ {i}-1}$. These can be verified by direct multiplication.

Applying the transformation $𝑨 _ {i}$ to (17.81) we obtain

$$
    Y _ {i t}^{\ast}=\alpha _ {1} Y _ {i, t-1}^{\ast}+\cdots+\alpha _ {p} Y _ {i, t-p}^{\ast}+X _ {i t}^{\ast \prime} \beta+\varepsilon _ {i t}^{\ast} . \qquad (17.112)
$$

for $t=p+1, \ldots, T-1$. This is equivalent to first differencing (17.87) when $T=3$ but differs for $T\gt3$.

What is special about the transformed equation (17.112) is that under the assumption that $\varepsilon _ {i t}$ are serially uncorrelated and homoskedastic the error vector $\boldsymbol{\varepsilon} _ {i}^{\ast}$ has variance $\sigma _ {\varepsilon}^{2} 𝑨 _ {i} 𝑨 _ {i}^{\prime}=\sigma _ {\varepsilon}^{2} 𝑰 _ {T _ {i}-1}$. This means that $\boldsymbol{\varepsilon} _ {i}^{\ast}$ has the same covariance structure as $\boldsymbol{\varepsilon} _ {i}$. Thus the orthogonal transformation operator eliminates the fixed effect while preserving the covariance structure. This is in contrast to (17.87) which has serially correlated errors $\Delta \varepsilon _ {i t}$.

The transformed error $\varepsilon _ {i t}^{\ast}$ is a function of $\varepsilon _ {i t}, \varepsilon _ {i t+1}, \ldots, \varepsilon _ {i T}$. Thus valid instruments are $Y _ {i t-1}, Y _ {i t-2}, \ldots$. Using the instrument matrix $𝒁 _ {i}$ from (17.89) in the case of strictly exogenous regressors or (17.99) with predetermined regressors the $\ell$ moment conditions can be written using matrix notation as

$$
    𝔼\left[𝒁 _ {i}^{\prime}\left(𝒀 _ {i}^{\ast}-𝑿 _ {i}^{\ast} \theta\right)\right]=0 . \qquad (17.113)
$$

Define the $\ell \times \ell$ covariance matrix

$$
    \Omega=𝔼\left[𝒁 _ {i}^{\prime} \mkern0mu \boldsymbol{\varepsilon} _ {i}^{\ast} \mkern0mu \boldsymbol{\varepsilon} _ {i}^{\ast \prime} 𝒁 _ {i}\right] .
$$

If the errors $\varepsilon _ {i t}$ are conditionally homoskedastic then $\Omega=𝔼\left[𝒁 _ {i}^{\prime} 𝒁 _ {i}\right] \sigma _ {\varepsilon}^{2}$. Thus an asymptotically efficient GMM estimator is 2SLS applied to the orthogonalized equation using $𝒁 _ {i}$ as an instrument. In matrix notation,

$$
    \widehat{\theta} _ {1}=\left(𝑿^{\ast \prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝑿^{\ast}\right)^{-1} 𝒀^{\ast} .
$$

This is the one-step GMM estimator.

Given the residuals $\widehat{\boldsymbol{\varepsilon}} _ {i}=𝒀 _ {i}^{\ast}-𝑿 _ {i}^{\ast} \widehat{\theta} _ {1}$ the two-step GMM estimator which is robust to heteroskedasticity and arbitrary serial correlation is

$$
    \widehat{\theta} _ {2}=\left(𝑿^{\ast \prime} 𝒁 \widehat{\Omega} _ {2}^{-1} 𝒁^{\prime} 𝑿^{\ast}\right)^{-1}\left(𝑿^{\ast \prime} 𝒁 \widehat{\Omega} _ {2}^{-1} 𝒁^{\prime} 𝒀^{\ast}\right)
$$

where

$$
    \widehat{\Omega} _ {2}=\sum _ {i=1}^{N} 𝒁 _ {i}^{\prime} \widehat{\boldsymbol{\varepsilon}} _ {i} \widehat{\boldsymbol{\varepsilon}} _ {i}^{\prime} 𝒁 _ {i} .
$$

Standard errors for $\widehat{\theta} _ {1}$ and $\widehat{\theta} _ {2}$ can be obtained using cluster-robust methods.

**Referenced equations:**

$$
    Y _ {i t}=\alpha _ {1} Y _ {i, t-1}+\cdots+\alpha _ {p} Y _ {i, t-p}+X _ {i t}^{\prime} \beta+u _ {i}+\varepsilon _ {i t} . \qquad (17.81)
$$

$$
    \Delta Y _ {i t}=\alpha _ {1} \Delta Y _ {i, t-1}+\alpha _ {2} \Delta Y _ {i, t-2}+\cdots+\alpha _ {p} \Delta Y _ {i, t-p}+\Delta X _ {i t}^{\prime} \beta+\Delta \varepsilon _ {i t} . \qquad (17.87)
$$

$$
    𝒁 _ {i}=\left[\begin{array}{cccc}
    {\left[Y _ {i 1}, \ldots, Y _ {i p}, \Delta X _ {i, p+2}^{\prime}\right]} & 0 & & 0 \cr
    0 & {\left[Y _ {i 1}, \ldots, Y _ {i, p+1}, \Delta X _ {i, p+3}^{\prime}\right]} & & 0 \cr
    & & \ddots & \cr
    0 & 0 & & {\left[Y _ {i 1}, Y _ {i 2}, \ldots, Y _ {i, T-2}, \Delta X _ {i, T}^{\prime}\right]}
    \end{array}\right] . \qquad (17.89)
$$

$$
    𝒁 _ {i}=\left[\begin{array}{cccc}
    {\left[Y _ {i 1}, \ldots, Y _ {i p}, X _ {i 1}^{\prime}, . ., X _ {i, p+1}^{\prime}\right]} & 0 & & 0 \cr
    0 & {\left[Y _ {i 1}, \ldots, Y _ {i, p+1}, X _ {i 1}^{\prime}, . ., X _ {i, p+2}^{\prime}\right]} & & 0 \cr
    & & \ddots & \cr
    0 & 0 & & {\left[Y _ {i 1}, \ldots, Y _ {i, T-2}, X _ {i 1}^{\prime}, . ., X _ {i, T-1}^{\prime}\right]}
    \end{array}\right] . \qquad (17.99)
$$

**Note (printed slip).** In the last row, second column of the orthogonal deviation operator matrix $𝑨 _ {i}$, a stray vertical ellipsis is overprinted beside ${0}$ ($\text{'}{0 \vdots}$'); read ${0}$.

**Note (printed slip).** The display for the one-step estimator prints $\widehat{\theta} _ {1} = (𝑿^{\ast\prime} 𝒁 (𝒁^{\prime} 𝒁)^{-1} 𝒁^{\prime} 𝑿^{\ast})^{-1} 𝒀^{\ast}$, omitting $𝑿^{\ast\prime} 𝒁 (𝒁^{\prime} 𝒁)^{-1} 𝒁^{\prime}$ before $𝒀^{\ast}$.

**Note (addendum).** Mathematical completion: Beyond the two slip notes, three algebraic clarifications are critical for Section 17.43 (Arellano and Bover (1995, Section 2.2)): (1) **Sign correction in the last row of $𝑨 _ {i}$**: The displayed matrix $𝑨 _ {i}$ prints `0 0 ... 0 -1 1` in its bottom row ($t = T _ {i} - 1$), which computes $\sqrt{\frac{1}{2}}(Y _ {i,T _ {i}} - Y _ {i,T _ {i}-1})$ instead of (17.111) $Y _ {i,T _ {i}-1}^{\ast} = \sqrt{\frac{1}{2}}(Y _ {i,T _ {i}-1} - Y _ {i,T _ {i}})$; read `0 0 ... 0 1 -1` (note that flipping one row's sign preserves $𝑨 _ {i}𝟏 _ {i} = 𝟎$, $𝑨 _ {i}𝑨 _ {i}^{\prime} = 𝑰 _ {T _ {i}-1}$, and $𝑨 _ {i}^{\prime}𝑨 _ {i} = 𝑴 _ {i}$, which we verify cleanly: row $t$ of $𝑨 _ {i}$ is $u _ {t}^{\prime}$ with $u _ {t} = \sqrt{\frac{T _ {i}-t}{T _ {i}-t+1}}(0, \dots, 0, 1, -\frac{1}{T _ {i}-t}, \dots, -\frac{1}{T _ {i}-t})^{\prime}$ satisfying $u _ {t}^{\prime}𝟏 _ {i} = 0$, $\Vert u _ {t}\Vert^{2} = \frac{T _ {i}-t}{T _ {i}-t+1}(1 + \frac{T _ {i}-t}{(T _ {i}-t)^{2}}) = 1$, and for $s \lt t$, $u _ {s}$ is constant on coordinates $\lbrace t, \dots, T _ {i}\rbrace$ where $u _ {t}$ sums to ${0}$ so $u _ {s}^{\prime}u _ {t} = 0$! Thus $\lbrace u _ {1}, \dots, u _ {T _ {i}-1}\rbrace$ is an orthonormal basis of $\mathop{\mathrm{span}}\nolimits(𝟏 _ {i})^{\perp} = \mathop{\mathrm{col}}\nolimits(𝑴 _ {i})$, immediately proving $𝑨 _ {i}𝑨 _ {i}^{\prime} = 𝑰 _ {T _ {i}-1}$ and $𝑨 _ {i}^{\prime}𝑨 _ {i} = \sum _ {t=1}^{T _ {i}-1} u _ {t}u _ {t}^{\prime} = 𝑴 _ {i}$!). (2) **Exact meaning of (17.112) and instrument alignment**: Caution—if one transforms $𝒀 _ {i} \in ℝ^{T _ {i}}$ first via $𝑨 _ {T _ {i}}$ and then takes lags $Y _ {i,t-1}^{\ast}$, the coefficients $c _ {i,t-1}$ and forward-mean windows $[t, T _ {i}]$ vs $[t+1, T _ {i}]$ do *not* match! Rather, stacking the $(T _ {i} - p)$ defined level equations $(Y _ {is} = \sum _ {j=1}^{p}\alpha _ {j}Y _ {i,s-j} + X _ {is}^{\prime}\beta + u _ {i} + \varepsilon _ {is}) _ {s=p+1}^{T _ {i}}$ into $𝒀 _ {i,\mathrm{sys}} = 𝑿 _ {i,\mathrm{sys}}\theta + 𝟏 _ {T _ {i}-p}u _ {i} + \boldsymbol{\varepsilon} _ {i,\mathrm{sys}}$ and premultiplying the **entire $(T _ {i} - p)$-row system** by the $(T _ {i} - p - 1) \times (T _ {i} - p)$ Helmert operator $𝑨 _ {T _ {i}-p}$ yields (17.112) $𝒀 _ {i}^{\ast} = 𝑿 _ {i}^{\ast}\theta + \boldsymbol{\varepsilon} _ {i}^{\ast}$ indexed by $t = p + 1, \dots, T _ {i} - 1$, where row $r = t - p \in \lbrace1, \dots, T _ {i} - p - 1\rbrace$ has error $\varepsilon _ {i,p+r}^{\ast}$ supported on $\lbrace\varepsilon _ {i,p+r}, \dots, \varepsilon _ {iT _ {i}}\rbrace$—the **exact same error support** as row $r$ ($\Delta\varepsilon _ {i,p+1+r}$ at period $p + 1 + r$) of (17.87), which is why the $(T _ {i} - p - 1) \times \ell$ instrument matrix $𝒁 _ {i}$ from (17.89) or (17.99) aligns row-for-row with (17.113)! (3) *Arellano–Bover invariance vs unbalanced-panel advantage*: Because $𝑨 _ {m}$ and $𝑫 _ {m}$ share the $(m - 1)$-dimensional row space $\mathop{\mathrm{span}}\nolimits(𝟏 _ {m})^{\perp}$, $𝑨 _ {m} = 𝑭 _ {m}𝑫 _ {m}$ for an invertible upper-triangular matrix $𝑭 _ {m} := 𝑨 _ {m}𝑫 _ {m}^{\prime}(𝑫 _ {m}𝑫 _ {m}^{\prime})^{-1}$; Arellano and Bover (1995, Proposition 1) prove that if every row of $𝒁 _ {i}$ used the *same* instrument vector ($𝒁 _ {i} = 𝑰 _ {m-1} \otimes z _ {i}^{\prime}$), FOD GMM and FD GMM would be **numerically identical**, and the same holds for nested (predetermined-type) instrument sets such as (17.99), since then $𝒁 _ {i}^{\prime}𝑭 _ {m} = 𝑮𝒁 _ {i}^{\prime}$ with $𝑮$ invertible block-upper-triangular; they may differ when instruments are not nested, e.g. the $\Delta X _ {it}$ columns of (17.89)—with FOD enjoying the major advantage on unbalanced panels with internal missing periods that subtracting the mean of all available future observations loses only the final observed period per unit rather than two rows per gap (Roodman (2009)).

**Note.** Section 17.43 Forward Orthogonal Transformation. Source passage: Ch_17/Ch_17.md, lines 2300-2364; manuscript p. 649-650.

**Note (references).** (1) Arellano, Manuel and Olympia Bover (1995): “Another look at the instrumental variable estimation of error-components models,” *Journal of Econometrics*, 68, 29-51. · [DOI 10.1016/0304-4076(94)01642-d](https://doi.org/10.1016/0304-4076%2894%2901642-d) (2) Hayashi, Fumio and Christopher Sims (1983): “Nearly efficient estimation of time series models with predetermined, but not exogenous, instruments,” *Econometrica*, 51, 783-798. · [DOI 10.2307/1912158](https://doi.org/10.2307/1912158) (3) Roodman, David (2009): “How to do xtabond2: An introduction to difference and system GMM in Stata,” *The Stata Journal*, 9, 86-136. · [DOI 10.1177/1536867x0900900106](https://doi.org/10.1177/1536867x0900900106)
