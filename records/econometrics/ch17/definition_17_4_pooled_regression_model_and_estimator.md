[Econometrics: records](../README.md) / [`ch17`](README.md)

### Definition (17.4 pooled regression model and estimator)

**Depends on:** Definition (17.3 stacked individual and full-sample panel notation)

**Statement.**
The simplest model in panel regresion is pooled regresssion

$$
    \begin{aligned}
    Y _ {i t} & =X _ {i t}^{\prime} \beta+e _ {i t} \cr
    𝔼\left[X _ {i t} e _ {i t}\right] & =0 . \qquad (17.1)
    \end{aligned}
$$

where $\beta$ is a $k \times 1$ coefficient vector and $e _ {i t}$ is an error. The model can be written at the level of the individual as

$$
    \begin{aligned}
    𝒀 _ {i} & =𝑿 _ {i} \beta+𝒆 _ {i} \cr
    𝔼\left[𝑿 _ {i}^{\prime} 𝒆 _ {i}\right] & =0
    \end{aligned}
$$

where $𝒆 _ {i}$ is $T _ {i} \times 1$. The equation for the full sample is $𝒀=𝑿 \beta+𝒆$ where $𝒆$ is $n \times 1$.

The standard estimator of $\beta$ in the pooled regression model is least squares, which can be written as

$$
    \begin{aligned}
    \widehat{\beta} _ {\text {pool }} & =\left(\sum _ {i=1}^{N} \sum _ {t \in S _ {i}} X _ {i t} X _ {i t}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{N} \sum _ {t \in S _ {i}} X _ {i t} Y _ {i t}\right) \cr
    & =\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} 𝑿 _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} 𝒀 _ {i}\right) \cr
    & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝒀\right) .
    \end{aligned}
$$

In the context of panel data $\widehat{\beta} _ {\text {pool }}$ is called the **pooled regression estimator**. The vector of residuals for the $i^{t h}$ individual is $\widehat{𝒆} _ {i}=𝒀 _ {i}-𝑿 _ {i} \widehat{\beta} _ {\text {pool }}$.

The pooled regression model is ideally suited for the context where the errors $e _ {i t}$ satisfy **strict mean independence**:

$$
    𝔼\left[e _ {i t} \mid 𝑿 _ {i}\right]=0 . \qquad (17.2)
$$

This occurs when the errors $e _ {i t}$ are mean independent of all regressors $X _ {i j}$ for all time periods $j=1, \ldots, T$. Strict mean independence is stronger than pairwise mean independence $𝔼\left[e _ {i t} \mid X _ {i t}\right]=0$ as well as projection (17.1). Strict mean independence requires that neither lagged nor future values of $X _ {i t}$ help to forecast $e _ {i t}$. It excludes lagged dependent variables (such as $Y _ {i t-1}$ ) from $X _ {i t}$ (otherwise $e _ {i t}$ would be predictable given $X _ {i t+1}$ ). It also requires that $X _ {i t}$ is exogenous in the sense discussed in Chapter 12.

**Note (addendum).** Mathematical completion: Finite-sample existence and uniqueness of $\widehat{\beta} _ {\mathrm{pool}}$ require $𝑿^{\prime}𝑿 = \sum _ {i=1}^{N}𝑿 _ {i}^{\prime}𝑿 _ {i} \gt 0$ ($\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, hence $n \ge k$; `Theorem 3.1`), while population identification of $\beta$ from (17.1) requires $𝔼[\Vert X _ {it}\Vert^{2}] \lt \infty$, $𝔼[e _ {it}^{2}] \lt \infty$, and $\sum _ {t \in S _ {i}}𝔼[X _ {it}X _ {it}^{\prime}] \gt 0$ (under i.i.d. clusters, giving $\beta = (𝔼[𝑿 _ {i}^{\prime}𝑿 _ {i}])^{-1}𝔼[𝑿 _ {i}^{\prime}𝒀 _ {i}]$). In (17.2) $𝔼[e _ {it} \mid 𝑿 _ {i}] = 0$, conditioning is on the observed cluster regressor matrix $𝑿 _ {i} = (X _ {is}^{\prime}) _ {s \in S _ {i}}$ (with $𝔼\vert e _ {it}\vert \lt \infty$), yielding the strict implication chain $(17.2)\nobreakspace 𝔼[e _ {it} \mid 𝑿 _ {i}] = 0 \implies 𝔼[e _ {it} \mid X _ {it}] = 0 \implies (17.1)\nobreakspace 𝔼[X _ {it}e _ {it}] = 0$ by `Theorem 2.2` and `Theorem 2.3`. Notably, while finite-sample conditional unbiasedness $𝔼[\widehat{\beta} _ {\mathrm{pool}} \mid 𝑿] = \beta$ requires (17.2) (plus cross-cluster mean independence), $\text{large-}N$ consistency $\widehat{\beta} _ {\mathrm{pool}} \xrightarrow{p} \beta$ requires only contemporaneous orthogonality $𝔼[𝑿 _ {i}^{\prime}𝒆 _ {i}] = \sum _ {t=1}^{T}𝔼[X _ {it}e _ {it}] = 0$ (for example, pooled OLS on a stationary AR(1) $Y _ {it} = \alpha Y _ {i,t-1} + \varepsilon _ {it}$ with $u _ {i} \equiv 0$ violates (17.2) because $Y _ {i t}$ depends on $\varepsilon _ {it}$, yet satisfies $𝔼[Y _ {i,t-1}\varepsilon _ {it}] = 0$ and is consistent as $N \to \infty$; inconsistency in panels arises specifically when omitted heterogeneity $u _ {i}$ in $e _ {it} = u _ {i} + \varepsilon _ {it}$ satisfies $\sum _ {t=1}^{T}𝔼[X _ {it}u _ {i}] \ne 0$).

**Note.** Section 17.4 Pooled Regression. Source passage: Ch_17/Ch_17.md, lines 67-105; manuscript p. 603.
