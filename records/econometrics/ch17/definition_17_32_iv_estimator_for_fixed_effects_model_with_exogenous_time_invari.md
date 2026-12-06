[Econometrics: records](../README.md) / [`ch17`](README.md)

### Definition (17.32 IV estimator for fixed effects model with exogenous time-invariant regressors)

**Depends on:** Definition (17.8 within transformation and demeaning operators)

**Statement.**
Consider the linear regression model

$$
    Y _ {i t}=X _ {i t}^{\prime} \beta+Z _ {i}^{\prime} \gamma+u _ {i}+\varepsilon _ {i t} .
$$

At the level of the individual this can be written as

$$
    𝒀 _ {i}=𝑿 _ {i} \beta+𝒁 _ {i} \gamma+\boldsymbol{\iota} _ {i} u _ {i}+\boldsymbol{\varepsilon} _ {i}
$$

where $𝒁 _ {i}=\boldsymbol{\iota} _ {i} Z _ {i}^{\prime}$. For the full sample in matrix notation we can write this as

$$
    𝒀=𝑿 \beta+𝒁 \gamma+𝒖+\boldsymbol{\varepsilon} . \qquad (17.74)
$$

We maintain the assumption that the idiosyncratic errors $\varepsilon _ {i t}$ are uncorrelated with both $X _ {i t}$ and $Z _ {i}$ at all time horizons:

$$
    \begin{aligned}
    𝔼\left[X _ {i s} \varepsilon _ {i t}\right] & =0  \qquad (17.75)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼\left[Z _ {i} \varepsilon _ {i t}\right] & =0 . \qquad (17.76)
    \end{aligned}
$$

In this section we consider the case where $Z _ {i}$ is uncorrelated with the individual-level error $u _ {i}$, thus

$$
    𝔼\left[Z _ {i} u _ {i}\right]=0, \qquad (17.77)
$$

but the correlation of $X _ {i t}$ and $u _ {i}$ is left unrestricted. In this context we say that $Z _ {i}$ is exogenous with respect to the fixed effect $u _ {i}$ while $X _ {i t}$ is endogenous with respect to $u _ {i}$. Note that this is a different type of endogeneity than considered in the sections on instrumental variables: there endogeneity meant correlation with the idiosyncratic error $\varepsilon _ {i t}$. Here endogeneity means correlation with the fixed effect $u _ {i}$.

We consider estimation of (17.74) by instrumental variables and thus need instruments which are uncorrelated with the error $u _ {i}+\varepsilon _ {i t}$. The time-invariant regressors $Z _ {i}$ satisfy this condition due to (17.76) and (17.77), thus

$$
    𝔼\left[𝒁 _ {i}^{\prime}\left(𝒀 _ {i}-𝑿 _ {i} \beta-𝒁 _ {i} \gamma\right)\right]=0 .
$$

While the time-varying regressors $X _ {i t}$ are correlated with $u _ {i}$ the within transformed variables $\dot{X} _ {i t}$ are uncorrelated with $u _ {i}+\varepsilon _ {i t}$ under (17.75), thus

$$
    𝔼\left[\dot{𝑿} _ {i}^{\prime}\left(𝒀 _ {i}-𝑿 _ {i} \beta-𝒁 _ {i} \gamma\right)\right]=0 .
$$

Therefore we can estimate $(\beta, \gamma)$ by instrumental variable regression using the instrument set $(\dot{𝑿}, 𝒁)$. Specifically, regression of $𝒀$ on $𝑿$ and $𝒁$ treating $𝑿$ as endogenous, $𝒁$ as exogenous, and using the instrument $\dot{𝑿}$. Write this estimator as $(\widehat{\beta}, \widehat{\gamma})$. This can be implemented using the Stata ivregress command after constructing the within transformed $\dot{𝑿}$.

**Note (addendum).** Mathematical completion: Clarifying the stacked notation in (17.74), $\boldsymbol{\iota} _ {i} \in ℝ^{T _ {i}}$ denotes the vector of ones $𝟏 _ {i}$, $𝒁 _ {i} = \boldsymbol{\iota} _ {i}Z _ {i}^{\prime} \in ℝ^{T _ {i} \times \ell}$, and $𝒖 := 𝑫(u _ {1}, \dots, u _ {N})^{\prime} \in ℝ^{n}$ repeats $u _ {i}$ across unit $i$'s $T _ {i}$ rows. Notice that if $Z _ {i} \in ℝ^{\ell}$ contains an intercept ${1}$ (required whenever $𝔼[u _ {i}] \ne 0$ so (17.77) $𝔼[Z _ {i}u _ {i}] = 𝟎$ holds after absorbing $𝔼[u _ {i}]$ into $\gamma$), $X _ {it} \in ℝ^{k}$ must contain only time-varying regressors. In balanced panels (or unbalanced panels with selection $𝒔 _ {i}$ satisfying $𝔼[X _ {is}\varepsilon _ {it} \mid 𝒔 _ {i}] = 𝟎$, $𝔼[T _ {i}Z _ {i}\varepsilon _ {it}] = 𝟎$, and $𝔼[T _ {i}Z _ {i}u _ {i}] = 𝟎$—note the $T _ {i}$ weight on unbalanced panels because $𝒁 _ {i}^{\prime}(\boldsymbol{\iota} _ {i}u _ {i} + \boldsymbol{\varepsilon} _ {i}) = Z _ {i}(T _ {i}u _ {i} + \sum _ {t \in S _ {i}}\varepsilon _ {it})$!), the $(k + \ell)$ population moments $𝔼[\dot{𝑿} _ {i}^{\prime}(𝒀 _ {i} - 𝑿 _ {i}\beta - 𝒁 _ {i}\gamma)] = 𝟎$ and $𝔼[𝒁 _ {i}^{\prime}(𝒀 _ {i} - 𝑿 _ {i}\beta - 𝒁 _ {i}\gamma)] = 𝟎$ uniquely identify $(\beta, \gamma)$ if and only if $𝔼[\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i}] \gt 𝟎$ and $𝔼[T _ {i}Z _ {i}Z _ {i}^{\prime}] \gt 𝟎$ (since $𝔼[\dot{𝑿} _ {i}^{\prime}𝒁 _ {i}] = 𝟎$ makes the $(k + \ell) \times (k + \ell)$ Jacobian block lower-triangular with diagonal blocks $𝔼[\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i}]$ and $𝔼[T _ {i}Z _ {i}Z _ {i}^{\prime}]$!).

**Note.** Section 17.32 Estimation with Time-Invariant Regressors. Source passage: Ch_17/Ch_17.md, lines 1571-1623; manuscript p. 634-635.
