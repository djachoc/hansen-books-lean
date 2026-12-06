[Econometrics: records](../README.md) / [`ch18`](README.md)

### Procedure (18.6 estimation of difference-in-difference model with unit-specific linear trends)

**Depends on:** Definition (18.6 difference-in-difference models with heterogeneous linear trends)

**Statement.**
Estimation of model (18.6) can be done one of three ways. If $N$ is small (for example, applications with state-level data) the regression can be estimated using the explicit dummy variable approach. Let $d _ {i}$ and $S _ {t}$ be dummy variables indicating the $i^{t h}$ unit and $t^{t h}$ time period. Set $d _ {i t}=d _ {i} t$, the interaction of the individual dummy with the time trend. The equation is estimated by regression of $Y _ {i t}$ on $D _ {i t}, X _ {i t}$, $d _ {i}, S _ {t}$, and $d _ {i t}$. Equivalently, one can apply one-way fixed effects with regressors $D _ {i t}, X _ {i t}, S _ {t}$, and $d _ {i t}$.

When $N$ is large a computationally more efficient approach is to use residual regression. For each unit $i$, estimate a time trend model for each variable $Y _ {i t}, D _ {i t}, X _ {i t}$ and $S _ {t}$. That is, for each $i$ estimate

$$
    Y _ {i t}=\widehat{\alpha} _ {0}+\widehat{\alpha} _ {1} t+\dot{Y} _ {i t} .
$$

This is a generalized within transformation. The residuals $\dot{Y} _ {i t}$ are used in place of the original observations. Regress $\dot{Y} _ {i t}$ on $\dot{D} _ {i t}, \dot{X} _ {i t}$, and $\dot{S} _ {t}$ to obtain the estimates of (18.6).

The relevance of the trend fixed effects $v _ {t}$ can be assessed by a significance test. Specifically, the hypothesis that the coefficients on the period dummies are zero can be tested using a standard exclusion test. Similarly, trend interaction terms can be tested for significance using standard exclusion tests. If the tests are statistically significant this indicates that their inclusion is relevant for correct specification. Unfortunately, the unit-specific linear time trends cannot be tested for significance when the covariance matrix is clustered at the unit level. This is similar to the problem of testing the significance of a dummy variable with a single observation. The unit-specific time trends can only be tested for significance if the covariance matrix is clustered at a finer level. Otherwise the covariance matrix estimate is singular and biased downwards. Naïve tests will over-state significance.

Our discussion for simplicity has focused on the case of balanced panels. The methods equally apply to unbalanced panels, using standard panel data estimation.

**Referenced equations:**

$$
    Y _ {i t}=\theta D _ {i t}+X _ {i t}^{\prime} \beta+u _ {i}+v _ {t}+t w _ {i}+\varepsilon _ {i t} . \qquad (18.6)
$$

**Note (addendum).** Mathematical completion: (1) *Collinearity normalizations and unbalanced panels*: Because $\sum _ {i=1}^{N} d _ {i} = \sum _ {t=1}^{T} S _ {t} = 1$ and $\sum _ {i=1}^{N} d _ {i}t = \sum _ {t=1}^{T} tS _ {t} = t$, *two* period dummies (e.g., $S _ {1}, S _ {2}$) must be omitted in the explicit dummy regression, one-way fixed effects regression, and residualized regression (since $\sum _ {t=1}^{T}\dot{S} _ {it} = \sum _ {t=1}^{T} t\dot{S} _ {it} = 0$ identically). In an unbalanced panel where unit $i$ is observed on $T _ {i}$ distinct periods $𝒯 _ {i}$, unit-by-unit OLS detrending $Y _ {it} = \widehat{\alpha} _ {0i} + \widehat{\alpha} _ {1i}t + \dot{Y} _ {it}$ requires $T _ {i} \ge 2$ for $\sum _ {t \in 𝒯 _ {i}}(1, t)^{\prime}(1, t)$ to be invertible, and units with $T _ {i} \le 2$ yield $\dot{Y} _ {it} = \dot{D} _ {it} = \dot{X} _ {it} = \dot{S} _ {it} = 0$ identically, so identification requires at least two units with $T _ {i} \ge 3$ and full-rank residualized regressors $(\dot{D} _ {it}, \dot{X} _ {it}, \dot{S} _ {(-1,-2),it})$. Partitioning the full design into $𝑾 _ {1} = [𝑫 _ {\mathrm{unit}}, 𝑫 _ {\mathrm{trend}}]$ and $𝑾 _ {2} = [𝑫, 𝑿, 𝑺 _ {(-1,-2)}]$, block-diagonality of $𝑾 _ {1}^{\prime}𝑾 _ {1}$ across units implies that `Theorem 3.5` (Frisch–Waugh–Lovell) delivers identical $(\widehat{\theta}, \widehat{\beta})$ and residuals $\widehat{\varepsilon} _ {it}$ across all three methods (with residual degrees of freedom $n - 2N _ {2}^{\ast} - (T - 2) - \dim(\theta, \beta)$ when $N _ {2}^{\ast}$ units satisfy $T _ {i} \ge 2$). (2) *Proof of unit-clustered singularity for testing homogeneous trends* $H _ {0} : w _ {1} = \dots = w _ {N}$: Normalizing $w _ {N} = 0$ so $d _ {1t}, \dots, d _ {N-1,t}$ estimate $\widetilde{w} _ {g} = w _ {g} - w _ {N}$, each regressor $d _ {g}$ ($1 \le g \le N$) and $d _ {g t}$ ($1 \le g \le N - 1$) is nonzero solely on cluster $g$. By the OLS normal equations $𝟏 _ {T _ {g}}^{\prime}\widehat{\boldsymbol{\varepsilon}} _ {g} = 0$ and $𝒕 _ {g}^{\prime}\widehat{\boldsymbol{\varepsilon}} _ {g} = 0$, the $(d _ {1}, \dots, d _ {N}, d _ {1t}, \dots, d _ {N-1,t})$ entries of every unit-cluster score $\widehat{𝒔} _ {c} = 𝒁 _ {c}^{\prime}\widehat{\boldsymbol{\varepsilon}} _ {c}$ ($1 \le c \le N$) vanish *identically*. Hence $\widehat{\boldsymbol{\Omega}} _ {\mathrm{cl}} = \sum _ {c=1}^{N}\widehat{𝒔} _ {c}\widehat{𝒔} _ {c}^{\prime}$ has rank at most $1 + \dim X + T - 2$, forcing $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑽} _ {\mathrm{cl}}(\widehat{\widetilde{w}})) \le \min(N - 1,\thinspace \dim X + T - 1)$ (strictly singular whenever $N \gt \dim X + T$) and omitting each unit's direct trend variance $(\sum _ {t}(t - \bar{t} _ {g})^{2})^{-2}\mathop{\mathrm{var}}\nolimits(𝒕 _ {g}^{\prime}\boldsymbol{\varepsilon} _ {g})$.

**Note.** Covers estimation and trend-exclusion testing for (18.6) in balanced and unbalanced panels; see Example (Section 18.7 Do Blue Laws Affect Liquor Sales) for an empirical comparison of (18.5) and (18.6) on state liquor-sales data. Section 18.6 Trend Specification. Source passage: Ch_18/Ch_18.md, lines 235-247; manuscript p. 662.
