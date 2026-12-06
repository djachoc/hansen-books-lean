[Econometrics: records](../README.md) / [`ch17`](README.md)

### Definition (17.27 two-way error component model and two-way within estimator)

**Depends on:** Assumption 17.1, Definition (17.8 within transformation and demeaning operators)

**Statement.**
The model we consider is the **two-way error component model**

$$
    Y _ {i t}=X _ {i t}^{\prime} \beta+v _ {t}+u _ {i}+\varepsilon _ {i t} . \qquad (17.63)
$$

In this model $u _ {i}$ is an unobserved individual-specific effect, $v _ {t}$ is an unobserved time-specific effect, and $\varepsilon _ {i t}$ is an idiosyncratic error.

The two-way model (17.63) can be handled either using random effects or fixed effects. In a random effects framework the errors $v _ {t}$ and $u _ {i}$ are modeled as in Assumption 17.1. When the panel is balanced the covariance matrix of the error vector $𝒆=v \otimes 𝟏 _ {N}+𝟏 _ {T} \otimes u+\boldsymbol{\varepsilon}$ is

$$
    \mathop{\mathrm{var}}\nolimits[𝒆]=\Omega=\left(𝑰 _ {T} \otimes 𝟏 _ {N} 𝟏 _ {N}^{\prime}\right) \sigma _ {v}^{2}+\left(𝟏 _ {T} 𝟏 _ {T}^{\prime} \otimes 𝑰 _ {N}\right) \sigma _ {u}^{2}+𝑰 _ {n} \sigma _ {\varepsilon}^{2} . \qquad (17.64)
$$

When the panel is unbalanced a similar but cumbersome expression for (17.64) can be derived. This variance (17.64) can be used for GLS estimation of $\beta$.

More typically (17.63) is handled using fixed effects. The two-way within transformation subtracts both individual-specific means and time-specific means to eliminate both $v _ {t}$ and $u _ {i}$ from the two-way model (17.63). For a variable $Y _ {i t}$ we define the time-specific mean as follows. Let $S _ {t}$ be the set of individuals $i$ for which the observation $t$ is included in the sample and let $N _ {t}$ be the number of these individuals. Then the time-specific mean at time $t$ is

$$
    \widetilde{Y} _ {t}=\frac{1}{N _ {t}} \sum _ {i \in S _ {t}} Y _ {i t} .
$$

This is the average across all values of $Y _ {i t}$ observed at time $t$.

For the case of balanced panels the **two-way within transformation** is

$$
    \ddot{Y} _ {i t}=Y _ {i t}-\bar{Y} _ {i}-\widetilde{Y} _ {t}+\bar{Y} \qquad (17.65)
$$

where $\bar{Y}=n^{-1} \sum _ {i=1}^{N} \sum _ {t=1}^{T} Y _ {i t}$ is the full-sample mean. If $Y _ {i t}$ satisfies the two-way component model

$$
    Y _ {i t}=v _ {t}+u _ {i}+\varepsilon _ {i t}
$$

then $\bar{Y} _ {i}=\bar{v}+u _ {i}+\bar{\varepsilon} _ {i}, \widetilde{Y} _ {t}=v _ {t}+\bar{u}+\widetilde{\varepsilon} _ {t}$ and $\bar{Y}=\bar{v}+\bar{u}+\bar{\varepsilon}$. Hence

$$
    \begin{aligned}
    \ddot{Y} _ {i t} & =v _ {t}+u _ {i}+\varepsilon _ {i t}-\left(\bar{v}+u _ {i}+\bar{\varepsilon} _ {i}\right)-\left(v _ {t}+\bar{u}+\widetilde{\varepsilon} _ {t}\right)+\bar{v}+\bar{u}+\bar{\varepsilon} \cr
    & =\varepsilon _ {i t}-\bar{\varepsilon} _ {i}-\widetilde{\varepsilon} _ {t}+\bar{\varepsilon}=\ddot{\varepsilon} _ {i t}
    \end{aligned}
$$

so the individual and time effects are eliminated.

The two-way within transformation applied to (17.63) yields

$$
    \ddot{Y} _ {i t}=\ddot{X} _ {i t}^{\prime} \beta+\ddot{\varepsilon} _ {i t} \qquad (17.66)
$$

which is invariant to both $v _ {t}$ and $u _ {i}$. The **two-way within estimator** is least squares applied to (17.66).

For the unbalanced case there are two computational approaches to implement the estimator. Both are based on the realization that the estimator is equivalent to including dummy variables for all time periods. Let $\tau _ {t}$ be a set of $T$ dummy variables where the $t^{\text {th }}$ indicates the $t^{\text {th }}$ time period. Thus the $t^{\text {th }}$ element of $\tau _ {t}$ is 1 and the remaining elements are zero. Set $v=\left(v _ {1}, \ldots, v _ {T}\right)^{\prime}$ as the vector of time fixed effects. Notice that $v _ {t}=\tau _ {t}^{\prime} v$. We can write the two-way model as

$$
    Y _ {i t}=X _ {i t}^{\prime} \beta+\tau _ {t}^{\prime} v+u _ {i}+\varepsilon _ {i t} . \qquad (17.67)
$$

This is the dummy variable representation of the two-way error components model.

Model (17.67) can be estimated by one-way fixed effects with regressors $X _ {i t}$ and $\tau _ {t}$ and coefficient vectors $\beta$ and $v$. This can be implemented by standard one-way fixed effects methods including xtreg or areg in Stata. This produces estimates of the slopes $\beta$ as well as the time effects $v$. To achieve identification one time dummy variable is omitted from $\tau _ {t}$ so the estimated time effects are all relative to this baseline time period. This is the most common method in practice to estimate a two-way fixed effects model. As the number of time periods is typically modest this is a computationally attractive approach.

**Note (addendum).** Mathematical completion: (1) *Ordering and spectral inverse of (17.64)*: Notice that (17.64) $\boldsymbol{\Omega} = \sigma _ {v}^{2}(𝑰 _ {T} \otimes 𝟏 _ {N}𝟏 _ {N}^{\prime}) + \sigma _ {u}^{2}(𝟏 _ {T}𝟏 _ {T}^{\prime} \otimes 𝑰 _ {N}) + \sigma _ {\varepsilon}^{2}𝑰 _ {NT}$ stacks $𝒆$ *slowly by* $t = 1, \dots, T$ *and quickly by* $i = 1, \dots, N$ (opposite to the individual-major stacking in Section 17.3, where the first two Kronecker factors swap). Defining the four mutually orthogonal symmetric idempotent projectors $𝑸 _ {1} := 𝑴 _ {T} \otimes 𝑴 _ {N}$ (two-way within operator producing $\ddot{Y} _ {it}$ in (17.65), rank $(N - 1)(T - 1){}$), $𝑸 _ {2} := 𝑴 _ {T} \otimes 𝑷 _ {N}$ (rank $T - 1$), $𝑸 _ {3} := 𝑷 _ {T} \otimes 𝑴 _ {N}$ (rank $N - 1$), and $𝑸 _ {4} := 𝑷 _ {T} \otimes 𝑷 _ {N}$ (grand mean, rank ${1}$) satisfying $\sum _ {m=1}^{4}𝑸 _ {m} = 𝑰 _ {NT}$ and $𝑸 _ {m}𝑸 _ {\ell} = 𝟎$ ($m \ne \ell$), direct expansion gives the exact spectral decomposition $\boldsymbol{\Omega} = \lambda _ {1}𝑸 _ {1} + \lambda _ {2}𝑸 _ {2} + \lambda _ {3}𝑸 _ {3} + \lambda _ {4}𝑸 _ {4}$ with eigenvalues $\lambda _ {1} = \sigma _ {\varepsilon}^{2}$, $\lambda _ {2} = \sigma _ {\varepsilon}^{2} + N\sigma _ {v}^{2}$, $\lambda _ {3} = \sigma _ {\varepsilon}^{2} + T\sigma _ {u}^{2}$, and $\lambda _ {4} = \sigma _ {\varepsilon}^{2} + T\sigma _ {u}^{2} + N\sigma _ {v}^{2}$ (Baltagi (2023, Chapter 3); Wallace and Hussain (1969)), whence $\boldsymbol{\Omega}^{-1} = \sum _ {m=1}^{4}\lambda _ {m}^{-1}𝑸 _ {m}$ and $\boldsymbol{\Omega}^{-1/2} = \sum _ {m=1}^{4}\lambda _ {m}^{-1/2}𝑸 _ {m}$ whenever $\sigma _ {\varepsilon}^{2} \gt 0, \sigma _ {u}^{2} \ge 0, \sigma _ {v}^{2} \ge 0$! Note an essential asymptotic contrast in two-way random effects: if $T$ is fixed as $N \to \infty$, there are only $T$ realizations of $v _ {1}, \dots, v _ {T}$, so $\sigma _ {v}^{2}$ *cannot* be consistently estimated and cross-sectional correlation $\mathop{\mathrm{cov}}\nolimits(e _ {it}, e _ {jt}) = \sigma _ {v}^{2}$ breaks cross-unit independence unless $v _ {t}$ is absorbed as $T - 1$ fixed time dummies ((17.67)). (2) *Balanced vs unbalanced two-way FE and two-way Mundlak*: On a balanced panel ($N \ge 2, T \ge 2$), $𝑸 _ {1}$ has rank $(N - 1)(T - 1)$, eliminates any regressor of the additive form $a _ {i} + b _ {t}$, yields classical residual variance degrees of freedom $N T - N - T + 1 - k = (N - 1)(T - 1) - k$ (one collinearity $\sum _ {i} d _ {i} = \sum _ {t}\tau _ {t} = 𝟏 _ {n}$ between individual and time dummies), and satisfies the two-way Mundlak equivalence (Wooldridge (2025) / Arkhangelsky and Imbens (2024, Section 2)): OLS of $Y _ {i t}$ on $(1, X _ {it}^{\prime}, \bar{X} _ {i}^{\prime}, \widetilde{X} _ {t}^{\prime})$ equals $\widehat{\beta} _ {\mathrm{twfe}}$ on balanced panels, whereas on *unbalanced* panels naive double-demeaning (17.65) does **not** annihilate $u _ {i} + v _ {t}$ (because $T _ {i}^{-1}\sum _ {t \in S _ {i}} v _ {t}$ depends on $i$ and $N _ {t}^{-1}\sum _ {i \in S _ {t}} u _ {i}$ depends on $t$!), requiring dummy-variable within regression (17.67) or `Procedure (17.27 two-step residual regression for unbalanced two-way fixed effects)`.

**Note.** Section 17.27 Two-Way Error Components. Source passage: Ch_17/Ch_17.md, lines 1335-1398; manuscript p. 629-631.

**Note (references).** (1) Arkhangelsky, D. and Imbens, G. W. (2024). "Fixed effects and the generalized Mundlak estimator." The Review of Economic Studies, 91(5), 2545–2571. · [DOI 10.1093/restud/rdad089](https://doi.org/10.1093/restud/rdad089) (2) Baltagi, B. H. (2023). "The two-way Mundlak estimator." Econometric Reviews, 42(2), 240–246. · [DOI 10.1080/07474938.2023.2178139](https://doi.org/10.1080/07474938.2023.2178139) (3) Wallace, T. D. and Ashiq Hussain (1969): “The use of error components models in combining cross section with time series data,” *Econometrica*, 37, 55-72. · [DOI 10.2307/1909205](https://doi.org/10.2307/1909205) (4) Wooldridge, J. M. (2025). "Two-way fixed effects, the two-way Mundlak regression, and difference-in-differences estimators." Empirical Economics, 69, 2545–2587. · [DOI 10.1007/s00181-025-02807-z](https://doi.org/10.1007/s00181-025-02807-z)
