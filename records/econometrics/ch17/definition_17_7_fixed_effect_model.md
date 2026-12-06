[Econometrics: records](../README.md) / [`ch17`](README.md)

### Definition (17.7 fixed effect model)

**Depends on:** Definition (17.5 one-way error component model)

**Statement.**
Consider the one-way error component regression model

$$
    Y _ {i t}=X _ {i t}^{\prime} \beta+u _ {i}+\varepsilon _ {i t} \qquad (17.15)
$$

or

$$
    𝒀 _ {i}=𝑿 _ {i} \beta+𝟏 _ {i} u _ {i}+\boldsymbol{\varepsilon} _ {i} . \qquad (17.16)
$$

In many applications it is useful to interpret the individual-specific effect $u _ {i}$ as a time-invariant unobserved missing variable. For example, in a wage regression $u _ {i}$ may be the unobserved ability of individual $i$. In the investment model (17.3) $u _ {i}$ may be a firm-specific productivity factor.

When $u _ {i}$ is interpreted as an omitted variable it is natural to expect it to be correlated with the regressors $X _ {i t}$. This is especially the case when $X _ {i t}$ includes choice variables.

In the econometrics literature if the stochastic structure of $u _ {i}$ is treated as unknown and possibly correlated with $X _ {i t}$ then $u _ {i}$ is called a **fixed effect**.

**Referenced equations:**

$$
    I _ {i t}=\beta _ {1} Q _ {i t-1}+\beta _ {2} D _ {i t-1}+\beta _ {3} C F _ {i t-1}+\beta _ {4} T _ {i}+e _ {i t} \qquad (17.3)
$$

**Note (addendum).** Mathematical completion: In the probability-theoretic formulation of (17.15), $u _ {i}$ is a bona fide random variable on $(\Omega, ℱ, ℙ)$ whose joint distribution with $𝑿 _ {i}$ is left completely unrestricted (Section 17.25; Mundlak (1978, Section 2)). Under i.i.d. balanced-panel sampling with $𝔼[X _ {is}\varepsilon _ {it}] = 0$ for all $s, t$, $𝔼[\Vert X _ {it}\Vert^{2}] \lt \infty$, and $𝔼[u _ {i}^{2}] \lt \infty$, if $𝔼[\bar{X} _ {i}u _ {i}] \ne 𝟎$ then for fixed $T$ both pooled OLS and random-effects GLS suffer non-vanishing asymptotic omitted-variable bias: $\mathop{\mathrm{plim}}\nolimits _ {N \to \infty}(\widehat{\beta} _ {\mathrm{pool}} - \beta) = (𝔼[\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i}] + T𝔼[\bar{X} _ {i}\bar{X} _ {i}^{\prime}])^{-1}(T𝔼[\bar{X} _ {i}u _ {i}])$ and $\mathop{\mathrm{plim}}\nolimits _ {N \to \infty}(\widehat{\beta} _ {\mathrm{gls}} - \beta) = (𝔼[\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i}] + T\rho^{2}𝔼[\bar{X} _ {i}\bar{X} _ {i}^{\prime}])^{-1}(T\rho^{2}𝔼[\bar{X} _ {i}u _ {i}])$ (Mundlak (1978, Eqs. 3.7–3.8), where $\rho^{2} = \sigma _ {\varepsilon}^{2}/(\sigma _ {\varepsilon}^{2} + T\sigma _ {u}^{2}) \gt 0$ makes the RE bias vanish only as $T \to \infty$).

**Note.** Section 17.7 Fixed Effect Model. Source passage: Ch_17/Ch_17.md, lines 330-344, 348-348; manuscript p. 607-608.

**Note (references).** (1) Mundlak, Y. (1978). "On the Pooling of Time Series and Cross Section Data." Econometrica, 46(1), 69–85. · [DOI 10.2307/1913646](https://doi.org/10.2307/1913646)
