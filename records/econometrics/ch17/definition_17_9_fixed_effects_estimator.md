[Econometrics: records](../README.md) / [`ch17`](README.md)

### Definition (17.9 fixed effects estimator)

**Depends on:** Definition (17.7 fixed effect model), Definition (17.8 within transformation and demeaning operators)

**Statement.**
Consider least squares applied to the demeaned equation (17.21) or equivalently (17.22). This is

$$
    \begin{aligned}
    \widehat{\beta} _ {\mathrm{fe}} & =\left(\sum _ {i=1}^{N} \sum _ {t \in S _ {i}} \dot{X} _ {i t} \dot{X} _ {i t}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{N} \sum _ {t \in S _ {i}} \dot{X} _ {i t} \dot{Y} _ {i t}\right) \cr
    & =\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \dot{𝒀} _ {i}\right) \cr
    & =\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} 𝑴 _ {i} 𝑿 _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} 𝑴 _ {i} 𝒀 _ {i}\right) .
    \end{aligned}
$$

This is known as the **fixed-effects** or **within** estimator of $\beta$. It is called the fixed-effects estimator because it is appropriate for the fixed effects model (17.15). It is called the within estimator because it is based on the variation of the data within each individual.

The above definition implicitly assumes that the matrix $\sum _ {i=1}^{N} \dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i}$ is full rank. This requires that all components of $X _ {i t}$ have time variation for at least some individuals in the sample.

The fixed effects residuals are

$$
    \begin{aligned}
    \widehat{\varepsilon} _ {i t} & =\dot{Y} _ {i t}-\dot{X} _ {i t}^{\prime} \widehat{\beta} _ {\mathrm{fe}} \cr
    \widehat{\boldsymbol{\varepsilon}} _ {i} & =\dot{𝒀} _ {i}-\dot{𝑿} _ {i} \widehat{\beta} _ {\mathrm{fe}} . \qquad (17.23)
    \end{aligned}
$$

**Referenced equations:**

$$
    Y _ {i t}=X _ {i t}^{\prime} \beta+u _ {i}+\varepsilon _ {i t} \qquad (17.15)
$$

$$
    \dot{Y} _ {i t}=\dot{X} _ {i t}^{\prime} \beta+\dot{\varepsilon} _ {i t} \qquad (17.21)
$$

$$
    \dot{𝒀} _ {i}=\dot{𝑿} _ {i} \beta+\dot{\boldsymbol{\varepsilon}} _ {i} . \qquad (17.22)
$$

**Note (addendum).** Mathematical completion: Equivalence of the three displayed formulas for $\widehat{\beta} _ {\mathrm{fe}}$ follows from symmetry ($𝑴 _ {i}^{\prime} = 𝑴 _ {i}$) and idempotence ($𝑴 _ {i}^{2} = 𝑴 _ {i}$) of $𝑴 _ {i}$: $\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} = (𝑴 _ {i}𝑿 _ {i})^{\prime}(𝑴 _ {i}𝑿 _ {i}) = 𝑿 _ {i}^{\prime}𝑴 _ {i}^{\prime}𝑴 _ {i}𝑿 _ {i} = 𝑿 _ {i}^{\prime}𝑴 _ {i}𝑿 _ {i}$ and $\dot{𝑿} _ {i}^{\prime}\dot{𝒀} _ {i} = 𝑿 _ {i}^{\prime}𝑴 _ {i}𝒀 _ {i} = \dot{𝑿} _ {i}^{\prime}𝒀 _ {i}$ (showing that demeaning $𝒀 _ {i}$ is optional once $𝑿 _ {i}$ is demeaned, though (17.23) $\widehat{\boldsymbol{\varepsilon}} _ {i} = \dot{𝒀} _ {i} - \dot{𝑿} _ {i}\widehat{\beta} _ {\mathrm{fe}}$ *must* use demeaned $\dot{𝒀} _ {i}$). Unique existence of $\widehat{\beta} _ {\mathrm{fe}}$ requires $\dot{𝑿}^{\prime}\dot{𝑿} = \sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} \gt 𝟎$, which necessitates $\sum _ {i=1}^{N}\max(T _ {i} - 1, 0) = n - N \ge k$ (since $\mathop{\mathrm{rank}}\nolimits(\dot{𝑿} _ {i}) \le \min(T _ {i} - 1, k){}$) and rules out any linear combination $c \in ℝ^{k} \setminus \lbrace 𝟎\rbrace$ for which $X _ {it}^{\prime}c$ is constant over $t \in S _ {i}$ for every $i$. By construction, the residuals (17.23) satisfy both within-unit zero sum $𝟏 _ {i}^{\prime}\widehat{\boldsymbol{\varepsilon}} _ {i} = 𝟏 _ {i}^{\prime}𝑴 _ {i}(𝒀 _ {i} - 𝑿 _ {i}\widehat{\beta} _ {\mathrm{fe}}) = 0$ for every $i = 1, \dots, N$ and normal-equation orthogonality $\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\widehat{\boldsymbol{\varepsilon}} _ {i} = 𝟎$.

**Note.** Section 17.9 Fixed Effects Estimator. Source passage: Ch_17/Ch_17.md, lines 480-501; manuscript p. 611.
