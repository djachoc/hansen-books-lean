[Econometrics: records](../README.md) / [`ch17`](README.md)

### Result (17.10 GLS on first-differenced equation equals fixed effects estimator)

**Depends on:** Definition (17.9 fixed effects estimator), Definition (17.10 first-differencing transformation and differenced estimator)

**Regime.** fixed effects model with serially uncorrelated and homoskedastic idiosyncratic errors across t

**Delivers.** algebraic equality of GLS on the first-differenced equation with the fixed effects estimator and Gauss-Markov efficiency over first-differenced OLS

**Statement.**
What we have shown is that under i.i.d. errors, GLS applied to the first-differenced equation precisely equals the fixed effects estimator. Since the Gauss-Markov theorem shows that GLS has lower variance than least squares, this means that the fixed effects estimator is more efficient than first differencing under the assumption that $\varepsilon _ {i t}$ is i.i.d.

This argument extends to any other transformation which eliminates the fixed effect. GLS applied after such a transformation is equal to the fixed effects estimator and is more efficient than least squares applied after the same transformation under i.i.d. errors. This shows that the fixed effects estimator is Gauss-Markov efficient in the class of estimators which eliminate the fixed effect, under these assumptions.

**Referenced equations:**

$$
    \Delta 𝒀 _ {i}=\Delta 𝑿 _ {i} \beta+\Delta \boldsymbol{\varepsilon} _ {i} . \qquad (17.29)
$$

**Proof.**
When the errors $\varepsilon _ {i t}$ are serially uncorrelated and homoskedastic then the error $\Delta \boldsymbol{\varepsilon} _ {i}=𝑫 _ {i} \boldsymbol{\varepsilon} _ {i}$ in (17.29) has covariance matrix $𝑯 \sigma _ {\varepsilon}^{2}$ where

$$
    𝑯=𝑫 _ {i} 𝑫 _ {i}^{\prime}=\left(\begin{array}{cccc}
    2 & -1 & 0 & 0 \cr
    -1 & 2 & \ddots & 0 \cr
    0 & \ddots & \ddots & -1 \cr
    0 & 0 & -1 & 2
    \end{array}\right) . \qquad (17.31)
$$

We can reduce estimation variance by using GLS. When the errors $\varepsilon _ {i t}$ are i.i.d. (serially uncorrelated and homoskedastic), this is

$$
    \begin{aligned}
    \widetilde{\beta} _ {\Delta} & =\left(\sum _ {i=1}^{N} \Delta 𝑿 _ {i}^{\prime} 𝑯^{-1} \Delta 𝑿 _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \Delta 𝑿 _ {i}^{\prime} 𝑯^{-1} \Delta 𝒀 _ {i}\right) \cr
    & =\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} \mkern0mu 𝑫 _ {i}^{\prime}\left(𝑫 _ {i} 𝑫 _ {i}^{\prime}\right)^{-1} 𝑫 _ {i} 𝑿 _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} \mkern0mu 𝑫 _ {i}^{\prime}\left(𝑫 _ {i} 𝑫 _ {i}^{\prime}\right)^{-1} 𝑫 _ {i} 𝒀 _ {i}\right) \cr
    & =\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} 𝑴 _ {i} 𝑿 _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} 𝑴 _ {i} 𝒀 _ {i}\right)
    \end{aligned}
$$

where $𝑴 _ {i}=𝑫 _ {i}^{\prime}\left(𝑫 _ {i} 𝑫 _ {i}^{\prime}\right)^{-1} 𝑫 _ {i}$. Recall, the matrix $𝑫 _ {i}$ is $\left(T _ {i}-1\right) \times T _ {i}$ with rank $T _ {i}-1$ and is orthogonal to the vector of ones $𝟏 _ {i}$. This means $𝑴 _ {i}$ projects orthogonally to $𝟏 _ {i}$ and thus equals the within transformation matrix. Hence $\widetilde{\beta} _ {\Delta}=\widehat{\beta} _ {\mathrm{fe}}$, the fixed effects estimator!

**Note (addendum).** Mathematical completion (complete proof for $𝑫 _ {i}$ and arbitrary fixed-effect-eliminating transformations): Assume $T _ {i} \ge 2$ for all $i = 1, \dots, N$ (singleton units with $T _ {i} = 1$ carry zero information on $\beta$ after eliminating $u _ {i}$), $\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} \gt 𝟎$, $\sigma _ {\varepsilon}^{2} \gt 0$, and conditional moments (17.18) and (17.25)–(17.26) given $𝑿$ across mutually uncorrelated individuals. (1) *Invertibility of* $𝑯 _ {i} = 𝑫 _ {i}𝑫 _ {i}^{\prime}$ *and projection identity*: Note that $𝑯$ in (17.31) has dimension $(T _ {i} - 1) \times (T _ {i} - 1)$ (so it depends on $T _ {i}$ in unbalanced panels). If $v \in ℝ^{T _ {i}-1}$ satisfies $𝑫 _ {i}^{\prime}v = 𝟎$, reading the entries $(-v _ {1}, v _ {1} - v _ {2}, \dots, v _ {T _ {i}-2} - v _ {T _ {i}-1}, v _ {T _ {i}-1})^{\prime} = 𝟎$ gives $v = 𝟎$, so $\mathop{\mathrm{rank}}\nolimits(𝑫 _ {i}) = T _ {i} - 1$ and $𝑯 _ {i} = 𝑫 _ {i}𝑫 _ {i}^{\prime} \gt 𝟎$ is invertible (with explicit inverse $(𝑯 _ {i}^{-1}) _ {rs} = \min(r, s) - rs/T _ {i}$ for $1 \le r, s \le T _ {i} - 1$). Setting $𝑷 _ {𝑫 _ {i}^{\prime}} := 𝑫 _ {i}^{\prime}(𝑫 _ {i}𝑫 _ {i}^{\prime})^{-1}𝑫 _ {i}$, $𝑷 _ {𝑫 _ {i}^{\prime}}$ is the orthogonal projector onto $\mathop{\mathrm{col}}\nolimits(𝑫 _ {i}^{\prime})$; since $𝑫 _ {i}𝟏 _ {i} = 𝟎$ implies $\mathop{\mathrm{col}}\nolimits(𝑫 _ {i}^{\prime}) \subseteq \mathop{\mathrm{span}}\nolimits(𝟏 _ {i})^{\perp}$ and both subspaces of $ℝ^{T _ {i}}$ have dimension $T _ {i} - 1$, they coincide, proving $𝑷 _ {𝑫 _ {i}^{\prime}} = 𝑰 _ {i} - T _ {i}^{-1}𝟏 _ {i}𝟏 _ {i}^{\prime} = 𝑴 _ {i}$ and $\widetilde{\beta} _ {\Delta} = \widehat{\beta} _ {\mathrm{fe}}$. (2) *Extension to arbitrary invariant linear transformations*: Let $𝑳 _ {i} \in ℝ^{m _ {i} \times T _ {i}}$ be *any* matrix annihilating $u _ {i}$, i.e. $𝑳 _ {i}𝟏 _ {i} = 𝟎$; then $\mathop{\mathrm{col}}\nolimits(𝑳 _ {i}^{\prime}) \subseteq \mathop{\mathrm{span}}\nolimits(𝟏 _ {i})^{\perp} = \mathop{\mathrm{col}}\nolimits(𝑴 _ {i})$. If $\mathop{\mathrm{rank}}\nolimits(𝑳 _ {i}) = T _ {i} - 1$ (maximal invariant rank; if $m _ {i} \gt T _ {i} - 1$, $𝑳 _ {i}𝑳 _ {i}^{\prime}$ is singular and GLS uses the Moore–Penrose pseudoinverse $(𝑳 _ {i}𝑳 _ {i}^{\prime})^{+}$), then $𝑳 _ {i}^{\prime}(𝑳 _ {i}𝑳 _ {i}^{\prime})^{+}𝑳 _ {i} = 𝑷 _ {\mathop{\mathrm{col}}\nolimits(𝑳 _ {i}^{\prime})} = 𝑴 _ {i}$, so GLS on $𝑳 _ {i}𝒀 _ {i} = 𝑳 _ {i}𝑿 _ {i}\beta + 𝑳 _ {i}\boldsymbol{\varepsilon} _ {i}$ equals $\widehat{\beta} _ {\mathrm{fe}}$; and for any linear estimator $\widetilde{\beta} = \sum _ {i=1}^{N}𝑪 _ {i}^{\prime}𝒀 _ {i}$ invariant to $(u _ {1}, \dots, u _ {N})$ ($𝑪 _ {i}^{\prime}𝟏 _ {i} = 𝟎$, hence $𝑪 _ {i} = 𝑴 _ {i}𝑪 _ {i}$) and conditionally unbiased ($\sum _ {i=1}^{N}𝑪 _ {i}^{\prime}\dot{𝑿} _ {i} = 𝑰 _ {k}$), setting $𝑬 _ {i} := 𝑪 _ {i} - \dot{𝑿} _ {i}(\dot{𝑿}^{\prime}\dot{𝑿})^{-1}$ gives $\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}𝑬 _ {i} = 𝟎$ and $\mathop{\mathrm{var}}\nolimits[\widetilde{\beta} \mid 𝑿] - 𝑽 _ {\mathrm{fe}}^{0} = \sigma _ {\varepsilon}^{2}\sum _ {i=1}^{N}𝑬 _ {i}^{\prime}𝑬 _ {i} \ge 𝟎$! (Conversely, at the opposite extreme where $\varepsilon _ {it} = \varepsilon _ {i,t-1} + \nu _ {it}$ is a random walk with homoskedastic serially uncorrelated $\nu _ {it}$, $\Delta\varepsilon _ {it} = \nu _ {it}$ is spherical, so `Theorem 4.4` implies $\widehat{\beta} _ {\Delta}$ is BLUE among invariant estimators and dominates $\widehat{\beta} _ {\mathrm{fe}}$.)

**Note.** Proved in the preceding paragraphs by showing that $𝑫 _ i' (𝑫 _ i 𝑫 _ i')^{-1} 𝑫 _ i$ projects orthogonally to $𝟏 _ i$ and therefore equals the within operator $𝑴 _ i$. Section 17.10 Differenced Estimator. Source passage: Ch_17/Ch_17.md, lines 609-611; proof lines 586-607; manuscript p. 613.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/FirstDifferences.lean#L74-L142). Also: [`result_17_10_gls_first_differenced_equation_panel`](../../../lean/Hansen_METRICS/Ch17/FirstDifferences.lean#L144-L190)
