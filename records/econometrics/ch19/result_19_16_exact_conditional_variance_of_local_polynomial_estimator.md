[Econometrics: records](../README.md) / [`ch19`](README.md)

### Result (19.16 exact conditional variance of local polynomial estimator)

**Depends on:** Definition (19.1 nonparametric regression model), Definition (19.5 local polynomial estimator)

**Regime.** independent observations conditional on regressor vector X with heteroskedastic error covariance D = diag(sigma^2(X_1), ..., sigma^2(X_n)); inherited: Definition (19.1 nonparametric regression model), Definition (19.5 local polynomial estimator)

**Delivers.** exact finite-sample conditional covariance matrix V\_{beta-hat}(x) = (Z'KZ)^{-1}(Z'KDKZ)(Z'KZ)^{-1}

**Statement.**

$$
    𝑽 _ {\widehat{\beta}}(x)=\mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]=\left(𝒁^{\prime} 𝑲 𝒁\right)^{-1}\left(𝒁^{\prime} 𝑲 𝑫 𝑲 𝒁\right)\left(𝒁^{\prime} 𝑲 𝒁\right)^{-1}
$$

where $𝑫=\mathop{\mathrm{diag}}\nolimits\left(\sigma^{2}\left(X _ {1}\right), \ldots \sigma^{2}\left(X _ {n}\right)\right)$.

**Proof.**
It is relatively straightforward to calculate the exact conditional variance of the Nadaraya-Watson, local linear, or local polynomial estimator. The estimators can be written as

$$
    \widehat{\beta}(x)=\left(𝒁^{\prime} 𝑲 𝒁\right)^{-1}\left(𝒁^{\prime} 𝑲 𝒀\right)=\left(𝒁^{\prime} 𝑲 𝒁\right)^{-1}\left(𝒁^{\prime} 𝑲 𝒎\right)+\left(𝒁^{\prime} 𝑲 𝒁\right)^{-1}\left(𝒁^{\prime} 𝑲 𝒆\right)
$$

where $𝒎$ is the $n \times 1$ vector of means $m\left(X _ {i}\right)$. The first component is a function only of the regressors and the second is linear in the error $𝒆$. Thus conditionally on the regressors $𝑿$,

**Note (addendum).** Mathematical completion: Assume $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ are mutually independent with $𝔼[e _ {i} \mid X _ {i}] = 0$ and $𝔼[e _ {i}^{2} \mid X _ {i}] = \sigma^{2}(X _ {i}) \lt \infty$ a.s., and evaluate on the $\sigma(𝑿)$-measurable event $\lbrace\det(𝒁^{\prime}𝑲𝒁) \gt 0\rbrace$ (which holds if and only if at least $p + 1$ observations have distinct $X _ {i}$ in $\lbrace v : K((v - x)/h) \gt 0\rbrace$). By mutual independence of $((e _ {i}, X _ {i})) _ {i=1}^{n}$, the error vector $𝒆 = (e _ {1}, \dots, e _ {n})^{\prime}$ satisfies $𝔼[𝒆 \mid 𝑿] = 𝟎$ a.s. and $\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] = 𝔼[𝒆𝒆^{\prime} \mid 𝑿] = \mathop{\mathrm{diag}}\nolimits(\sigma^{2}(X _ {1}), \dots, \sigma^{2}(X _ {n})) = 𝑫$ a.s. On $\lbrace\det(𝒁^{\prime}𝑲𝒁) \gt 0\rbrace$, the $(p + 1) \times n$ smoother matrix $𝑨(𝑿) := (𝒁^{\prime}𝑲𝒁)^{-1}𝒁^{\prime}𝑲$ and conditional mean vector $𝑨(𝑿)𝒎$ are $\sigma(𝑿)$-measurable, so $\widehat{\beta}(x) - 𝔼[\widehat{\beta}(x) \mid 𝑿] = 𝑨(𝑿)𝒆$; since $𝑲^{\prime} = 𝑲$ and $(𝒁^{\prime}𝑲𝒁)^{-1}$ is symmetric, $\mathop{\mathrm{var}}\nolimits[\widehat{\beta}(x) \mid 𝑿] = 𝑨(𝑿)𝔼[𝒆𝒆^{\prime} \mid 𝑿]𝑨(𝑿)^{\prime} = (𝒁^{\prime}𝑲𝒁)^{-1}(𝒁^{\prime}𝑲𝑫𝑲𝒁)(𝒁^{\prime}𝑲𝒁)^{-1}$. Because $𝑫 \ge 0$, $𝑽 _ {\widehat{\beta}}(x)$ is symmetric positive semidefinite, and $𝑽 _ {\widehat{\beta}}(x) \gt 0$ whenever at least $p + 1$ distinct $X _ {i}$ satisfy $K((X _ {i} - x)/h) \gt 0$ and $\sigma^{2}(X _ {i}) \gt 0$.

**Note.** Derived immediately before the statement by decomposing $\widehat{\beta}(x)$ into its nonrandom conditional-mean term $(𝒁'𝑲𝒁)^{-1}(𝒁'𝑲𝒎)$ and its linear-in-error term $(𝒁'𝑲𝒁)^{-1}(𝒁'𝑲𝒆)$. Section 19.16 Variance Estimation and Standard Errors. Source passage: Ch_19/Ch_19.md, lines 648-652; proof lines 640-646; manuscript p. 690.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch19/ConditionalVariance.lean#L303-L369). Also: [`result_19_16_exact_conditional_variance_local_ll`](../../../lean/Hansen_METRICS/Ch19/ConditionalVariance.lean#L433-L474)
