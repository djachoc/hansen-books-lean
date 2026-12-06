[Econometrics: records](../README.md) / [`ch17`](README.md)

### Result (17.6 conditional unbiasedness and variance of random effects GLS)

**Depends on:** Assumption 17.1, Definition (17.6 random effects GLS estimator and cluster-robust variance estimator)

**Regime.** known variance components; conditional on X across independent individuals; inherited: Assumption 17.1

**Delivers.** finite-sample conditional unbiasedness and conditional variance matrix (17.11) of the random effects GLS estimator

**Statement.**
Thus $\widehat{\beta} _ {\text {gls }}$ is conditionally unbiased for $\beta$. The conditional variance of $\widehat{\beta} _ {\text {gls }}$ is

$$
    𝑽 _ {\mathrm{gls}}=\left(\sum _ {i=1}^{n} \mkern0mu 𝑿 _ {i}^{\prime} \mkern0mu \Omega _ {i}^{-1} 𝑿 _ {i}\right)^{-1} \sigma _ {\varepsilon}^{2} . \qquad (17.11)
$$

**Proof.**
We now describe some statistical properties of the estimator under Assumption 17.1. By linearity

$$
    \widehat{\beta} _ {\mathrm{gls}}-\beta=\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} \mkern0mu \Omega _ {i}^{-1} 𝑿 _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} \mkern0mu \Omega _ {i}^{-1} 𝒆 _ {i}\right) .
$$

Thus

$$
    𝔼\left[\widehat{\beta} _ {\text {gls }}-\beta \mid 𝑿\right]=\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} \mkern0mu \Omega _ {i}^{-1} 𝑿 _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} \mkern0mu \Omega _ {i}^{-1} 𝔼\left[𝒆 _ {i} \mid 𝑿 _ {i}\right]\right)=0 .
$$

**Note (printed slip).** Equation (17.11) prints upper summation limit $n$ instead of $N$ in the sum over individuals $i$.

**Note (addendum).** Mathematical completion (complete hypotheses and omitted proof of (17.11)): Assume $𝒀 _ {i} = 𝑿 _ {i}\beta + 𝒆 _ {i}$ ($i = 1, \dots, N$) with known $\sigma _ {\varepsilon}^{2} \gt 0, \sigma _ {u}^{2} \ge 0$, full column rank $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ (hence $𝑮 _ {N} := \sum _ {i=1}^{N}𝑿 _ {i}^{\prime}\boldsymbol{\Omega} _ {i}^{-1}𝑿 _ {i} \gt 𝟎$), and `Assumption 17.1` strengthened to condition on the full-sample regressor matrix $𝑿$ with cross-individual conditional orthogonality $𝔼[𝒆 _ {i} \mid 𝑿] = 𝟎$, $𝔼[𝒆 _ {i}𝒆 _ {i}^{\prime} \mid 𝑿] = \sigma _ {\varepsilon}^{2}\boldsymbol{\Omega} _ {i}$, and $𝔼[𝒆 _ {i}𝒆 _ {j}^{\prime} \mid 𝑿] = 𝟎$ for all $i \ne j$ (which follows automatically from `Assumption 17.1` when $(𝒆 _ {i}, 𝑿 _ {i}) _ {i=1}^{N}$ are mutually independent across individuals). Since $𝑮 _ {N}$ and $𝑿 _ {i}^{\prime}\boldsymbol{\Omega} _ {i}^{-1}$ are $\sigma(𝑿)$-measurable, `Theorem 2.3` gives $𝔼[\widehat{\beta} _ {\mathrm{gls}} - \beta \mid 𝑿] = 𝑮 _ {N}^{-1}\sum _ {i=1}^{N}𝑿 _ {i}^{\prime}\boldsymbol{\Omega} _ {i}^{-1}𝔼[𝒆 _ {i} \mid 𝑿] = 𝟎$ a.s. Using this zero conditional mean, the conditional covariance matrix is $𝑽 _ {\mathrm{gls}}$ ${} := 𝔼[(\widehat{\beta} _ {\mathrm{gls}} - \beta)(\widehat{\beta} _ {\mathrm{gls}} - \beta)^{\prime} \mid 𝑿]$ ${} = 𝑮 _ {N}^{-1}\bigl(\sum _ {i=1}^{N}\sum _ {j=1}^{N}𝑿 _ {i}^{\prime}\boldsymbol{\Omega} _ {i}^{-1}𝔼[𝒆 _ {i}𝒆 _ {j}^{\prime} \mid 𝑿]\boldsymbol{\Omega} _ {j}^{-1}𝑿 _ {j}\bigr)𝑮 _ {N}^{-1}$ ${} = 𝑮 _ {N}^{-1}\bigl(\sum _ {i=1}^{N}𝑿 _ {i}^{\prime}\boldsymbol{\Omega} _ {i}^{-1}(\sigma _ {\varepsilon}^{2}\boldsymbol{\Omega} _ {i})\boldsymbol{\Omega} _ {i}^{-1}𝑿 _ {i}\bigr)𝑮 _ {N}^{-1}$ ${} = \sigma _ {\varepsilon}^{2}𝑮 _ {N}^{-1}𝑮 _ {N}𝑮 _ {N}^{-1}$ ${} = \sigma _ {\varepsilon}^{2}\bigl(\sum _ {i=1}^{N}𝑿 _ {i}^{\prime}\boldsymbol{\Omega} _ {i}^{-1}𝑿 _ {i}\bigr)^{-1}$, establishing (17.11) (with upper summation limit $N$ in place of printed $n$).

**Note.** Conditional unbiasedness is derived in the two displays immediately preceding the statement; the variance formula (17.11) is deferred to Exercise 17.1(a). Section 17.6 Random Effects. Source passage: Ch_17/Ch_17.md, lines 296-300; proof lines 284-294; manuscript p. 606.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/FiniteMoments.lean#L72-L127)
