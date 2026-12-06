[Econometrics: records](../README.md) / [`ch17`](README.md)

### Result (17.6 Gauss-Markov efficiency of random effects GLS Eq. 17.13)

**Depends on:** Assumption 17.1, Definition (17.4 pooled regression model and estimator), Result (17.6 conditional unbiasedness and variance of random effects GLS), Exercise 17.1

**Regime.** known variance components; conditional on X across independent individuals; inherited: Assumption 17.1

**Delivers.** Loewner-order variance dominance V_gls <= V_pool of random effects GLS over pooled OLS

**Statement.**
Now let's compare $\widehat{\beta} _ {\text {gls }}$ with the pooled estimator $\widehat{\beta} _ {\text {pool }}$. Under Assumption 17.1 the latter is also conditionally unbiased for $\beta$ and has conditional variance

$$
    𝑽 _ {\text {pool }}=\left(\sum _ {i=1}^{n} \mkern0mu 𝑿 _ {i}^{\prime} 𝑿 _ {i}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu 𝑿 _ {i}^{\prime} \Omega _ {i} 𝑿 _ {i}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu 𝑿 _ {i}^{\prime} 𝑿 _ {i}\right)^{-1} . \qquad (17.12)
$$

Using the algebra of the Gauss-Markov Theorem we deduce that

$$
    𝑽 _ {\text {gls }} \leq 𝑽 _ {\text {pool }} \qquad (17.13)
$$

and thus the random effects estimator $\widehat{\beta} _ {\text {gls }}$ is more efficient than the pooled estimator $\widehat{\beta} _ {\text {pool }}$ under Assumption 17.1. (See Exercise 17.1.) The two variance matrices are identical when there is no individual-specific effect (when $\sigma _ {u}^{2}=0$ ) for then $𝑽 _ {\text {gls }}=𝑽 _ {\text {pool }}=\left(𝑿^{\prime} 𝑿\right)^{-1} \sigma _ {\varepsilon}^{2}$.

**Proof.** Not proved in source. The book says: "(See Exercise 17.1.)"

**Note (printed slip).** Equation (17.12) prints upper summation limit $n$ instead of $N$ in all three sums over individuals $i$.

**Note (addendum).** Equation (17.12) prints $\left(\sum _ {i=1}^{n} \mkern0mu 𝑿 _ {i}^{\prime} \Omega _ {i} 𝑿 _ {i}\right)^{-1}$ for the middle factor and omits the scalar factor $\sigma _ {\varepsilon}^{2}$. Because $\mathop{\mathrm{var}}\nolimits[𝒆 _ i \mid 𝑿 _ i] = \sigma _ {\varepsilon}^{2} \Omega _ i$, the conditional variance of $\widehat{\beta} _ {\mathrm{pool}}$ has middle factor $\sigma _ {\varepsilon}^{2} \sum _ {i=1}^{N} 𝑿 _ {i}^{\prime} \Omega _ {i} 𝑿 _ {i}$ without an inverse.

**Note (addendum).** Mathematical completion (omitted proof of corrected (17.12) and Gauss–Markov inequality (17.13)): Maintain the hypotheses of `Result (17.6 conditional unbiasedness and variance of random effects GLS)` ($\sigma _ {\varepsilon}^{2} \gt 0, \sigma _ {u}^{2} \ge 0$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, $𝔼[𝒆 _ {i} \mid 𝑿] = 𝟎$, $𝔼[𝒆 _ {i}𝒆 _ {j}^{\prime} \mid 𝑿] = \delta _ {ij}\sigma _ {\varepsilon}^{2}\boldsymbol{\Omega} _ {i}$), and set $\boldsymbol{\Omega} := \mathop{\mathrm{diag}}\nolimits(\boldsymbol{\Omega} _ {1}, \dots, \boldsymbol{\Omega} _ {N}) \gt 𝟎$ so $\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] = \sigma _ {\varepsilon}^{2}\boldsymbol{\Omega}$. (1) *Proof of corrected (17.12)*: Since $\widehat{\beta} _ {\mathrm{pool}} - \beta = (𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}𝒆$ and $𝔼[\widehat{\beta} _ {\mathrm{pool}} - \beta \mid 𝑿] = 𝟎$, we have $𝑽 _ {\mathrm{pool}} = \mathop{\mathrm{var}}\nolimits[\widehat{\beta} _ {\mathrm{pool}} \mid 𝑿] = (𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿]𝑿(𝑿^{\prime}𝑿)^{-1} = \sigma _ {\varepsilon}^{2}(\sum _ {i=1}^{N}𝑿 _ {i}^{\prime}𝑿 _ {i})^{-1}(\sum _ {i=1}^{N}𝑿 _ {i}^{\prime}\boldsymbol{\Omega} _ {i}𝑿 _ {i})(\sum _ {i=1}^{N}𝑿 _ {i}^{\prime}𝑿 _ {i})^{-1}$ (correcting the printed upper limit $n \to N$, removing the erroneous $^{-1}$ on the middle factor, and restoring $\sigma _ {\varepsilon}^{2}$). (2) *Proof of (17.13) and exact equality condition*: More generally (cf. `Theorem 4.5`), let $\widetilde{\beta} = 𝑨^{\prime}𝒀$ be *any* linear estimator with $\sigma(𝑿)$-measurable $𝑨 \in ℝ^{n \times k}$ that is conditionally unbiased for all $\beta \in ℝ^{k}$, i.e. $𝑨^{\prime}𝑿 = 𝑰 _ {k}$ (in particular $𝑨 _ {\mathrm{pool}} := 𝑿(𝑿^{\prime}𝑿)^{-1}$). Define $𝑨 _ {\mathrm{gls}} := \boldsymbol{\Omega}^{-1}𝑿(𝑿^{\prime}\boldsymbol{\Omega}^{-1}𝑿)^{-1}$ and $𝑫 := 𝑨 - 𝑨 _ {\mathrm{gls}}$. Because $𝑨^{\prime}𝑿 = 𝑰 _ {k}$ and $𝑨 _ {\mathrm{gls}}^{\prime}𝑿 = 𝑰 _ {k}$, we have $𝑫^{\prime}𝑿 = 𝟎$, hence $𝑨 _ {\mathrm{gls}}^{\prime}\boldsymbol{\Omega}𝑫 = (𝑿^{\prime}\boldsymbol{\Omega}^{-1}𝑿)^{-1}𝑿^{\prime}\boldsymbol{\Omega}^{-1}\boldsymbol{\Omega}𝑫 = (𝑿^{\prime}\boldsymbol{\Omega}^{-1}𝑿)^{-1}𝑿^{\prime}𝑫 = 𝟎$. Expanding $\mathop{\mathrm{var}}\nolimits[\widetilde{\beta} \mid 𝑿] = \sigma _ {\varepsilon}^{2}(𝑨 _ {\mathrm{gls}} + 𝑫)^{\prime}\boldsymbol{\Omega}(𝑨 _ {\mathrm{gls}} + 𝑫) = \sigma _ {\varepsilon}^{2}𝑨 _ {\mathrm{gls}}^{\prime}\boldsymbol{\Omega}𝑨 _ {\mathrm{gls}} + \sigma _ {\varepsilon}^{2}𝑫^{\prime}\boldsymbol{\Omega}𝑫 = 𝑽 _ {\mathrm{gls}} + \sigma _ {\varepsilon}^{2}𝑫^{\prime}\boldsymbol{\Omega}𝑫$ and noting $c^{\prime}(\sigma _ {\varepsilon}^{2}𝑫^{\prime}\boldsymbol{\Omega}𝑫)c = \sigma _ {\varepsilon}^{2}\Vert\boldsymbol{\Omega}^{1/2}𝑫c\Vert^{2} \ge 0$ for every $c \in ℝ^{k}$ yields $𝑽 _ {\mathrm{gls}} \le \mathop{\mathrm{var}}\nolimits[\widetilde{\beta} \mid 𝑿]$ and in particular $𝑽 _ {\mathrm{gls}} \le 𝑽 _ {\mathrm{pool}}$ ((17.13)). Moreover, since $\sigma _ {\varepsilon}^{2}\boldsymbol{\Omega} \gt 𝟎$, equality $𝑽 _ {\mathrm{gls}} = 𝑽 _ {\mathrm{pool}}$ holds if and only if $𝑫 = 𝟎$, equivalently $\mathop{\mathrm{col}}\nolimits(\boldsymbol{\Omega}𝑿) = \mathop{\mathrm{col}}\nolimits(𝑿)$ (Zyskind (1967, Theorem 2)), which occurs when $\sigma _ {u}^{2} = 0$ ($\boldsymbol{\Omega} = 𝑰 _ {n}$), when $\bar{X} _ {i} = 𝟎$ for all $i$ ($\boldsymbol{\Omega} _ {i}𝑿 _ {i} = 𝑿 _ {i}$), or on a balanced panel when $\dot{𝑿} _ {i} = 𝟎$ for all $i$ ($\boldsymbol{\Omega} _ {i}𝑿 _ {i} = \rho^{-2}𝑿 _ {i}$).

**Note.** The book defers the proof to Exercise 17.1, which is marked UNVERIFIED (an exercise posed without a solution). Section 17.6 Random Effects. Source passage: Ch_17/Ch_17.md, lines 302-314; manuscript p. 606-607.

**Note (references).** (1) Zyskind, G. (1967). "On canonical forms, non-negative covariance matrices and best and simple least squares linear estimators in linear models." The Annals of Mathematical Statistics, 38(4), 1092–1109. · [DOI 10.1214/aoms/1177698779](https://doi.org/10.1214/aoms/1177698779)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/FiniteMoments.lean#L129-L181). Also: [`result_17_6_gauss_markov_efficiency_random_pool`](../../../lean/Hansen_METRICS/Ch17/FiniteMoments.lean#L183-L212)
