[Econometrics: records](../README.md) / [`ch17`](../ch17.md) / part 2 of 12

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

---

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

---

### Definition 17.1

**Depends on:** Definition (17.7 fixed effect model)

**Statement.**
**Definition 17.1** The regressor $X _ {i t}$ is **strictly exogenous** for the error $\varepsilon _ {i t}$ if

$$
    𝔼\left[X _ {i s} \varepsilon _ {i t}\right]=0 \qquad (17.17)
$$

for all $s=1, \ldots, T$.

**Note (addendum).** Mathematical completion: Well-posedness of (17.17) requires $𝔼\Vert X _ {is}\varepsilon _ {it}\Vert \lt \infty$ (implied by $𝔼\Vert X _ {is}\Vert^{2} \lt \infty$ and $𝔼[\varepsilon _ {it}^{2}] \lt \infty$) for all $s, t \in \lbrace1, \dots, T\rbrace$. In $\text{fixed-}T$ panels, *contemporaneous* exogeneity $𝔼[\varepsilon _ {it} \mid X _ {it}, u _ {i}] = 0$ (hence $𝔼[X _ {it}\varepsilon _ {it}] = 0$) is **strictly insufficient** for consistency of fixed effects ($\widehat{\beta} _ {\mathrm{fe}}$) or first differences ($\widehat{\beta} _ {\Delta}$), because within-demeaning $\dot{X} _ {it} = X _ {it} - T^{-1}\sum _ {s=1}^{T} X _ {is}$ mixes regressors from *all* periods $s \in \lbrace1, \dots, T\rbrace$, so $𝔼[\dot{𝑿} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i}] = \sum _ {t=1}^{T}𝔼[X _ {it}\varepsilon _ {it}] - T^{-1}\sum _ {t=1}^{T}\sum _ {s=1}^{T}𝔼[X _ {is}\varepsilon _ {it}] = 0$ requires the cross-period terms $𝔼[X _ {is}\varepsilon _ {it}]$ ($s \ne t$) to vanish as well! *Explicit* $T = 2$ *counterexample*: Let $i = 1, \dots, N$ be i.i.d. scalar units with $(X _ {i1}, \varepsilon _ {i1}, \varepsilon _ {i2}, u _ {i}) \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, 𝑰 _ {4})$ and feedback $X _ {i2} := \varepsilon _ {i1}$, with $Y _ {it} = \beta X _ {it} + u _ {i} + \varepsilon _ {it}$ ($t = 1, 2$). Then contemporaneous strict conditional mean independence $𝔼[\varepsilon _ {it} \mid X _ {it}, u _ {i}] = 0$ holds for *both* $t = 1$ (since $\varepsilon _ {i1} {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} (X _ {i1}, u _ {i}){}$) and $t = 2$ (since $\varepsilon _ {i2} {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} (\varepsilon _ {i1}, u _ {i}) = (X _ {i2}, u _ {i}){}$); yet $\Delta X _ {i2} = \varepsilon _ {i1} - X _ {i1}$ and $\Delta\varepsilon _ {i2} = \varepsilon _ {i2} - \varepsilon _ {i1}$ give $𝔼[\dot{X} _ {i1}\dot{\varepsilon} _ {i1} + \dot{X} _ {i2}\dot{\varepsilon} _ {i2}] = \frac{1}{2}𝔼[\Delta X _ {i2}\Delta\varepsilon _ {i2}] = -\frac{1}{2}𝔼[\varepsilon _ {i1}^{2}] = -\frac{1}{2} \ne 0$ and $𝔼[\dot{X} _ {i1}^{2} + \dot{X} _ {i2}^{2}] = \frac{1}{2}𝔼[(\Delta X _ {i2})^{2}] = 1$, so $\widehat{\beta} _ {\mathrm{fe}} = \widehat{\beta} _ {\Delta} \xrightarrow{p} \beta - \frac{1}{2} \ne \beta$ as $N \to \infty$!

**Note.** Section 17.7 Fixed Effect Model. Source passage: Ch_17/Ch_17.md, lines 357-363; manuscript p. 609.

---

### Definition (17.7 strict mean independence in fixed effect model)

**Depends on:** Assumption 17.1, Definition 17.1

**Statement.**
Strict exogeneity is a strong projection condition, meaning that if $X _ {i s}$ for any $s \neq t$ is added to (17.15) it will have a zero coefficient. Strict exogeneity is a projection analog of strict mean independence

$$
    𝔼\left[\varepsilon _ {i t} \mid 𝑿 _ {i}\right]=0 . \qquad (17.18)
$$

(17.18) implies (17.17) but not conversely. While (17.17) is sufficient for identification and asymptotic theory we will also use the stronger condition (17.18) for finite sample analysis.

While (17.17) and (17.18) are strong assumptions they are much weaker than (17.2) or Assumption 17.1, which require that the individual effect $u _ {i}$ is also strictly mean independent. In contrast, (17.17) and (17.18) make no assumptions about $u _ {i}$.

Strict exogeneity (17.17) is typically inappropriate in dynamic models. In Section 17.41 we discuss estimation under the weaker assumption of predetermined regressors.

**Referenced equations:**

$$
    𝔼\left[e _ {i t} \mid 𝑿 _ {i}\right]=0 . \qquad (17.2)
$$

$$
    Y _ {i t}=X _ {i t}^{\prime} \beta+u _ {i}+\varepsilon _ {i t} \qquad (17.15)
$$

$$
    𝔼\left[X _ {i s} \varepsilon _ {i t}\right]=0 \qquad (17.17)
$$

**Note (addendum).** Mathematical completion: (1) *Implication and strictness*: Assuming $𝔼\Vert X _ {is}\varepsilon _ {it}\Vert \lt \infty$ (and $𝔼\vert\varepsilon _ {it}\vert \lt \infty$) for all $s, t \in \lbrace1, \dots, T\rbrace$, (17.18) $𝔼[\varepsilon _ {it} \mid 𝑿 _ {i}] = 0$ implies $𝔼[X _ {is}\varepsilon _ {it}] = 𝔼[X _ {is}𝔼[\varepsilon _ {it} \mid 𝑿 _ {i}]] = 0$ ((17.17)) by `Theorem 2.3`. To see that the converse fails, take i.i.d. units with $T = 2$, $X _ {i1} \sim \mathrm{N}(0, 1)$, $X _ {i2} = X _ {i1}^{2} - 1$, $\varepsilon _ {i1} = X _ {i1}^{3} - 3X _ {i1}$, and $\varepsilon _ {i2} = 0$: using odd/Gaussian moments $𝔼[X _ {i1}^{2m+1}] = 0$ and $𝔼[X _ {i1}^{4}] = 3$, we have $𝔼[X _ {i1}\varepsilon _ {i1}] = 𝔼[X _ {i1}^{4} - 3X _ {i1}^{2}] = 0$ and $𝔼[X _ {i2}\varepsilon _ {i1}] = 𝔼[(X _ {i1}^{2} - 1)(X _ {i1}^{3} - 3X _ {i1})] = 0$, so (17.17) holds for all $s, t \in \lbrace1, 2\rbrace$, yet $𝔼[\varepsilon _ {i1} \mid 𝑿 _ {i}] = X _ {i1}^{3} - 3X _ {i1} \ne 0$ violates (17.18) and breaks finite-sample conditional unbiasedness $𝔼[\widehat{\beta} _ {\mathrm{fe}} \mid 𝑿] = \beta$. (2) *Conditioning on* $(𝑿 _ {i}, u _ {i})$: In structural causal and nonlinear panel models (Wooldridge (2010, Chapter 10); Wooldridge (2019, Eq. 2.2)), strict exogeneity is strengthened to $𝔼[\varepsilon _ {it} \mid 𝑿 _ {i}, u _ {i}] = 0$, which implies (17.18) by `Theorem 2.2` ($𝔼[\varepsilon _ {it} \mid 𝑿 _ {i}] = 𝔼[𝔼[\varepsilon _ {it} \mid 𝑿 _ {i}, u _ {i}] \mid 𝑿 _ {i}] = 0$) while still leaving the conditional law of $u _ {i}$ given $𝑿 _ {i}$ completely unrestricted.

**Note.** Section 17.7 Fixed Effect Model. Source passage: Ch_17/Ch_17.md, lines 365-375; manuscript p. 609.

**Note (references).** (1) Wooldridge, J. M. (2019). "Correlated random effects models with unbalanced panels." Journal of Econometrics, 211, 137–150. · [DOI 10.1016/j.jeconom.2018.12.010](https://doi.org/10.1016/j.jeconom.2018.12.010) (2) Wooldridge, Jeffrey M. (2010): *Econometric Analysis of Cross Section and Panel Data*, Second Edition, MIT Press. · [ISBN 978-0-262-23258-6](https://mitpress.mit.edu/9780262232586/econometric-analysis-of-cross-section-and-panel-data/)

---

### Definition (17.8 within transformation and demeaning operators)

**Depends on:** Definition (17.2 balanced and unbalanced panel data), Definition (17.3 stacked individual and full-sample panel notation)

**Statement.**
One such transformation is the **within transformation**. In this section we describe this transformation in detail.

Define the mean of a variable for a given individual as

$$
    \bar{Y} _ {i}=\frac{1}{T _ {i}} \sum _ {t \in S _ {i}} Y _ {i t} .
$$

We call this the **individual-specific mean** since it is the mean of a given individual. Contrarywise, some authors call this the **time-average** or **time-mean** since it is the average over the time periods.

Subtracting the individual-specific mean from the variable we obtain the deviations

$$
    \dot{Y} _ {i t}=Y _ {i t}-\bar{Y} _ {i} .
$$

This is known as the **within transformation**. We also refer to $\dot{Y} _ {i t}$ as the **demeaned values** or **deviations from individual means**. Some authors refer to $\dot{Y} _ {i t}$ as **deviations from time means**. What is important is that the demeaning has occured at the individual level.

Some algebra may also be useful. We can write the individual-specific mean as $\bar{Y} _ {i}=\left(𝟏 _ {i}^{\prime} 𝟏 _ {i}\right)^{-1} 𝟏 _ {i}^{\prime} 𝒀 _ {i}$. Stacking the observations for individual $i$ we can write the within transformation using the notation

$$
    \begin{aligned}
    \dot{𝒀} _ {i} & =𝒀 _ {i}-𝟏 _ {i} \bar{Y} _ {i} \cr
    & =𝒀 _ {i}-𝟏 _ {i}\left(𝟏 _ {i}^{\prime} 𝟏 _ {i}\right)^{-1} 𝟏 _ {i}^{\prime} 𝒀 _ {i} \cr
    & =𝑴 _ {i} 𝒀 _ {i}
    \end{aligned}
$$

where $𝑴 _ {i}=𝑰 _ {i}-𝟏 _ {i}\left(𝟏 _ {i}^{\prime} 𝟏 _ {i}\right)^{-1} 𝟏 _ {i}^{\prime}$ is the individual-specific demeaning operator. Notice that $𝑴 _ {i}$ is an idempotent matrix.

Similarly for the regressors we define the individual-specific means and demeaned values:

$$
    \begin{aligned}
    \bar{X} _ {i} & =\frac{1}{T _ {i}} \sum _ {t \in S _ {i}} X _ {i t} \cr
    \dot{X} _ {i t} & =X _ {i t}-\bar{X} _ {i} \cr
    \dot{𝑿} _ {i} & =𝑴 _ {i} 𝑿 _ {i} .
    \end{aligned}
$$

We can also define the full-sample within operator. Define $𝑫=\mathop{\mathrm{diag}}\nolimits\left\lbrace 𝟏 _ {T _ {1}}, \ldots, 𝟏 _ {T _ {N}}\right\rbrace$ and $𝑴 _ {𝑫}=𝑰 _ {n}-$ $𝑫\left(𝑫^{\prime} 𝑫\right)^{-1} 𝑫^{\prime}$. Note that $𝑴 _ {𝑫}=\mathop{\mathrm{diag}}\nolimits\left\lbrace 𝑴 _ {1}, \ldots, 𝑴 _ {N}\right\rbrace$. Thus

$$
    𝑴 _ {𝑫} 𝒀=\dot{𝒀}=\left(\begin{array}{c}
    \dot{𝒀} _ {1} \cr
    \vdots \cr
    \dot{𝒀} _ {N}
    \end{array}\right), \quad 𝑴 _ {𝑫} 𝑿=\dot{𝑿}=\left(\begin{array}{c}
    \dot{𝑿} _ {1} \cr
    \vdots \cr
    \dot{𝑿} _ {N}
    \end{array}\right) . \qquad (17.19)
$$

**Note (addendum).** Mathematical completion: Require $T _ {i} = \vert S _ {i}\vert \ge 1$ for every $i = 1, \dots, N$ so $𝟏 _ {i}^{\prime}𝟏 _ {i} = T _ {i} \gt 0$ and $𝑫^{\prime}𝑫 = \mathop{\mathrm{diag}}\nolimits(T _ {1}, \dots, T _ {N}) \gt 𝟎$ are invertible. For each $i$, $𝑷 _ {i} := 𝟏 _ {i}(𝟏 _ {i}^{\prime}𝟏 _ {i})^{-1}𝟏 _ {i}^{\prime} = T _ {i}^{-1}𝟏 _ {i}𝟏 _ {i}^{\prime}$ and $𝑴 _ {i} = 𝑰 _ {i} - 𝑷 _ {i}$ satisfy symmetry ($𝑴 _ {i}^{\prime} = 𝑴 _ {i}$), idempotence ($𝑴 _ {i}^{2} = 𝑰 _ {i} - 2𝑷 _ {i} + 𝑷 _ {i}^{2} = 𝑴 _ {i}$ since $𝑷 _ {i}^{2} = T _ {i}^{-2}𝟏 _ {i}(T _ {i})𝟏 _ {i}^{\prime} = 𝑷 _ {i}$), orthogonality ($𝑴 _ {i}𝑷 _ {i} = 𝟎$, $𝑴 _ {i}𝟏 _ {i} = 𝟎$), and $\mathop{\mathrm{rank}}\nolimits(𝑴 _ {i}) = \mathop{\mathrm{tr}}\nolimits(𝑴 _ {i}) = T _ {i} - 1$ (`Result (3.12 annihilator properties and trace)`; note that for any singleton unit with $T _ {i} = 1$, $𝑴 _ {i} = (0)$ annihilates $𝒀 _ {i}$ and $𝑿 _ {i}$ identically). Because $𝑫 = \mathop{\mathrm{diag}}\nolimits(𝟏 _ {T _ {1}}, \dots, 𝟏 _ {T _ {N}})$ is block-diagonal, $𝑫(𝑫^{\prime}𝑫)^{-1}𝑫^{\prime} = \mathop{\mathrm{diag}}\nolimits(𝑷 _ {1}, \dots, 𝑷 _ {N})$ and $𝑴 _ {𝑫} = \mathop{\mathrm{diag}}\nolimits(𝑴 _ {1}, \dots, 𝑴 _ {N})$ is symmetric idempotent on $ℝ^{n}$ with $\mathop{\mathrm{ker}}\nolimits(𝑴 _ {𝑫}) = \mathop{\mathrm{col}}\nolimits(𝑫)$ of dimension $N$ and $\mathop{\mathrm{rank}}\nolimits(𝑴 _ {𝑫}) = \mathop{\mathrm{tr}}\nolimits(𝑴 _ {𝑫}) = \sum _ {i=1}^{N}(T _ {i} - 1) = n - N$.

**Note.** Section 17.8 Within Transformation. Source passage: Ch_17/Ch_17.md, lines 381-419, 423-435; manuscript p. 609-610.

---

### Result (17.8 elimination of individual effect by within transformation)

**Depends on:** Definition (17.7 fixed effect model), Definition (17.8 within transformation and demeaning operators)

**Regime.** deterministic algebraic transformation of the one-way error component model (17.15)-(17.16)

**Delivers.** within-transformed equations (17.21)-(17.22) eliminating u_i and all time-invariant regressors

**Statement.**
The equation (17.21) is a linear equation in the transformed (demeaned) variables. As desired the individual effect $u _ {i}$ has been eliminated. Consequently estimators constructed from (17.21) (or equivalently (17.22)) will be invariant to the values of $u _ {i}$. This means that the the endogeneity bias described in the previous section will be eliminated.

Another consequence, however, is that all time-invariant regressors are also eliminated. That is, if the original model (17.15) had included any regressors $X _ {i t}=X _ {i}$ which are constant over time for each individual then for these regressors the demeaned values are identically 0. What this means is that if equation (17.21) is used to estimate $\beta$ it will be impossible to estimate (or identify) a coefficient on any regressor which is time invariant. This is not a consequence of the estimation method but rather a consequence of the model assumptions. In other words, if the individual effect $u _ {i}$ has no known structure then it is impossible to disentangle the effect of any time-invariant regressor $X _ {i}$. The two have observationally equivalent effects and cannot be separately identified.

**Referenced equations:**

$$
    Y _ {i t}=X _ {i t}^{\prime} \beta+u _ {i}+\varepsilon _ {i t} \qquad (17.15)
$$

$$
    𝒀 _ {i}=𝑿 _ {i} \beta+𝟏 _ {i} u _ {i}+\boldsymbol{\varepsilon} _ {i} . \qquad (17.16)
$$

**Proof.**
Now apply these operations to equation (17.15). Taking individual-specific averages we obtain

$$
    \bar{Y} _ {i}=\bar{X} _ {i}^{\prime} \beta+u _ {i}+\bar{\varepsilon} _ {i} \qquad (17.20)
$$

where $\bar{\varepsilon} _ {i}=\frac{1}{T _ {i}} \sum _ {t \in S _ {i}} \varepsilon _ {i t}$. Subtracting from (17.15) we obtain

$$
    \dot{Y} _ {i t}=\dot{X} _ {i t}^{\prime} \beta+\dot{\varepsilon} _ {i t} \qquad (17.21)
$$

where $\dot{\varepsilon} _ {i t}=\varepsilon _ {i t}-\bar{\varepsilon} _ {i t}$. The individual effect $u _ {i}$ has been eliminated!

We can alternatively write this in vector notation. Applying the demeaning operator $𝑴 _ {i}$ to (17.16) we obtain

$$
    \dot{𝒀} _ {i}=\dot{𝑿} _ {i} \beta+\dot{\boldsymbol{\varepsilon}} _ {i} . \qquad (17.22)
$$

The individual-effect $u _ {i}$ is eliminated because $𝑴 _ {i} 𝟏 _ {i}=0$. Equation (17.22) is a vector version of (17.21).

**Note (printed slip).** After equation (17.21), the definition of the demeaned error prints $\dot{\varepsilon} _ {i t} = \varepsilon _ {i t} - \bar{\varepsilon} _ {i t}$; read $\bar{\varepsilon} _ {i}$ for $\bar{\varepsilon} _ {i t}$.

**Note (addendum).** Mathematical completion (observational equivalence and invariance proof): In (17.16) $𝒀 _ {i} = 𝑿 _ {i}\beta + 𝟏 _ {i}u _ {i} + \boldsymbol{\varepsilon} _ {i}$ ($T _ {i} \ge 1$), $𝟏 _ {i}^{\prime}𝟏 _ {i} = T _ {i}$ gives $𝑴 _ {i}𝟏 _ {i} = 𝟏 _ {i} - 𝟏 _ {i}T _ {i}^{-1}T _ {i} = 𝟎$, so $\dot{𝒀} _ {i} = 𝑴 _ {i}𝒀 _ {i} = \dot{𝑿} _ {i}\beta + \dot{\boldsymbol{\varepsilon}} _ {i}$ (reading $\dot{\varepsilon} _ {it} = \varepsilon _ {it} - \bar{\varepsilon} _ {i}$ in (17.21)) holds point-by-point for every realization of $(u _ {1}, \dots, u _ {N}) \in ℝ^{N}$ without any moment or measurability assumption on $u _ {i}$. To formalize the non-identification of time-invariant regressors, partition $X _ {it} = (X _ {1,it}^{\prime}, X _ {2,i}^{\prime})^{\prime}$ and $\beta = (\beta _ {1}^{\prime}, \beta _ {2}^{\prime})^{\prime}$ where $X _ {2,i} \in ℝ^{k _ {2}}$ ($k _ {2} \ge 1$) is constant across $t \in S _ {i}$: for every $\delta \in ℝ^{k _ {2}}$, replacing $(\beta _ {2}, u _ {i})$ by $(\widetilde{\beta} _ {2}, \widetilde{u} _ {i}) := (\beta _ {2} + \delta, u _ {i} - X _ {2,i}^{\prime}\delta)$ leaves $X _ {1,it}^{\prime}\beta _ {1} + X _ {2,i}^{\prime}\beta _ {2} + u _ {i} + \varepsilon _ {it}$ *pointwise identical* across all $(i, t)$ while preserving every restriction on $\boldsymbol{\varepsilon} _ {i}$ ((17.17) or (17.18)) whenever the joint distribution of $(u _ {i}, X _ {i})$ is unrestricted, proving that $\beta _ {2}$ is distributionally unidentified.

**Note.** Derived in the preceding paragraphs by subtracting the individual-mean equation (17.20) from (17.15) and applying the idempotent annihilator $𝑴 _ i$ to (17.16). Section 17.8 Within Transformation. Source passage: Ch_17/Ch_17.md, lines 459-461; proof lines 437-457; manuscript p. 610-611.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/Within.lean#L54-L62)

---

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

---

### Result (17.9 conditional unbiasedness and variance of fixed effects estimator)

**Depends on:** Definition (17.7 strict mean independence in fixed effect model), Definition (17.9 fixed effects estimator)

**Regime.** fixed effects model under strict mean independence (17.18) with independent individuals and full-rank within-regressor sum; simplified variance under conditional homoskedasticity (17.25) and serial uncorrelation (17.26)

**Delivers.** finite-sample conditional unbiasedness and conditional variance formulas (17.24) and (17.27) of the fixed effects estimator

**Statement.**
Thus $\widehat{\beta} _ {\mathrm{fe}}$ is unbiased for $\beta$ under (17.18).

Let $\Sigma _ {i}=𝔼\left[\boldsymbol{\varepsilon} _ {i} \boldsymbol{\varepsilon} _ {i}^{\prime} \mid 𝑿 _ {i}\right]$ denote the $T _ {i} \times T _ {i}$ conditional covariance matrix of the idiosyncratic errors. The variance of $\widehat{\beta} _ {\mathrm{fe}}$ is

$$
    𝑽 _ {\mathrm{fe}}=\mathop{\mathrm{var}}\nolimits\left[\widehat{\beta} _ {\mathrm{fe}} \mid 𝑿\right]=\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \Sigma _ {i} \dot{𝑿} _ {i}\right)\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i}\right)^{-1} . \qquad (17.24)
$$

This expression simplifies when the idiosyncratic errors are homoskedastic and serially uncorrelated:

$$
    \begin{aligned}
    𝔼\left[\varepsilon _ {i t}^{2} \mid 𝑿 _ {i}\right] & =\sigma _ {\varepsilon}^{2}  \qquad (17.25)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼\left[\varepsilon _ {i j} \varepsilon _ {i t} \mid 𝑿 _ {i}\right] & =0 \qquad (17.26)
    \end{aligned}
$$

for all $j \neq t$. In this case, $\Sigma _ {i}=𝑰 _ {i} \sigma _ {\varepsilon}^{2}$ and (17.24) simplifies to

$$
    𝑽 _ {\mathrm{fe}}^{0}=\sigma _ {\varepsilon}^{2}\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i}\right)^{-1} . \qquad (17.27)
$$

**Referenced equations:**

$$
    𝔼\left[\varepsilon _ {i t} \mid 𝑿 _ {i}\right]=0 . \qquad (17.18)
$$

**Proof.**
Let us describe some of the statistical properties of the estimator under strict mean independence (17.18). By linearity and the fact $𝑴 _ {i} 𝟏 _ {i}=0$, we can write

$$
    \widehat{\beta} _ {\mathrm{fe}}-\beta=\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} 𝑴 _ {i} 𝑿 _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} 𝑴 _ {i} \boldsymbol{\varepsilon} _ {i}\right) .
$$

Then (17.18) implies

$$
    𝔼\left[\widehat{\beta} _ {\mathrm{fe}}-\beta \mid 𝑿\right]=\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} 𝑴 _ {i} 𝑿 _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} 𝑴 _ {i} 𝔼\left[\boldsymbol{\varepsilon} _ {i} \mid 𝑿 _ {i}\right]\right)=0 .
$$

**Note (addendum).** Mathematical completion (complete hypotheses and omitted proof of (17.24) and (17.27)): Assume (17.16) $𝒀 _ {i} = 𝑿 _ {i}\beta + 𝟏 _ {i}u _ {i} + \boldsymbol{\varepsilon} _ {i}$ ($i = 1, \dots, N$, $T _ {i} \ge 1$) with full within rank $\widehat{𝑸} _ {\mathrm{fe}} := \sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} \gt 𝟎$ on the conditioning event, finite conditional second moments $𝔼[\Vert\boldsymbol{\varepsilon} _ {i}\Vert^{2} \mid 𝑿] \lt \infty$, and full-sample strict conditional mean independence $𝔼[\boldsymbol{\varepsilon} _ {i} \mid 𝑿] = 𝟎$ a.s. together with cross-individual conditional uncorrelatedness $𝔼[\boldsymbol{\varepsilon} _ {i}\boldsymbol{\varepsilon} _ {j}^{\prime} \mid 𝑿] = 𝟎$ ($i \ne j$) and $𝔼[\boldsymbol{\varepsilon} _ {i}\boldsymbol{\varepsilon} _ {i}^{\prime} \mid 𝑿] = \boldsymbol{\Sigma} _ {i}$ (which follow from (17.18) $𝔼[\varepsilon _ {it} \mid 𝑿 _ {i}] = 0$ and $\boldsymbol{\Sigma} _ {i} = 𝔼[\boldsymbol{\varepsilon} _ {i}\boldsymbol{\varepsilon} _ {i}^{\prime} \mid 𝑿 _ {i}]$ when $(\boldsymbol{\varepsilon} _ {i}, 𝑿 _ {i}) _ {i=1}^{N}$ are mutually independent across individuals; note that *no* distributional or moment assumption on $(u _ {1}, \dots, u _ {N})$ is needed, because $𝑴 _ {i}𝟏 _ {i}u _ {i} = 𝟎$ pointwise makes $\widehat{\beta} _ {\mathrm{fe}} - \beta = \widehat{𝑸} _ {\mathrm{fe}}^{-1}\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i}$ invariant to $u _ {i}$ regardless of any dependence between $u _ {i}$ and $(𝑿, \boldsymbol{\varepsilon}){}$). By $𝑴 _ {i}^{\prime} = 𝑴 _ {i}$ and `Theorem 2.3`, $𝔼[\widehat{\beta} _ {\mathrm{fe}} - \beta \mid 𝑿] = \widehat{𝑸} _ {\mathrm{fe}}^{-1}\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}𝔼[\boldsymbol{\varepsilon} _ {i} \mid 𝑿] = 𝟎$ a.s. Next, expanding $(\widehat{\beta} _ {\mathrm{fe}} - \beta)(\widehat{\beta} _ {\mathrm{fe}} - \beta)^{\prime} = \widehat{𝑸} _ {\mathrm{fe}}^{-1}(\sum _ {i=1}^{N}\sum _ {j=1}^{N}\dot{𝑿} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i}\boldsymbol{\varepsilon} _ {j}^{\prime}\dot{𝑿} _ {j})\widehat{𝑸} _ {\mathrm{fe}}^{-1}$ and taking conditional expectation given $𝑿$ eliminates all $i \ne j$ cross-terms to yield $𝑽 _ {\mathrm{fe}} = \mathop{\mathrm{var}}\nolimits[\widehat{\beta} _ {\mathrm{fe}} \mid 𝑿] = \widehat{𝑸} _ {\mathrm{fe}}^{-1}(\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\boldsymbol{\Sigma} _ {i}\dot{𝑿} _ {i})\widehat{𝑸} _ {\mathrm{fe}}^{-1}$, proving (17.24). Finally, under (17.25)–(17.26), $\boldsymbol{\Sigma} _ {i} = \sigma _ {\varepsilon}^{2}𝑰 _ {i}$, so $\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\boldsymbol{\Sigma} _ {i}\dot{𝑿} _ {i} = \sigma _ {\varepsilon}^{2}\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} = \sigma _ {\varepsilon}^{2}\widehat{𝑸} _ {\mathrm{fe}}$ and (17.24) simplifies to $𝑽 _ {\mathrm{fe}}^{0} = \sigma _ {\varepsilon}^{2}\widehat{𝑸} _ {\mathrm{fe}}^{-1}\widehat{𝑸} _ {\mathrm{fe}}\widehat{𝑸} _ {\mathrm{fe}}^{-1} = \sigma _ {\varepsilon}^{2}(\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i})^{-1}$, proving (17.27).

**Note.** Conditional unbiasedness is proved in the two displays immediately preceding the statement; verification of (17.24) is left to Exercise 17.4. Section 17.9 Fixed Effects Estimator. Source passage: Ch_17/Ch_17.md, lines 515-541; proof lines 503-513; manuscript p. 611-612.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/FixedMoments.lean#L25-L98)

---

[Previous part](part_01.md) · [Next part](part_03.md)
