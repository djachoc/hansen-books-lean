[Econometrics: records](../README.md) / [`ch17`](README.md)

### Result (17.32 equivalence of IV and two-step fixed effects estimators with time-invariant regressors)

**Depends on:** Definition (17.9 fixed effects estimator), Definition (17.17 least squares estimators of individual fixed effects), Definition (17.32 IV estimator for fixed effects model with exogenous time-invariant regressors)

**Regime.** deterministic sample algebra for just-identified IV regression of Y on (X, Z) using instruments (\dot{X}, Z)

**Delivers.** exact algebraic equality of the joint IV estimator (\widehat{\beta}, \widehat{\gamma}) with two-step fixed effects (\widehat{\beta}\_{fe}) followed by OLS of \widehat{u} on Z

**Statement.**
This instrumental variables estimator is algebraically equal to a simple two-step estimator. The first step $\widehat{\beta}=\widehat{\beta} _ {\mathrm{fe}}$ is the fixed effects estimator. The second step sets $\widehat{\gamma}=\left(𝒁^{\prime} 𝒁\right)^{-1}\left(𝒁^{\prime} \widehat{𝒖}\right)$, the least squares coefficient from the regression of the estimated fixed effect $\widehat{u} _ {i}$ on $Z _ {i}$. To see this equivalence observe that the instrumental variables estimator estimator solves the sample moment equations

**Proof.**

$$
    \begin{aligned}
    & \dot{𝑿}^{\prime}(𝒀-𝑿 \beta-𝒁 \gamma)=0  \qquad (17.78)
    \end{aligned}
$$

$$
    \begin{aligned}
    & 𝒁^{\prime}(𝒀-𝑿 \beta-𝒁 \gamma)=0 . \qquad (17.79)
    \end{aligned}
$$

Notice that $\dot{𝑿} _ {i}^{\prime} 𝒁 _ {i}=\dot{𝑿} _ {i}^{\prime} \boldsymbol{\iota} _ {i} Z _ {i}^{\prime}=0$ so $\dot{𝑿}^{\prime} 𝒁=0$. Thus (17.78) is the same as $\dot{𝑿}^{\prime}(𝒀-𝑿 \beta)=0$ whose solution is $\widehat{\beta} _ {\mathrm{fe}}$. Plugging this into the left-side of (17.79) we obtain

$$
    𝒁^{\prime}\left(𝒀-𝑿 \widehat{\beta} _ {\mathrm{fe}}-𝒁 \gamma\right)=𝒁^{\prime}\left(\overline{𝒀}-\overline{𝑿} \widehat{\beta} _ {\mathrm{fe}}-𝒁 \gamma\right)=𝒁^{\prime}(\widehat{𝒖}-𝒁 \gamma)
$$

where $\overline{𝒀}$ and $\overline{𝑿}$ are the stacked individual means $\boldsymbol{\iota} _ {i} \bar{Y} _ {i}$ and $\boldsymbol{\iota} _ {i} \bar{X} _ {i}^{\prime}$. Set equal to 0 and solving we obtain the least squares estimator $\widehat{\gamma}=\left(𝒁^{\prime} 𝒁\right)^{-1}\left(𝒁^{\prime} \widehat{𝒖}\right)$ as claimed. This equivalence was first observed by Hausman and Taylor (1981).

**Note (addendum).** Mathematical completion (exact unbalanced $T _ {i}$-weighting and two-step standard-error adjustment): Assume $\dot{𝑿}^{\prime}\dot{𝑿} = \sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} \gt 𝟎$ and $𝒁^{\prime}𝒁 = \sum _ {i=1}^{N}𝒁 _ {i}^{\prime}𝒁 _ {i} = \sum _ {i=1}^{N} T _ {i}Z _ {i}Z _ {i}^{\prime} \gt 𝟎$. Two crucial details in the proof's second step $\widehat{\gamma} = (𝒁^{\prime}𝒁)^{-1}(𝒁^{\prime}\widehat{𝒖})$ must be made explicit: (1) *Unbalanced* $T _ {i}$*-weighted WLS vs unweighted individual OLS*: In the proof, $\widehat{𝒖} := \overline{𝒀} - \overline{𝑿}\widehat{\beta} _ {\mathrm{fe}} = (\boldsymbol{\iota} _ {1}\widehat{u} _ {1}, \dots, \boldsymbol{\iota} _ {N}\widehat{u} _ {N})^{\prime} \in ℝ^{n}$ is the **$n \times 1$ observation-stacked** vector repeating $\widehat{u} _ {i} = \bar{Y} _ {i} - \bar{X} _ {i}^{\prime}\widehat{\beta} _ {\mathrm{fe}}$ ((17.51)) $T _ {i}$ times! Consequently, $𝒁^{\prime}𝒁 = \sum _ {i=1}^{N} T _ {i}Z _ {i}Z _ {i}^{\prime}$ and $𝒁^{\prime}\widehat{𝒖} = \sum _ {i=1}^{N} T _ {i}Z _ {i}\widehat{u} _ {i}$, so $\widehat{\gamma} = (\sum _ {i=1}^{N} T _ {i}Z _ {i}Z _ {i}^{\prime})^{-1}(\sum _ {i=1}^{N} T _ {i}Z _ {i}\widehat{u} _ {i})$ is **$T _ {i}$-weighted least squares** across the $N$ individuals—which equals unweighted cross-sectional OLS $(\sum _ {i=1}^{N} Z _ {i}Z _ {i}^{\prime})^{-1}(\sum _ {i=1}^{N} Z _ {i}\widehat{u} _ {i})$ on balanced panels ($T _ {i} \equiv T$), but weights each individual by $T _ {i}$ on unbalanced panels! Notice also the missing middle equality step in (17.79): writing $𝒀 - 𝑿\widehat{\beta} _ {\mathrm{fe}} = (\dot{𝒀} - \dot{𝑿}\widehat{\beta} _ {\mathrm{fe}}) + (\overline{𝒀} - \overline{𝑿}\widehat{\beta} _ {\mathrm{fe}})$ and using $𝒁 _ {i}^{\prime}\dot{𝒀} _ {i} = Z _ {i}\boldsymbol{\iota} _ {i}^{\prime}𝑴 _ {i}𝒀 _ {i} = 𝟎$ and $𝒁 _ {i}^{\prime}\dot{𝑿} _ {i} = 𝟎$ gives $𝒁^{\prime}(𝒀 - 𝑿\widehat{\beta} _ {\mathrm{fe}} - 𝒁\gamma) = 𝒁^{\prime}(\widehat{𝒖} - 𝒁\gamma)$. (2) *Generated-dependent-variable variance of* $\widehat{\gamma}$: Naive OLS/CRVE standard errors from regressing $\widehat{u} _ {i}$ on $Z _ {i}$ alone are **inconsistent** whenever $𝔼[T _ {i}Z _ {i}\bar{X} _ {i}^{\prime}] \ne 𝟎$, because $\widehat{u} _ {i} = u _ {i} + \bar{\varepsilon} _ {i} - \bar{X} _ {i}^{\prime}(\widehat{\beta} _ {\mathrm{fe}} - \beta)$ contains first-step estimation error: $\sqrt{N}(\widehat{\gamma} - \gamma) = (\frac{1}{N}\sum _ {i=1}^{N} T _ {i}Z _ {i}Z _ {i}^{\prime})^{-1}\bigl[\frac{1}{\sqrt{N}}\sum _ {i=1}^{N} T _ {i}Z _ {i}(u _ {i} + \bar{\varepsilon} _ {i}) - (\frac{1}{N}\sum _ {i=1}^{N} T _ {i}Z _ {i}\bar{X} _ {i}^{\prime})\sqrt{N}(\widehat{\beta} _ {\mathrm{fe}} - \beta)\bigr]$, whereas joint cluster-robust IV (`ivregress 2sls ... , vce(cluster id)` on (17.74)) automatically accounts for both terms via the block-triangular joint IV bread matrix!

**Note.** Proved immediately following the statement by solving the sample moment conditions (17.78)-(17.79) using $\dot{𝑿}' 𝒁 = 0$. Section 17.32 Estimation with Time-Invariant Regressors. Source passage: Ch_17/Ch_17.md, lines 1625-1625; proof lines 1627-1645; manuscript p. 635-636.

**Note (references).** (1) Hausman, Jerry A. and William E. Taylor (1981): “Panel data and unobservable individual effects,” *Econometrica*, 49, 1377-1398. · [DOI 10.2307/1911406](https://doi.org/10.2307/1911406)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/SystemIV.lean#L187-L208). Also: [`result_17_32_equivalence_iv_two_step_uhat`](../../../lean/Hansen_METRICS/Ch17/SystemIV.lean#L210-L247)
