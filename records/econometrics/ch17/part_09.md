[Econometrics: records](../README.md) / [`ch17`](../ch17.md) / part 9 of 12

### Definition (17.32 IV estimator for fixed effects model with exogenous time-invariant regressors)

**Depends on:** Definition (17.8 within transformation and demeaning operators)

**Statement.**
Consider the linear regression model

$$
    Y _ {i t}=X _ {i t}^{\prime} \beta+Z _ {i}^{\prime} \gamma+u _ {i}+\varepsilon _ {i t} .
$$

At the level of the individual this can be written as

$$
    𝒀 _ {i}=𝑿 _ {i} \beta+𝒁 _ {i} \gamma+\boldsymbol{\iota} _ {i} u _ {i}+\boldsymbol{\varepsilon} _ {i}
$$

where $𝒁 _ {i}=\boldsymbol{\iota} _ {i} Z _ {i}^{\prime}$. For the full sample in matrix notation we can write this as

$$
    𝒀=𝑿 \beta+𝒁 \gamma+𝒖+\boldsymbol{\varepsilon} . \qquad (17.74)
$$

We maintain the assumption that the idiosyncratic errors $\varepsilon _ {i t}$ are uncorrelated with both $X _ {i t}$ and $Z _ {i}$ at all time horizons:

$$
    \begin{aligned}
    𝔼\left[X _ {i s} \varepsilon _ {i t}\right] & =0  \qquad (17.75)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼\left[Z _ {i} \varepsilon _ {i t}\right] & =0 . \qquad (17.76)
    \end{aligned}
$$

In this section we consider the case where $Z _ {i}$ is uncorrelated with the individual-level error $u _ {i}$, thus

$$
    𝔼\left[Z _ {i} u _ {i}\right]=0, \qquad (17.77)
$$

but the correlation of $X _ {i t}$ and $u _ {i}$ is left unrestricted. In this context we say that $Z _ {i}$ is exogenous with respect to the fixed effect $u _ {i}$ while $X _ {i t}$ is endogenous with respect to $u _ {i}$. Note that this is a different type of endogeneity than considered in the sections on instrumental variables: there endogeneity meant correlation with the idiosyncratic error $\varepsilon _ {i t}$. Here endogeneity means correlation with the fixed effect $u _ {i}$.

We consider estimation of (17.74) by instrumental variables and thus need instruments which are uncorrelated with the error $u _ {i}+\varepsilon _ {i t}$. The time-invariant regressors $Z _ {i}$ satisfy this condition due to (17.76) and (17.77), thus

$$
    𝔼\left[𝒁 _ {i}^{\prime}\left(𝒀 _ {i}-𝑿 _ {i} \beta-𝒁 _ {i} \gamma\right)\right]=0 .
$$

While the time-varying regressors $X _ {i t}$ are correlated with $u _ {i}$ the within transformed variables $\dot{X} _ {i t}$ are uncorrelated with $u _ {i}+\varepsilon _ {i t}$ under (17.75), thus

$$
    𝔼\left[\dot{𝑿} _ {i}^{\prime}\left(𝒀 _ {i}-𝑿 _ {i} \beta-𝒁 _ {i} \gamma\right)\right]=0 .
$$

Therefore we can estimate $(\beta, \gamma)$ by instrumental variable regression using the instrument set $(\dot{𝑿}, 𝒁)$. Specifically, regression of $𝒀$ on $𝑿$ and $𝒁$ treating $𝑿$ as endogenous, $𝒁$ as exogenous, and using the instrument $\dot{𝑿}$. Write this estimator as $(\widehat{\beta}, \widehat{\gamma})$. This can be implemented using the Stata ivregress command after constructing the within transformed $\dot{𝑿}$.

**Note (addendum).** Mathematical completion: Clarifying the stacked notation in (17.74), $\boldsymbol{\iota} _ {i} \in ℝ^{T _ {i}}$ denotes the vector of ones $𝟏 _ {i}$, $𝒁 _ {i} = \boldsymbol{\iota} _ {i}Z _ {i}^{\prime} \in ℝ^{T _ {i} \times \ell}$, and $𝒖 := 𝑫(u _ {1}, \dots, u _ {N})^{\prime} \in ℝ^{n}$ repeats $u _ {i}$ across unit $i$'s $T _ {i}$ rows. Notice that if $Z _ {i} \in ℝ^{\ell}$ contains an intercept ${1}$ (required whenever $𝔼[u _ {i}] \ne 0$ so (17.77) $𝔼[Z _ {i}u _ {i}] = 𝟎$ holds after absorbing $𝔼[u _ {i}]$ into $\gamma$), $X _ {it} \in ℝ^{k}$ must contain only time-varying regressors. In balanced panels (or unbalanced panels with selection $𝒔 _ {i}$ satisfying $𝔼[X _ {is}\varepsilon _ {it} \mid 𝒔 _ {i}] = 𝟎$, $𝔼[T _ {i}Z _ {i}\varepsilon _ {it}] = 𝟎$, and $𝔼[T _ {i}Z _ {i}u _ {i}] = 𝟎$—note the $T _ {i}$ weight on unbalanced panels because $𝒁 _ {i}^{\prime}(\boldsymbol{\iota} _ {i}u _ {i} + \boldsymbol{\varepsilon} _ {i}) = Z _ {i}(T _ {i}u _ {i} + \sum _ {t \in S _ {i}}\varepsilon _ {it})$!), the $(k + \ell)$ population moments $𝔼[\dot{𝑿} _ {i}^{\prime}(𝒀 _ {i} - 𝑿 _ {i}\beta - 𝒁 _ {i}\gamma)] = 𝟎$ and $𝔼[𝒁 _ {i}^{\prime}(𝒀 _ {i} - 𝑿 _ {i}\beta - 𝒁 _ {i}\gamma)] = 𝟎$ uniquely identify $(\beta, \gamma)$ if and only if $𝔼[\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i}] \gt 𝟎$ and $𝔼[T _ {i}Z _ {i}Z _ {i}^{\prime}] \gt 𝟎$ (since $𝔼[\dot{𝑿} _ {i}^{\prime}𝒁 _ {i}] = 𝟎$ makes the $(k + \ell) \times (k + \ell)$ Jacobian block lower-triangular with diagonal blocks $𝔼[\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i}]$ and $𝔼[T _ {i}Z _ {i}Z _ {i}^{\prime}]$!).

**Note.** Section 17.32 Estimation with Time-Invariant Regressors. Source passage: Ch_17/Ch_17.md, lines 1571-1623; manuscript p. 634-635.

---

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

---

### Definition (17.33 Hausman-Taylor model and 2SLS estimator)

**Depends on:** Definition (17.8 within transformation and demeaning operators)

**Statement.**
Hausman and Taylor (1981) consider a generalization of the previous model. Their model is

$$
    Y _ {i t}=X _ {1 i t}^{\prime} \beta _ {1}+X _ {2 i t}^{\prime} \beta _ {2}+Z _ {1 i}^{\prime} \gamma _ {1}+Z _ {2 i}^{\prime} \gamma _ {2}+u _ {i}+\varepsilon _ {i t}
$$

where $X _ {1 i t}$ and $X _ {2 i t}$ are time-varying and $Z _ {1 i}$ and $Z _ {2 i}$ are time-invariant. Let the dimensions of $X _ {1 i t}$, $X _ {2 i t}, Z _ {1 i}$, and $Z _ {2 i}$ be $k _ {1}, k _ {2}, \ell _ {1}$, and $\ell _ {2}$, respectively.

Write the model in matrix notation as

$$
    𝒀=𝑿 _ {1} \beta _ {1}+𝑿 _ {2} \beta _ {2}+𝒁 _ {1} \gamma _ {1}+𝒁 _ {2} \gamma _ {2}+𝒖+\boldsymbol{\varepsilon} . \qquad (17.80)
$$

Let $\overline{𝑿} _ {1}$ and $\overline{𝑿} _ {2}$ denote conformable matrices of individual-specific means and let $\dot{𝑿} _ {1}=𝑿 _ {1}-\overline{𝑿} _ {1}$ and $\dot{𝑿} _ {2}=𝑿 _ {2}-\overline{𝑿} _ {2}$ denote the within-transformed variables.

The Hausman-Taylor model assumes that all regressors are uncorrelated with the idiosyncratic error $\varepsilon _ {i t}$ at all time horizons and that $X _ {1 i t}$ and $Z _ {1 i}$ are exogenous with respect to the fixed effect $u _ {i}$ so that

$$
    \begin{aligned}
    𝔼\left[X _ {1 i t} u _ {i}\right] & =0 \cr
    𝔼\left[Z _ {1 i} u _ {i}\right] & =0 .
    \end{aligned}
$$

The regressors $X _ {2 i t}$ and $Z _ {2 i}$, however, are allowed to be correlated with $u _ {i}$.

Set $𝑿=\left(𝑿 _ {1}, 𝑿 _ {2}, 𝒁 _ {1}, 𝒁 _ {2}\right)$ and $\beta=\left(\beta _ {1}, \beta _ {2}, \gamma _ {1}, \gamma _ {2}\right)$. The assumptions imply the following population moment conditions

$$
    \begin{aligned}
    & 𝔼\left[\dot{𝑿} _ {1}^{\prime}(𝒀-𝑿 \beta)\right]=0 \cr
    & 𝔼\left[\dot{𝑿} _ {2}^{\prime}(𝒀-𝑿 \beta)\right]=0 \cr
    & 𝔼\left[\overline{𝑿} _ {1}^{\prime}(𝒀-𝑿 \beta)\right]=0 \cr
    & 𝔼\left[𝒁 _ {1}^{\prime}(𝒀-𝑿 \beta)\right]=0 .
    \end{aligned}
$$

There are $2 k _ {1}+k _ {2}+\ell _ {1}$ moment conditions and $k _ {1}+k _ {2}+\ell _ {1}+\ell _ {2}$ coefficients. Identification requires $k _ {1} \geq \ell _ {2}$ : that there are at least as many exogenous time-varying regressors as endogenous time-invariant regressors. (This includes the model of the previous section where $k _ {1}=\ell _ {2}=0$.)

Given the moment conditions the coefficients $\beta=\left(\beta _ {1}, \beta _ {2}, \gamma _ {1}, \gamma _ {2}\right)$ can be estimated by 2SLS regression of (17.80) using the instruments $𝒁=\left(\dot{𝑿} _ {1}, \dot{𝑿} _ {2}, \overline{𝑿} _ {1}, 𝒁 _ {1}\right)$ or equivalently $𝒁=\left(𝑿 _ {1}, \dot{𝑿} _ {2}, \overline{𝑿} _ {1}, 𝒁 _ {1}\right)$. This is 2SLS regression treating $𝑿 _ {1}$ and $𝒁 _ {1}$ as exogenous and $𝑿 _ {2}$ and $𝒁 _ {2}$ as endogenous using the excluded instruments $\dot{𝑿} _ {2}$ and $\overline{𝑿} _ {1}$.

**Note (addendum).** Mathematical completion: (1) *Equivalence of the two instrument sets*: For each individual $i$, $𝑿 _ {1i} = \dot{𝑿} _ {1i} + \overline{𝑿} _ {1i}$, so the linear transformation $[\dot{𝑿} _ {1}, \dot{𝑿} _ {2}, \overline{𝑿} _ {1}, 𝒁 _ {1}] \mapsto [\dot{𝑿} _ {1} + \overline{𝑿} _ {1}, \dot{𝑿} _ {2}, \overline{𝑿} _ {1}, 𝒁 _ {1}] = [𝑿 _ {1}, \dot{𝑿} _ {2}, \overline{𝑿} _ {1}, 𝒁 _ {1}]$ is represented by an invertible $(2k _ {1} + k _ {2} + \ell _ {1}) \times (2k _ {1} + k _ {2} + \ell _ {1})$ upper-triangular block matrix of determinant ${1}$; because 2SLS depends on the instrument matrix $𝒁 _ {\mathrm{HT}}$ solely through its column-space orthogonal projector $𝑷 _ {𝒁 _ {\mathrm{HT}}}$, both instrument lists produce **numerically identical** 2SLS estimators! (2) *Exact rank conditions for identification (Hausman and Taylor (1981, Proposition 2.2))*: Beyond the necessary order condition $k _ {1} \ge \ell _ {2}$ (there must be at least as many time-varying $u _ {i}$-exogenous regressors $X _ {1i t}$—whose individual means $\bar{X} _ {1i}$ provide *internal* between-unit instruments after $\dot{X} _ {1it}$ identifies $\beta _ {1}$!—as time-invariant $u _ {i}$-endogenous regressors $Z _ {2i}$), unique population identification of $(\beta _ {1}, \beta _ {2}, \gamma _ {1}, \gamma _ {2})$ under $𝔼[X _ {1is}\varepsilon _ {it}] = 𝟎$, $𝔼[X _ {2is}\varepsilon _ {it}] = 𝟎$, $𝔼[Z _ {1i}\varepsilon _ {it}] = 𝟎$, $𝔼[Z _ {2i}\varepsilon _ {it}] = 𝟎$ ($\forall s, t$) and $𝔼[X _ {1i t}u _ {i}] = 𝟎, 𝔼[Z _ {1i}u _ {i}] = 𝟎$ (on balanced panels, or weighted by $T _ {i}$ on unbalanced panels) holds **if** (sufficient; the necessary and sufficient condition is full column rank of the stacked within/between moment Jacobian) (i) $𝔼[\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i}] \gt 𝟎$ for $\dot{𝑿} _ {i} = [\dot{𝑿} _ {1i}, \dot{𝑿} _ {2i}]$ (identifying $(\beta _ {1}, \beta _ {2})$ from within variation) and (ii) $\mathop{\mathrm{rank}}\nolimits(𝔼[T _ {i}(\bar{X} _ {1i}^{\prime}, Z _ {1i}^{\prime})^{\prime}(Z _ {1i}^{\prime}, Z _ {2i}^{\prime})]) = \ell _ {1} + \ell _ {2}$ with $𝔼[T _ {i}(\bar{X} _ {1i}^{\prime}, Z _ {1i}^{\prime})^{\prime}(\bar{X} _ {1i}^{\prime}, Z _ {1i}^{\prime})] \gt 𝟎$ (equivalently, after projecting $Z _ {2i}$ onto $Z _ {1i}$, $\bar{X} _ {1i}$ has partial rank $\ell _ {2}$ for $Z _ {2i}$).

**Note.** Section 17.33 Hausman-Taylor Model. Source passage: Ch_17/Ch_17.md, lines 1653-1693; manuscript p. 636-637.

**Note (references).** (1) Hausman, Jerry A. and William E. Taylor (1981): “Panel data and unobservable individual effects,” *Econometrica*, 49, 1377-1398. · [DOI 10.2307/1911406](https://doi.org/10.2307/1911406)

---

### Result (17.33 two-step simplification of just-identified Hausman-Taylor 2SLS estimator)

**Depends on:** Definition (17.9 fixed effects estimator), Definition (17.17 least squares estimators of individual fixed effects), Definition (17.33 Hausman-Taylor model and 2SLS estimator), Exercise 17.14

**Regime.** just-identified Hausman-Taylor panel model (k_1 = l_2) with full-rank sample instrument cross-products

**Delivers.** simplification of 2SLS to fixed effects for (beta_1, beta_2) and second-step 2SLS of \widehat{u}\_i on (Z\_{1i}, Z\_{2i}) instrumented by \bar{X}\_{1i}

**Statement.**
When the model is just-identified the estimators simplify as follows. $\widehat{\beta} _ {1}$ and $\widehat{\beta} _ {2}$ are the fixed effects estimator. $\widehat{\gamma} _ {1}$ and $\widehat{\gamma} _ {2}$ equal the 2SLS estimator from a regression of $\widehat{u} _ {i}$ on $Z _ {1 i}$ and $Z _ {2 i}$ using $\bar{X} _ {1 i}$ as an instrument for $Z _ {2 i}$. (See Exercise 17.14.)

**Proof.** Not proved in source. The book says: "(See Exercise 17.14.)"

**Note (addendum).** Mathematical completion (omitted complete proof of just-identified simplification and unbalanced $T _ {i}$-weighting): Assume $k _ {1} = \ell _ {2}$ so the number of instruments $2k _ {1} + k _ {2} + \ell _ {1}$ equals the number of parameters $k _ {1} + k _ {2} + \ell _ {1} + \ell _ {2}$. Set $\dot{𝑿} := [\dot{𝑿} _ {1}, \dot{𝑿} _ {2}] \in ℝ^{n \times (k _ {1}+k _ {2})}$, $𝑿 _ {\mathrm{tv}} := [𝑿 _ {1}, 𝑿 _ {2}]$, $𝒁 _ {\mathrm{ti}} := [𝒁 _ {1}, 𝒁 _ {2}] \in ℝ^{n \times (\ell _ {1}+\ell _ {2})}$, and $𝑾 _ {\mathrm{ti}} := [𝒁 _ {1}, \overline{𝑿} _ {1}] \in ℝ^{n \times (\ell _ {1}+k _ {1})}$, assuming $\dot{𝑿}^{\prime}\dot{𝑿} \gt 𝟎$ and $𝑾 _ {\mathrm{ti}}^{\prime}𝒁 _ {\mathrm{ti}} \in ℝ^{(\ell _ {1}+\ell _ {2}) \times (\ell _ {1}+\ell _ {2})}$ is nonsingular. Because the model is just-identified ($k _ {1} = \ell _ {2}$) and the cross-product matrix $[\dot{𝑿}, 𝑾 _ {\mathrm{ti}}]^{\prime}[𝑿 _ {\mathrm{tv}}, 𝒁 _ {\mathrm{ti}}] = \bigl[\substack{\dot{𝑿}^{\prime}\dot{𝑿}\cr 𝑾 _ {\mathrm{ti}}^{\prime}\overline{𝑿} _ {\mathrm{tv}}}\mkern4mu \substack{𝟎\cr 𝑾 _ {\mathrm{ti}}^{\prime}𝒁 _ {\mathrm{ti}}}\bigr]$ is block lower-triangular (since $\dot{𝑿}^{\prime}𝒁 _ {\mathrm{ti}} = 𝑿 _ {\mathrm{tv}}^{\prime}𝑴 _ {𝑫}𝒁 _ {\mathrm{ti}} = 𝟎$ as $𝒁 _ {\mathrm{ti}}$ is constant within each individual, and $𝑾 _ {\mathrm{ti}}^{\prime}\dot{𝑿} = 𝟎$ so $𝑾 _ {\mathrm{ti}}^{\prime}𝑿 _ {\mathrm{tv}} = 𝑾 _ {\mathrm{ti}}^{\prime}\overline{𝑿} _ {\mathrm{tv}}$) with nonsingular diagonal blocks $\dot{𝑿}^{\prime}\dot{𝑿}$ and $𝑾 _ {\mathrm{ti}}^{\prime}𝒁 _ {\mathrm{ti}}$, 2SLS reduces to exact IV (`Result (12.12 reduction of 2SLS to IV under just-identification)`) solving the two decoupled square systems: (i) $\dot{𝑿}^{\prime}(𝒀 - 𝑿 _ {\mathrm{tv}}\widehat{\beta} _ {\mathrm{tv}} - 𝒁 _ {\mathrm{ti}}\widehat{\gamma}) = \dot{𝑿}^{\prime}(\dot{𝒀} - \dot{𝑿}\widehat{\beta} _ {\mathrm{tv}}) = 𝟎$, whose unique solution is $(\widehat{\beta} _ {1}^{\prime}, \widehat{\beta} _ {2}^{\prime})^{\prime} = (\dot{𝑿}^{\prime}\dot{𝑿})^{-1}\dot{𝑿}^{\prime}\dot{𝒀} = \widehat{\beta} _ {\mathrm{fe}}$; and (ii) substituting $\widehat{\beta} _ {\mathrm{fe}}$ into $𝑾 _ {\mathrm{ti}}^{\prime}(𝒀 - 𝑿 _ {\mathrm{tv}}\widehat{\beta} _ {\mathrm{fe}} - 𝒁 _ {\mathrm{ti}}\widehat{\gamma}) = 𝟎$ and using $𝑾 _ {\mathrm{ti}}^{\prime}(\dot{𝒀} - \dot{𝑿}\widehat{\beta} _ {\mathrm{fe}}) = 𝟎$ gives $𝑾 _ {\mathrm{ti}}^{\prime}(\widehat{𝒖} - 𝒁 _ {\mathrm{ti}}\widehat{\gamma}) = 𝟎$ where $\widehat{𝒖} = \overline{𝒀} - \overline{𝑿} _ {\mathrm{tv}}\widehat{\beta} _ {\mathrm{fe}}$, whose unique solution is $\widehat{\gamma} = (𝑾 _ {\mathrm{ti}}^{\prime}𝒁 _ {\mathrm{ti}})^{-1}𝑾 _ {\mathrm{ti}}^{\prime}\widehat{𝒖} = (\sum _ {i=1}^{N} T _ {i}W _ {\mathrm{ti},i}Z _ {\mathrm{ti},i}^{\prime})^{-1}(\sum _ {i=1}^{N} T _ {i}W _ {\mathrm{ti},i}\widehat{u} _ {i})$! Note that on a *balanced* panel ($T _ {i} \equiv T$), $T$ cancels and $\widehat{\gamma}$ is identical to unweighted individual-level IV/2SLS of $\widehat{u} _ {i}$ on $(Z _ {1i}, Z _ {2i})$ instrumented by $(Z _ {1i}, \bar{X} _ {1i})$, whereas on an *unbalanced* panel the exact equivalence requires weighting each individual $i$ by $T _ {i}$ (equivalently running 2SLS on the $n$-row observation-level dataset!). (**Crucial contrast when $k _ {1} \gt \ell _ {2}$**: When overidentified, $\widehat{\beta} _ {1}$ in untransformed 2SLS is *no longer* equal to $\widehat{\beta} _ {1,\mathrm{fe}}$, because the $k _ {1} - \ell _ {2} \gt 0$ overidentifying between moments $𝔼[\overline{𝑿} _ {1}^{\prime}(𝒀 - 𝑿\beta)] = 𝟎$ carry extra information about $\beta _ {1}$!)

**Note.** The book defers the proof to Exercise 17.14, which is marked UNVERIFIED (an exercise posed without a solution). Section 17.33 Hausman-Taylor Model. Source passage: Ch_17/Ch_17.md, lines 1697-1697; manuscript p. 637.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/SystemIV.lean#L125-L185)

---

### Definition (17.33 Hausman-Taylor GLS-IV estimator)

**Depends on:** Definition (17.15 feasible random effects GLS estimator), Definition (17.33 Hausman-Taylor model and 2SLS estimator)

**Statement.**
Hausman and Taylor derived their estimator under the stronger assumption that the errors $\varepsilon _ {i t}$ and $u _ {i}$ are strictly mean independent and homoskedastic and consequently proposed a GLS-type estimator which is more efficient when these assumptions are correct. Define $\Omega=\mathop{\mathrm{diag}}\nolimits\left(\Omega _ {i}\right)$ where $\Omega _ {i}=𝑰 _ {i}+$ $𝟏 _ {i} 𝟏 _ {i}^{\prime} \sigma _ {u}^{2} / \sigma _ {\varepsilon}^{2}$ and $\sigma _ {\varepsilon}^{2}$ and $\sigma _ {u}^{2}$ are the variances of the error components $\varepsilon _ {i t}$ and $u _ {i}$. Define as well the transformed variables $\widetilde{𝒀}=\Omega^{-1 / 2} 𝒀, \widetilde{𝑿}=\Omega^{-1 / 2} 𝑿$ and $\widetilde{𝒁}=\Omega^{-1 / 2} 𝒁$. The Hausman-Taylor estimator is

$$
    \begin{aligned}
    \widehat{\beta} _ {\mathrm{ht}} & =\left(𝑿^{\prime} \Omega^{-1} 𝒁\left(𝒁^{\prime} \Omega^{-1} 𝒁\right)^{-1} 𝒁^{\prime} \Omega^{-1} 𝑿\right)^{-1}\left(𝑿^{\prime} \Omega^{-1} 𝒁\left(𝒁^{\prime} \Omega^{-1} 𝒁\right)^{-1} 𝒁^{\prime} \Omega^{-1} 𝒀\right) \cr
    & =\left(\widetilde{𝑿}^{\prime} \widetilde{𝒁}\left(\widetilde{𝒁}^{\prime} \widetilde{𝒁}\right)^{-1} \widetilde{𝒁}^{\prime} \widetilde{𝑿}\right)^{-1}\left(\widetilde{𝑿}^{\prime} \widetilde{𝒁}\left(\widetilde{𝒁}^{\prime} \widetilde{𝒁}\right)^{-1} \widetilde{𝒁}^{\prime} \widetilde{𝒀}\right) .
    \end{aligned}
$$

Recall from (17.47) that $\Omega _ {i}^{-1 / 2}=𝑴 _ {i}+\rho _ {i} 𝑷 _ {i}$ where $\rho _ {i}$ is defined in (17.46). Thus

$$
    \begin{aligned}
    \widetilde{Y} _ {i} & =Y _ {i}-\left(1-\rho _ {i}\right) \bar{Y} _ {i} \cr
    \widetilde{X} _ {1 i} & =X _ {1 i}-\left(1-\rho _ {i}\right) \bar{X} _ {1 i} \cr
    \widetilde{X} _ {2 i} & =X _ {2 i}-\left(1-\rho _ {i}\right) \bar{X} _ {2 i} \cr
    \widetilde{Z} _ {1 i} & =\rho _ {i} Z _ {1 i} \cr
    \widetilde{Z} _ {2 i} & =\rho _ {i} Z _ {2 i} \cr
    \widetilde{\dot{X}} _ {1 i} & =\dot{X} _ {1 i} \cr
    \widetilde{\dot{X}} _ {2 i} & =\dot{X} _ {2 i} .
    \end{aligned}
$$

It follows that the Hausman-Taylor estimator can be calculated by 2SLS regression of $\widetilde{𝒀} _ {i}$ on $\left(\widetilde{𝑿} _ {1 i}, \widetilde{𝑿} _ {2 i}, \rho _ {i} 𝒁 _ {1 i}, \rho _ {i} 𝒁 _ {2 i}\right)$ using the instruments $\left(\dot{𝑿} _ {1 i}, \dot{𝑿} _ {2 i}, \rho _ {i} \overline{𝑿} _ {1 i}, \rho _ {i} 𝒁 _ {2 i}\right)$.

When the panel is balanced the coefficients $\rho _ {i}$ all equal and scale out from the instruments. Thus the estimator can be calculated by 2SLS regression of $\widetilde{𝒀} _ {i}$ on ( $\widetilde{𝑿} _ {1 i}, \widetilde{𝑿} _ {2 i}, 𝒁 _ {1 i}, 𝒁 _ {2 i}$ ) using the instruments $\left(\dot{𝑿} _ {1 i}, \dot{𝑿} _ {2 i}, \overline{𝑿} _ {1 i}, 𝒁 _ {2 i}\right)$.

In practice $\rho _ {i}$ is unknown. It can be estimated as in (17.48) with the modification that the error variance is estimated from the untransformed 2SLS regression. Under the homoskedasticity assumptions used by Hausman and Taylor the estimator $\widehat{\beta} _ {\mathrm{ht}}$ has a classical asymptotic covariance matrix. When these assumptions are relaxed the covariance matrix can be estimated using cluster-robust methods.

**Referenced equations:**

$$
    \rho _ {i}=\frac{\sigma _ {\varepsilon}}{\sqrt{\sigma _ {\varepsilon}^{2}+T _ {i} \sigma _ {u}^{2}}} . \qquad (17.46)
$$

$$
    \Omega _ {i}^{-1 / 2}=𝑴 _ {i}+\rho _ {i} 𝑷 _ {i}=𝑰 _ {i}-\left(1-\rho _ {i}\right) 𝑷 _ {i} . \qquad (17.47)
$$

$$
    \widehat{\rho} _ {i}=\frac{\widehat{\sigma} _ {\varepsilon}}{\sqrt{\widehat{\sigma} _ {\varepsilon}^{2}+T _ {i} \widehat{\sigma} _ {u}^{2}}} \qquad (17.48)
$$

**Note (printed slip).** In both the unbalanced-panel and balanced-panel 2SLS descriptions of the Hausman-Taylor estimator, the instrument list prints endogenous $\rho _ {i} 𝒁 _ {2 i}$ and $𝒁 _ {2 i}$ instead of exogenous $\rho _ {i} 𝒁 _ {1 i}$ and $𝒁 _ {1 i}$.

**Note (addendum).** Mathematical completion: (1) *Why untransformed instruments equal transformed instruments*: Reading exogenous $\rho _ {i}𝒁 _ {1i}$ and $𝒁 _ {1i}$ in place of printed $\rho _ {i}𝒁 _ {2i}$ and $𝒁 _ {2i}$ in the instrument lists, observe that applying $\boldsymbol{\Omega} _ {i}^{-1/2} = 𝑴 _ {i} + \rho _ {i}𝑷 _ {i}$ ((17.47)) to the raw HT instrument matrix $𝒁 _ {i} = [\dot{𝑿} _ {1i}, \dot{𝑿} _ {2i}, \overline{𝑿} _ {1i}, 𝒁 _ {1i}]$ yields $\widetilde{𝒁} _ {i} = \boldsymbol{\Omega} _ {i}^{-1/2}𝒁 _ {i} = [\dot{𝑿} _ {1i}, \dot{𝑿} _ {2i}, \rho _ {i}\overline{𝑿} _ {1i}, \rho _ {i}𝒁 _ {1i}]$ (because $𝑴 _ {i}\dot{𝑿} _ {ji} = \dot{𝑿} _ {ji}$, $𝑷 _ {i}\dot{𝑿} _ {ji} = 𝟎$, and $𝑴 _ {i}\overline{𝑿} _ {1i} = 𝟎, 𝑷 _ {i}\overline{𝑿} _ {1i} = \overline{𝑿} _ {1i}$!). Moreover, on a *balanced* panel ($\rho _ {i} \equiv \rho \gt 0$), $\widetilde{𝒁} = [\dot{𝑿} _ {1}, \dot{𝑿} _ {2}, \overline{𝑿} _ {1}, 𝒁 _ {1}]\mathop{\mathrm{diag}}\nolimits(𝑰 _ {k _ {1}+k _ {2}}, \rho 𝑰 _ {k _ {1}+\ell _ {1}})$ has the **exact same column space** as untransformed $𝒁 = [\dot{𝑿} _ {1}, \dot{𝑿} _ {2}, \overline{𝑿} _ {1}, 𝒁 _ {1}]$, so $𝑷 _ {\widetilde{𝒁}} = 𝑷 _ {𝒁}$ and balanced-panel $\widehat{\beta} _ {\mathrm{ht}}$ can be computed by instrumenting $(\widetilde{𝒀}, \widetilde{𝑿})$ with untransformed $𝒁$! (2) *Consistent variance-component estimation and efficiency*: In feasible HT (`xthtaylor` in Stata; Hausman and Taylor (1981, Section 2.4); Baltagi (2013, Section 7.4)), $\widehat{\sigma} _ {\varepsilon}^{2} = (n - N)^{-1}\sum _ {i=1}^{N}\sum _ {t \in S _ {i}}\widehat{\varepsilon} _ {it,\mathrm{fe}}^{2}$ is estimated from the within regression of $\dot{Y} _ {it}$ on $(\dot{X} _ {1it}, \dot{X} _ {2it})$, while consistent estimation of $\sigma _ {u}^{2}$ uses the second-step IV/2SLS residuals $\widehat{\eta} _ {i} := \bar{Y} _ {i} - \bar{X} _ {1i}^{\prime}\widehat{\beta} _ {1,\mathrm{fe}} - \bar{X} _ {2i}^{\prime}\widehat{\beta} _ {2,\mathrm{fe}} - Z _ {1i}^{\prime}\widehat{\gamma} _ {1,\mathrm{iv}} - Z _ {2i}^{\prime}\widehat{\gamma} _ {2,\mathrm{iv}}$ via $\widehat{\sigma} _ {u}^{2} = \max(0, N^{-1}\sum _ {i=1}^{N}\widehat{\eta} _ {i}^{2} - \widehat{\sigma} _ {\varepsilon}^{2}/\bar{T})$ (since $\eta _ {i} = u _ {i} + \bar{\varepsilon} _ {i}$ has $\mathop{\mathrm{var}}\nolimits(\eta _ {i}) = \sigma _ {u}^{2} + \sigma _ {\varepsilon}^{2}/T _ {i}$). Under conditional homoskedasticity $\mathop{\mathrm{var}}\nolimits(𝒆 _ {i} \mid 𝑿 _ {1i}, 𝑿 _ {2i}, Z _ {1i}, Z _ {2i}) = \sigma _ {\varepsilon}^{2}\boldsymbol{\Omega} _ {i}$ with $k _ {1} \ge \ell _ {2}$, $\widehat{\beta} _ {\mathrm{ht}}$ achieves the optimal instrumental-variable covariance $\sigma _ {\varepsilon}^{2}(𝔼[\widetilde{𝑿} _ {i}^{\prime}\widetilde{𝒁} _ {i}] (𝔼[\widetilde{𝒁} _ {i}^{\prime}\widetilde{𝒁} _ {i}])^{-1}𝔼[\widetilde{𝒁} _ {i}^{\prime}\widetilde{𝑿} _ {i}])^{-1}$ and is strictly more efficient than fixed effects on $\beta _ {1}$ whenever $k _ {1} \gt \ell _ {2}$ (whereas if $k _ {1} = \ell _ {2}$ is just-identified on a balanced panel, $\widehat{\beta} _ {1,\mathrm{ht}} \equiv \widehat{\beta} _ {1,\mathrm{fe}}$ and $\widehat{\beta} _ {2,\mathrm{ht}} \equiv \widehat{\beta} _ {2,\mathrm{fe}}$ identically!; Amemiya and MaCurdy (1986) obtain further overidentifying efficiency gains by using each period $(X _ {1i1}, \dots, X _ {1iT})$ separately rather than only $\bar{X} _ {1i}$).

**Note.** Section 17.33 Hausman-Taylor Model. Source passage: Ch_17/Ch_17.md, lines 1705-1732; manuscript p. 637.

**Note (references).** (1) Amemiya, Takeshi and Thomas E. MaCurdy (1986): “Instrumental-variable estimation of an error-components model,” *Econometrica*, 54, 869-880. · [DOI 10.2307/1912840](https://doi.org/10.2307/1912840) (2) Baltagi, Badi H. (2013): *Econometric Analysis of Panel Data*, Fifth Edition, Wiley. · [ISBN 978-1-118-67232-7](https://openlibrary.org/isbn/9781118672327) (3) Hausman, Jerry A. and William E. Taylor (1981): “Panel data and unobservable individual effects,” *Econometrica*, 49, 1377-1398. · [DOI 10.2307/1911406](https://doi.org/10.2307/1911406)

---

[Previous part](part_08.md) · [Next part](part_10.md)
