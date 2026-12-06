[Econometrics: records](../README.md) / [`ch17`](../ch17.md) / part 4 of 12

### Result (17.12 unbiasedness of fixed effects error variance estimator)

**Depends on:** Definition (17.7 strict mean independence in fixed effect model), Result (17.9 conditional unbiasedness and variance of fixed effects estimator), Definition (17.12 classical and cluster-robust covariance estimators for fixed effects), Exercise 17.8

**Regime.** fixed effects model under strict mean independence (17.18), conditional homoskedasticity (17.25), and serial uncorrelation (17.26)

**Delivers.** finite-sample unbiasedness of the degree-of-freedom-adjusted error variance estimator (17.37) for sigma_varepsilon^2

**Statement.**
The $N+k$ degree of freedom adjustment is motivated by the dummy variable representation. You can verify that $\widehat{\sigma} _ {\varepsilon}^{2}$ is unbiased for $\sigma _ {\varepsilon}^{2}$ under assumptions (17.18), (17.25) and (17.26). See Exercise 17.8.

**Referenced equations:**

$$
    𝔼\left[\varepsilon _ {i t} \mid 𝑿 _ {i}\right]=0 . \qquad (17.18)
$$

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

$$
    \widehat{\sigma} _ {\varepsilon}^{2}=\frac{1}{n-N-k} \sum _ {i=1}^{n} \sum _ {t \in S _ {i}} \widehat{\varepsilon} _ {i t}^{2}=\frac{1}{n-N-k} \sum _ {i=1}^{n} \widehat{\boldsymbol{\varepsilon}} _ {i}^{\prime} \widehat{\boldsymbol{\varepsilon}} _ {i} . \qquad (17.37)
$$

**Proof.** Not proved in source. The book says: "See Exercise 17.8."

**Note (addendum).** Mathematical completion (omitted proof of exact finite-sample unbiasedness of $\widehat{\sigma} _ {\varepsilon}^{2}$): Assume (17.16) with $T _ {i} \ge 1$ ($i = 1, \dots, N$), $\mathop{\mathrm{rank}}\nolimits(\dot{𝑿}) = k$, $n - N - k \gt 0$, and (17.18), (17.25), (17.26) holding conditional on the full-sample regressor matrix $𝑿$ with cross-individual conditional uncorrelatedness $𝔼[\boldsymbol{\varepsilon} _ {i}\boldsymbol{\varepsilon} _ {j}^{\prime} \mid 𝑿] = 𝟎$ ($i \ne j$), so $𝔼[\boldsymbol{\varepsilon} \mid 𝑿] = 𝟎$ and $𝔼[\boldsymbol{\varepsilon}\boldsymbol{\varepsilon}^{\prime} \mid 𝑿] = \sigma _ {\varepsilon}^{2}𝑰 _ {n}$. Define the within-regressor projection matrix $𝑷 _ {\dot{𝑿}} := \dot{𝑿}(\dot{𝑿}^{\prime}\dot{𝑿})^{-1}\dot{𝑿}^{\prime}$ and residual maker $𝑴 _ {\mathrm{fe}} := 𝑴 _ {𝑫} - 𝑷 _ {\dot{𝑿}}$. Because $\dot{𝑿} = 𝑴 _ {𝑫}𝑿$, we have $𝑴 _ {𝑫}𝑷 _ {\dot{𝑿}} = 𝑷 _ {\dot{𝑿}}𝑴 _ {𝑫} = 𝑷 _ {\dot{𝑿}}$, so $𝑴 _ {\mathrm{fe}}$ is symmetric and idempotent ($𝑴 _ {\mathrm{fe}}^{2} = 𝑴 _ {𝑫}^{2} - 2𝑷 _ {\dot{𝑿}} + 𝑷 _ {\dot{𝑿}}^{2} = 𝑴 _ {𝑫} - 𝑷 _ {\dot{𝑿}} = 𝑴 _ {\mathrm{fe}}$), annihilates both $𝑫$ and $𝑿$ ($𝑴 _ {\mathrm{fe}}𝑫 = 𝟎$, $𝑴 _ {\mathrm{fe}}𝑿 = \dot{𝑿} - 𝑷 _ {\dot{𝑿}}\dot{𝑿} = 𝟎$), and produces the fixed-effects residual vector $\widehat{\boldsymbol{\varepsilon}} = \dot{𝒀} - \dot{𝑿}\widehat{\beta} _ {\mathrm{fe}} = (𝑰 _ {n} - 𝑷 _ {\dot{𝑿}})𝑴 _ {𝑫}(𝑿\beta + 𝑫u + \boldsymbol{\varepsilon}) = 𝑴 _ {\mathrm{fe}}\boldsymbol{\varepsilon}$. Computing the trace gives $\mathop{\mathrm{tr}}\nolimits(𝑴 _ {\mathrm{fe}}) = \mathop{\mathrm{tr}}\nolimits(𝑴 _ {𝑫}) - \mathop{\mathrm{tr}}\nolimits(𝑷 _ {\dot{𝑿}}) = \sum _ {i=1}^{N}\mathop{\mathrm{tr}}\nolimits(𝑴 _ {i}) - \mathop{\mathrm{tr}}\nolimits((\dot{𝑿}^{\prime}\dot{𝑿})^{-1}\dot{𝑿}^{\prime}\dot{𝑿}) = \sum _ {i=1}^{N}(T _ {i} - 1) - \mathop{\mathrm{tr}}\nolimits(𝑰 _ {k}) = n - N - k$. Using $\widehat{\boldsymbol{\varepsilon}}^{\prime}\widehat{\boldsymbol{\varepsilon}} = \boldsymbol{\varepsilon}^{\prime}𝑴 _ {\mathrm{fe}}^{\prime}𝑴 _ {\mathrm{fe}}\boldsymbol{\varepsilon} = \mathop{\mathrm{tr}}\nolimits(𝑴 _ {\mathrm{fe}}\boldsymbol{\varepsilon}\boldsymbol{\varepsilon}^{\prime})$ and linearity of conditional expectation with $\sigma(𝑿)$-measurable $𝑴 _ {\mathrm{fe}}$ (`Theorem 2.3`), $𝔼[\sum _ {i=1}^{N}\widehat{\boldsymbol{\varepsilon}} _ {i}^{\prime}\widehat{\boldsymbol{\varepsilon}} _ {i} \mid 𝑿] = \mathop{\mathrm{tr}}\nolimits(𝑴 _ {\mathrm{fe}}𝔼[\boldsymbol{\varepsilon}\boldsymbol{\varepsilon}^{\prime} \mid 𝑿]) = \sigma _ {\varepsilon}^{2}\mathop{\mathrm{tr}}\nolimits(𝑴 _ {\mathrm{fe}}) = (n - N - k)\sigma _ {\varepsilon}^{2}$ a.s., so dividing by $n - N - k \gt 0$ in (17.37) (reading upper limit $N$ for printed $n$) yields $𝔼[\widehat{\sigma} _ {\varepsilon}^{2} \mid 𝑿] = \sigma _ {\varepsilon}^{2}$ a.s. and, by `Theorem 2.1` (provided $ℙ(\mathop{\mathrm{rank}}\nolimits(\dot{𝑿}) = k) = 1$), $𝔼[\widehat{\sigma} _ {\varepsilon}^{2}] = \sigma _ {\varepsilon}^{2}$.

**Note.** The book defers the proof to Exercise 17.8, which is marked UNVERIFIED (an exercise posed without a solution). Section 17.12 Fixed Effects Covariance Matrix Estimation. Source passage: Ch_17/Ch_17.md, lines 696-696; manuscript p. 615.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/FixedMoments.lean#L100-L169)

---

### Definition (17.14 between estimator and individual-effect variance estimator)

**Depends on:** Assumption 17.1, Definition (17.8 within transformation and demeaning operators), Definition (17.12 classical and cluster-robust covariance estimators for fixed effects)

**Statement.**
The **between estimator** is calculated from the individual-mean equation (17.20)

$$
    \bar{Y} _ {i}=\bar{X} _ {i}^{\prime} \beta+u _ {i}+\bar{\varepsilon} _ {i} . \qquad (17.41)
$$

Estimation can be done at the level of individuals or at the level of observations. Least squares applied to (17.41) at the level of the $N$ individuals is

$$
    \widehat{\beta} _ {\mathrm{be}}=\left(\sum _ {i=1}^{N} \bar{X} _ {i} \bar{X} _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{N} \bar{X} _ {i} \bar{Y} _ {i}\right) .
$$

Least squares applied to (17.41) at the level of observations is

$$
    \widetilde{\beta} _ {\mathrm{be}}=\left(\sum _ {i=1}^{N} \sum _ {t \in S _ {i}} \bar{X} _ {i} \bar{X} _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{N} \sum _ {t \in S _ {i}} \bar{X} _ {i} \bar{Y} _ {i}\right)=\left(\sum _ {i=1}^{N} T _ {i} \bar{X} _ {i} \bar{X} _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{N} T _ {i} \bar{X} _ {i} \bar{Y} _ {i}\right) .
$$

In balanced panels $\widetilde{\beta} _ {\mathrm{be}}=\widehat{\beta} _ {\mathrm{be}}$ but they differ on unbalanced panels. $\widetilde{\beta} _ {\mathrm{be}}$ equals weighted least squares applied at the level of individuals with weight $T _ {i}$.

Under the random effects assumptions (Assumption 17.1) $\widehat{\beta} _ {\text {be }}$ is unbiased for $\beta$ and has variance

$$
    𝑽 _ {\mathrm{be}}=\mathop{\mathrm{var}}\nolimits\left[\widehat{\beta} _ {\mathrm{be}} \mid 𝑿\right]=\left(\sum _ {i=1}^{N} \bar{X} _ {i} \bar{X} _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{N} \bar{X} _ {i} \bar{X} _ {i}^{\prime} \mkern0mu \sigma _ {i}^{2}\right)\left(\sum _ {i=1}^{N} \bar{X} _ {i} \bar{X} _ {i}^{\prime}\right)^{-1}
$$

where

$$
    \sigma _ {i}^{2}=\mathop{\mathrm{var}}\nolimits\left[u _ {i}+\bar{\varepsilon} _ {i}\right]=\sigma _ {u}^{2}+\frac{\sigma _ {\varepsilon}^{2}}{T _ {i}}
$$

is the variance of the error in (17.41). When the panel is balanced the variance formula simplifies to

$$
    𝑽 _ {\mathrm{be}}=\mathop{\mathrm{var}}\nolimits\left[\widehat{\beta} _ {\mathrm{be}} \mid 𝑿\right]=\left(\sum _ {i=1}^{N} \bar{X} _ {i} \bar{X} _ {i}^{\prime}\right)^{-1}\left(\sigma _ {u}^{2}+\frac{\sigma _ {\varepsilon}^{2}}{T}\right) .
$$

Instead, its primary application is to construct an estimate of $\sigma _ {u}^{2}$. First, consider estimation of

$$
    \sigma _ {b}^{2}=\frac{1}{N} \sum _ {i=1}^{N} \sigma _ {i}^{2}=\sigma _ {u}^{2}+\frac{1}{N} \sum _ {i=1}^{N} \frac{\sigma _ {\varepsilon}^{2}}{T _ {i}}=\sigma _ {u}^{2}+\frac{\sigma _ {\varepsilon}^{2}}{\bar{T}}
$$

where $\bar{T}=N / \sum _ {i=1}^{N} T _ {i}^{-1}$ is the harmonic mean of $T _ {i}$. (In the case of a balanced panel $\bar{T}=T$.) A natural estimator of $\sigma _ {b}^{2}$ is

$$
    \widehat{\sigma} _ {b}^{2}=\frac{1}{N-k} \sum _ {i=1}^{N} \widehat{e} _ {b i}^{2} . \qquad (17.42)
$$

where $\widehat{e} _ {b i}=\bar{Y} _ {i}-\bar{X} _ {i}^{\prime} \widehat{\beta} _ {\text {be }}$ are the between residuals. (Either $\widehat{\beta} _ {\text {be }}$ or $\widetilde{\beta} _ {\text {be }}$ can be used.)

From the relation $\sigma _ {b}^{2}=\sigma _ {u}^{2}+\sigma _ {\varepsilon}^{2} / \bar{T}$ and (17.42) we can deduce an estimator for $\sigma _ {u}^{2}$. We have already described an estimator $\widehat{\sigma} _ {\varepsilon}^{2}$ for $\sigma _ {\varepsilon}^{2}$ in (17.37) for the fixed effects model. Since the fixed effects model holds under weaker conditions than the random effects model, $\widehat{\sigma} _ {\varepsilon}^{2}$ is valid for the latter as well. This suggests the following estimator for $\sigma _ {u}^{2}$

$$
    \widehat{\sigma} _ {u}^{2}=\widehat{\sigma} _ {b}^{2}-\frac{\widehat{\sigma} _ {\varepsilon}^{2}}{\bar{T}} . \qquad (17.43)
$$

To summarize, the fixed effect estimator is used for $\widehat{\sigma} _ {\varepsilon}^{2}$, the between estimator for $\widehat{\sigma} _ {b}^{2}$, and $\widehat{\sigma} _ {u}^{2}$ is constructed from the two.

It is possible for (17.43) to be negative. It is typical to use the constrained estimator

$$
    \widehat{\sigma} _ {u}^{2}=\max \left[0, \widehat{\sigma} _ {b}^{2}-\frac{\widehat{\sigma} _ {\varepsilon}^{2}}{\bar{T}}\right] . \qquad (17.44)
$$

(17.44) is the most common estimator for $\sigma _ {u}^{2}$ in the random effects model.

**Referenced equations:**

$$
    \bar{Y} _ {i}=\bar{X} _ {i}^{\prime} \beta+u _ {i}+\bar{\varepsilon} _ {i} \qquad (17.20)
$$

$$
    \widehat{\sigma} _ {\varepsilon}^{2}=\frac{1}{n-N-k} \sum _ {i=1}^{n} \sum _ {t \in S _ {i}} \widehat{\varepsilon} _ {i t}^{2}=\frac{1}{n-N-k} \sum _ {i=1}^{n} \widehat{\boldsymbol{\varepsilon}} _ {i}^{\prime} \widehat{\boldsymbol{\varepsilon}} _ {i} . \qquad (17.37)
$$

**Note (addendum).** Mathematical completion: (1) *Rank, intercept, and Gauss–Markov comparison*: Uniqueness of $\widehat{\beta} _ {\mathrm{be}}$ (and $\widetilde{\beta} _ {\mathrm{be}}$) requires $\sum _ {i=1}^{N}\bar{X} _ {i}\bar{X} _ {i}^{\prime} \gt 𝟎$ (hence $N \ge k$, with an explicit constant ${1}$ included in $X _ {i t}$ whenever $𝔼[u _ {i}] \ne 0$). Under `Assumption 17.1` conditional on $𝑿$ across independent individuals with $T _ {i} \ge 1$, $\sigma _ {i}^{2} = \mathop{\mathrm{var}}\nolimits[u _ {i} + \bar{\varepsilon} _ {i} \mid 𝑿 _ {i}] = \sigma _ {u}^{2} + \sigma _ {\varepsilon}^{2}/T _ {i} = \sigma _ {\varepsilon}^{2}/(T _ {i}\rho _ {i}^{2})$ ((17.46)), so WLS on (17.41) with optimal weights $\sigma _ {i}^{-2}$ has variance $𝑽 _ {\mathrm{be}}^{\mathrm{GLS}} = \sigma _ {\varepsilon}^{2}(\sum _ {i=1}^{N} T _ {i}\rho _ {i}^{2}\bar{X} _ {i}\bar{X} _ {i}^{\prime})^{-1} \le \min(𝑽 _ {\mathrm{be}}, \mathop{\mathrm{var}}\nolimits[\widetilde{\beta} _ {\mathrm{be}} \mid 𝑿])$ by `Theorem 4.5`; and since $\sum _ {i=1}^{N}𝑿 _ {i}^{\prime}\boldsymbol{\Omega} _ {i}^{-1}𝑿 _ {i} = \sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} + \sum _ {i=1}^{N} T _ {i}\rho _ {i}^{2}\bar{X} _ {i}\bar{X} _ {i}^{\prime} \ge \sum _ {i=1}^{N} T _ {i}\rho _ {i}^{2}\bar{X} _ {i}\bar{X} _ {i}^{\prime} \gt 𝟎$, Loewner inversion gives $𝑽 _ {\mathrm{gls}} \le 𝑽 _ {\mathrm{be}}^{\mathrm{GLS}} \le 𝑽 _ {\mathrm{be}}$. (2) *Exact finite-sample expectation vs asymptotic validity of Swamy–Arora (17.42)–(17.44)*: Let $\overline{𝑿} _ {N} := (\bar{X} _ {1}, \dots, \bar{X} _ {N})^{\prime} \in ℝ^{N \times k}$ have full rank $k \lt N$ and leverages $h _ {bi} := \bar{X} _ {i}^{\prime}(\overline{𝑿} _ {N}^{\prime}\overline{𝑿} _ {N})^{-1}\bar{X} _ {i}$ ($\sum _ {i=1}^{N} h _ {bi} = k$). For $\widehat{e} _ {bi} = \bar{Y} _ {i} - \bar{X} _ {i}^{\prime}\widehat{\beta} _ {\mathrm{be}}$, `Assumption 17.1` gives $𝔼[\sum _ {i=1}^{N}\widehat{e} _ {bi}^{2} \mid 𝑿] = \mathop{\mathrm{tr}}\nolimits((𝑰 _ {N} - 𝑷 _ {\overline{𝑿} _ {N}})\mathop{\mathrm{diag}}\nolimits(\sigma _ {1}^{2}, \dots, \sigma _ {N}^{2})) = \sum _ {i=1}^{N}(1 - h _ {bi})(\sigma _ {u}^{2} + \sigma _ {\varepsilon}^{2}/T _ {i}) = (N - k)\sigma _ {u}^{2} + \sigma _ {\varepsilon}^{2}\sum _ {i=1}^{N}(1 - h _ {bi})/T _ {i}$. In a *balanced* panel ($T _ {i} \equiv T = \bar{T}$), this equals $(N - k)(\sigma _ {u}^{2} + \sigma _ {\varepsilon}^{2}/T)$, so (17.43) $\widehat{\sigma} _ {b}^{2} - \widehat{\sigma} _ {\varepsilon}^{2}/T$ is **exactly unbiased** for $\sigma _ {u}^{2}$ (Swamy and Arora (1972)); in an *unbalanced* panel, $\frac{1}{N - k}\sum _ {i=1}^{N}\frac{1 - h _ {bi}}{T _ {i}}$ differs from $\bar{T}^{-1} = \frac{1}{N}\sum _ {i=1}^{N} T _ {i}^{-1}$ by $\frac{1}{N - k}(\frac{k}{\bar{T}} - \sum _ {i=1}^{N}\frac{h _ {bi}}{T _ {i}}) = O(N^{-1})$, so (17.43) is $O(N^{-1})$-biased in finite samples and consistent as $N \to \infty$ (compare Baltagi (2013, Section 9.2.1)). Truncating negative draws at ${0}$ in (17.44) ensures $\widehat{\sigma} _ {u}^{2} \ge 0$ (hence real $\widehat{\rho} _ {i} \in (0, 1]$ in (17.48)) and preserves consistency $\widehat{\sigma} _ {u}^{2} \xrightarrow{p} \sigma _ {u}^{2}$ by `Theorem 6.6` since $u \mapsto \max(0, u)$ is continuous on $ℝ$, though at the boundary $\sigma _ {u}^{2} = 0$ the centered error $\sqrt{N}(\widehat{\sigma} _ {b}^{2} - \widehat{\sigma} _ {\varepsilon}^{2}/\bar{T})$ converges in distribution to a mean-zero normal law so $ℙ(\widehat{\sigma} _ {u}^{2} = 0) \to 1/2$.

**Note.** Section 17.14 Between Estimator. Source passage: Ch_17/Ch_17.md, lines 760-796, 800-828; manuscript p. 617-619.

**Note (references).** (1) Baltagi, Badi H. (2013): *Econometric Analysis of Panel Data*, Fifth Edition, Wiley. · [ISBN 978-1-118-67232-7](https://openlibrary.org/isbn/9781118672327) (2) Swamy, P. A. V. B. and S. S. Arora (1972): “The exact finite sample properties of the estimators of coefficients in the error components regression models,” *Econometrica*, 40, 261-275. · [DOI 10.2307/1909405](https://doi.org/10.2307/1909405)

---

### Result (17.15 partial within transformation of random effects GLS)

**Depends on:** Definition (17.6 random effects error covariance and equi-correlation model), Definition (17.6 random effects GLS estimator and cluster-robust variance estimator), Definition (17.8 within transformation and demeaning operators)

**Regime.** deterministic matrix algebra for the one-way random effects covariance matrix Omega_i = I_i + 1_i 1_i' sigma_u^2 / sigma_varepsilon^2

**Delivers.** orthogonal projection decomposition Omega_i^{-1/2} = M_i + rho_i P_i and partial within transformation representation of random effects GLS

**Statement.**
The random effects estimator can be written as

$$
    \widehat{\beta} _ {\mathrm{re}}=\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} \mkern0mu \Omega _ {i}^{-1} 𝑿 _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} \mkern0mu \Omega _ {i}^{-1} 𝒀 _ {i}\right)=\left(\sum _ {i=1}^{N} \mkern0mu \widetilde{𝑿} _ {i}^{\prime} \widetilde{𝑿} _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu \widetilde{𝑿} _ {i}^{\prime} \widetilde{𝒀} _ {i}\right) \qquad (17.45)
$$

where $\widetilde{𝑿} _ {i}=\Omega _ {i}^{-1 / 2} 𝑿 _ {i}$ and $\widetilde{𝒀} _ {i}=\Omega _ {i}^{-1 / 2} 𝒀 _ {i}$. It is instructive to study these transformations.

Therefore the transformation used by the GLS estimator is

$$
    \tilde{𝒀} _ {i}=\left(𝑰 _ {i}-\left(1-\rho _ {i}\right) 𝑷 _ {i}\right) 𝒀 _ {i}=𝒀 _ {i}-\left(1-\rho _ {i}\right) 𝟏 _ {i} \bar{Y} _ {i}
$$

which is a partial within transformation.

**Proof.**
Define $𝑷 _ {i}=𝟏 _ {i}\left(𝟏 _ {i}^{\prime} 𝟏 _ {i}\right)^{-1} 𝟏 _ {i}^{\prime}$ so that $𝑴 _ {i}=𝑰 _ {i}-𝑷 _ {i}$. Thus while $𝑴 _ {i}$ is the within operator, $𝑷 _ {i}$ can be called the individual-mean operator since $𝑷 _ {i} 𝒀 _ {i}=𝟏 _ {i} \bar{Y} _ {i}$. We can write

$$
    \Omega _ {i}=𝑰 _ {i}+𝟏 _ {i} 𝟏 _ {i}^{\prime} \sigma _ {u}^{2} / \sigma _ {\varepsilon}^{2}=𝑰 _ {i}+\frac{T _ {i} \sigma _ {u}^{2}}{\sigma _ {\varepsilon}^{2}} 𝑷 _ {i}=𝑴 _ {i}+\rho _ {i}^{-2} 𝑷 _ {i}
$$

where

$$
    \rho _ {i}=\frac{\sigma _ {\varepsilon}}{\sqrt{\sigma _ {\varepsilon}^{2}+T _ {i} \sigma _ {u}^{2}}} . \qquad (17.46)
$$

Since the matrices $𝑴 _ {i}$ and $𝑷 _ {i}$ are idempotent and orthogonal we find that $\Omega _ {i}^{-1}=𝑴 _ {i}+\rho _ {i}^{2} 𝑷 _ {i}$ and

$$
    \Omega _ {i}^{-1 / 2}=𝑴 _ {i}+\rho _ {i} 𝑷 _ {i}=𝑰 _ {i}-\left(1-\rho _ {i}\right) 𝑷 _ {i} . \qquad (17.47)
$$

**Note (addendum).** Mathematical completion (complete spectral verification of $\boldsymbol{\Omega} _ {i}^{-1}$, $\boldsymbol{\Omega} _ {i}^{-1/2}$, and (17.45)): Assume $T _ {i} \ge 1$, $\sigma _ {\varepsilon}^{2} \gt 0$, and $\sigma _ {u}^{2} \ge 0$, so $\rho _ {i} = \sigma _ {\varepsilon}/\sqrt{\sigma _ {\varepsilon}^{2} + T _ {i}\sigma _ {u}^{2}} \in (0, 1]$ ((17.46)) and $\rho _ {i}^{-2} = 1 + T _ {i}\sigma _ {u}^{2}/\sigma _ {\varepsilon}^{2} \ge 1$ are well-defined (Baltagi (2023, Definition (Eq. 10))). Since $𝑷 _ {i} = T _ {i}^{-1}𝟏 _ {i}𝟏 _ {i}^{\prime}$ and $𝑴 _ {i} = 𝑰 _ {i} - 𝑷 _ {i}$ satisfy $𝑴 _ {i}^{\prime} = 𝑴 _ {i}$, $𝑷 _ {i}^{\prime} = 𝑷 _ {i}$, $𝑴 _ {i}^{2} = 𝑴 _ {i}$, $𝑷 _ {i}^{2} = 𝑷 _ {i}$, $𝑴 _ {i}𝑷 _ {i} = 𝑷 _ {i}𝑴 _ {i} = 𝟎$, and $𝑴 _ {i} + 𝑷 _ {i} = 𝑰 _ {i}$, writing $\boldsymbol{\Omega} _ {i} = 𝑰 _ {i} + \frac{T _ {i}\sigma _ {u}^{2}}{\sigma _ {\varepsilon}^{2}}𝑷 _ {i} = (𝑴 _ {i} + 𝑷 _ {i}) + (\rho _ {i}^{-2} - 1)𝑷 _ {i} = 𝑴 _ {i} + \rho _ {i}^{-2}𝑷 _ {i}$ expresses $\boldsymbol{\Omega} _ {i}$ as its exact spectral decomposition with eigenvalues ${1}$ (on $\mathop{\mathrm{col}}\nolimits(𝑴 _ {i})$, multiplicity $T _ {i} - 1$) and $\rho _ {i}^{-2} \gt 0$ (on $\mathop{\mathrm{col}}\nolimits(𝑷 _ {i})$, multiplicity ${1}$), giving $\det(\boldsymbol{\Omega} _ {i}) = \rho _ {i}^{-2} \gt 0$. For any $c, d \in ℝ$, $(𝑴 _ {i} + c𝑷 _ {i})(𝑴 _ {i} + d𝑷 _ {i}) = 𝑴 _ {i}^{2} + d𝑴 _ {i}𝑷 _ {i} + c𝑷 _ {i}𝑴 _ {i} + c d𝑷 _ {i}^{2} = 𝑴 _ {i} + c d𝑷 _ {i}$ immediately verifies both $(𝑴 _ {i} + \rho _ {i}^{-2}𝑷 _ {i})(𝑴 _ {i} + \rho _ {i}^{2}𝑷 _ {i}) = 𝑴 _ {i} + 𝑷 _ {i} = 𝑰 _ {i}$ (so $\boldsymbol{\Omega} _ {i}^{-1} = 𝑴 _ {i} + \rho _ {i}^{2}𝑷 _ {i}$) and $(𝑴 _ {i} + \rho _ {i}𝑷 _ {i})^{2} = 𝑴 _ {i} + \rho _ {i}^{2}𝑷 _ {i} = \boldsymbol{\Omega} _ {i}^{-1}$; since $𝑴 _ {i} + \rho _ {i}𝑷 _ {i}$ is symmetric with strictly positive eigenvalues ${1}$ and $\rho _ {i} \gt 0$, it is the *unique* symmetric positive definite square root $\boldsymbol{\Omega} _ {i}^{-1/2} = 𝑴 _ {i} + \rho _ {i}𝑷 _ {i} = 𝑰 _ {i} - \lambda _ {i}𝑷 _ {i}$ where $\lambda _ {i} := 1 - \rho _ {i} \in [0, 1)$ is the quasi-demeaning weight (Horn and Johnson (2012, Theorem 7.2.6)). Finally, $\widetilde{𝑿} _ {i}^{\prime}\widetilde{𝑿} _ {i} = 𝑿 _ {i}^{\prime}(\boldsymbol{\Omega} _ {i}^{-1/2})^{\prime}\boldsymbol{\Omega} _ {i}^{-1/2}𝑿 _ {i} = 𝑿 _ {i}^{\prime}\boldsymbol{\Omega} _ {i}^{-1}𝑿 _ {i} = \dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} + T _ {i}\rho _ {i}^{2}\bar{X} _ {i}\bar{X} _ {i}^{\prime}$ and $\widetilde{𝑿} _ {i}^{\prime}\widetilde{𝒀} _ {i} = 𝑿 _ {i}^{\prime}\boldsymbol{\Omega} _ {i}^{-1}𝒀 _ {i}$ establish (17.45) whenever $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$.

**Note.** Derived in the intervening paragraph from the idempotency and orthogonality of $𝑴 _ i$ and $𝑷 _ i$. Section 17.15 Feasible GLS. Source passage: Ch_17/Ch_17.md, lines 834-840, 860-866; proof lines 842-858; manuscript p. 619.

**Note (references).** (1) Baltagi, B. H. (2023). "The two-way Mundlak estimator." Econometric Reviews, 42(2), 240–246. · [DOI 10.1080/07474938.2023.2178139](https://doi.org/10.1080/07474938.2023.2178139) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/Within.lean#L134-L172). Also: [`result_17_15_partial_within_transformation_random_gls`](../../../lean/Hansen_METRICS/Ch17/Within.lean#L174-L222)

---

### Definition (17.15 feasible random effects GLS estimator)

**Depends on:** Definition (17.6 random effects GLS estimator and cluster-robust variance estimator), Definition (17.12 classical and cluster-robust covariance estimators for fixed effects), Definition (17.14 between estimator and individual-effect variance estimator)

**Statement.**
The transformation as written depends on $\rho _ {i}$ which is unknown. It can be replaced by the estimator

$$
    \widehat{\rho} _ {i}=\frac{\widehat{\sigma} _ {\varepsilon}}{\sqrt{\widehat{\sigma} _ {\varepsilon}^{2}+T _ {i} \widehat{\sigma} _ {u}^{2}}} \qquad (17.48)
$$

where the estimators $\widehat{\sigma} _ {\varepsilon}^{2}$ and $\widehat{\sigma} _ {u}^{2}$ are given in (17.37) and (17.44). We obtain the feasible transformations

$$
    \widetilde{𝒀} _ {i}=𝒀 _ {i}-\left(1-\widehat{\rho} _ {i}\right) 𝟏 _ {i} \bar{Y} _ {i} \qquad (17.49)
$$

and

$$
    \widetilde{𝑿} _ {i}=𝑿 _ {i}-\left(1-\widehat{\rho} _ {i}\right) 𝟏 _ {i} \bar{X} _ {i}^{\prime} . \qquad (17.50)
$$

The feasible random effects estimator is (17.45) using (17.49) and (17.50).

**Referenced equations:**

$$
    \widehat{\sigma} _ {\varepsilon}^{2}=\frac{1}{n-N-k} \sum _ {i=1}^{n} \sum _ {t \in S _ {i}} \widehat{\varepsilon} _ {i t}^{2}=\frac{1}{n-N-k} \sum _ {i=1}^{n} \widehat{\boldsymbol{\varepsilon}} _ {i}^{\prime} \widehat{\boldsymbol{\varepsilon}} _ {i} . \qquad (17.37)
$$

$$
    \widehat{\sigma} _ {u}^{2}=\max \left[0, \widehat{\sigma} _ {b}^{2}-\frac{\widehat{\sigma} _ {\varepsilon}^{2}}{\bar{T}}\right] . \qquad (17.44)
$$

$$
    \widehat{\beta} _ {\mathrm{re}}=\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} \mkern0mu \Omega _ {i}^{-1} 𝑿 _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} \mkern0mu \Omega _ {i}^{-1} 𝒀 _ {i}\right)=\left(\sum _ {i=1}^{N} \mkern0mu \widetilde{𝑿} _ {i}^{\prime} \widetilde{𝑿} _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu \widetilde{𝑿} _ {i}^{\prime} \widetilde{𝒀} _ {i}\right) \qquad (17.45)
$$

**Note (addendum).** Mathematical completion: Well-posedness of (17.48)–(17.50) and (17.45) in finite samples requires $\widehat{\sigma} _ {\varepsilon}^{2} \gt 0$ (a.s. under continuous idiosyncratic errors when $n - N - k \gt 0$), $\widehat{\sigma} _ {u}^{2} \ge 0$ (guaranteed by the truncation at ${0}$ in (17.44)), and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ (since $\widehat{\rho} _ {i} \in (0, 1]$ ensures $\sum _ {i=1}^{N}\widetilde{𝑿} _ {i}^{\prime}\widetilde{𝑿} _ {i} = \sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} + \sum _ {i=1}^{N} T _ {i}\widehat{\rho} _ {i}^{2}\bar{X} _ {i}\bar{X} _ {i}^{\prime} \gt 𝟎$ whenever $𝑿^{\prime}𝑿 \gt 𝟎$). Note that in a balanced panel with $\sum _ {i=1}^{N}\bar{X} _ {i}\bar{X} _ {i}^{\prime} \gt 𝟎$ and $\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} \gt 𝟎$, (17.45) admits the exact Maddala–Mundlak matrix-weighted average representation $\widehat{\beta} _ {\mathrm{re}} = (𝑰 _ {k} - \widehat{\boldsymbol{\Lambda}})\widehat{\beta} _ {\mathrm{fe}} + \widehat{\boldsymbol{\Lambda}}\widehat{\beta} _ {\mathrm{be}}$ where $\widehat{\boldsymbol{\Lambda}} := (\dot{𝑿}^{\prime}\dot{𝑿} + T\widehat{\rho}^{2}\sum _ {i=1}^{N}\bar{X} _ {i}\bar{X} _ {i}^{\prime})^{-1}(T\widehat{\rho}^{2}\sum _ {i=1}^{N}\bar{X} _ {i}\bar{X} _ {i}^{\prime})$ (Maddala (1971); Mundlak (1978, Eq. 3.5)). Under `Assumption 17.1` with i.i.d. individuals ($T _ {i} \le T$ fixed as $N \to \infty$), $𝔼[𝑿 _ {i}^{\prime}\boldsymbol{\Omega} _ {i}^{-1}𝑿 _ {i}] \gt 𝟎$, and finite fourth moments $𝔼[\Vert X _ {it}\Vert^{4} + \varepsilon _ {it}^{4} + u _ {i}^{4}] \lt \infty$, consistency $(\widehat{\sigma} _ {\varepsilon}^{2}, \widehat{\sigma} _ {u}^{2}) \xrightarrow{p} (\sigma _ {\varepsilon}^{2}, \sigma _ {u}^{2})$ implies $\max _ {1 \le i \le N}\vert\widehat{\rho} _ {i}^{2} - \rho _ {i}^{2}\vert \xrightarrow{p} 0$, whence $\frac{1}{N}\sum _ {i=1}^{N}\widetilde{𝑿} _ {i}^{\prime}\widetilde{𝑿} _ {i} - \frac{1}{N}\sum _ {i=1}^{N}𝑿 _ {i}^{\prime}\boldsymbol{\Omega} _ {i}^{-1}𝑿 _ {i} = \frac{1}{N}\sum _ {i=1}^{N} T _ {i}(\widehat{\rho} _ {i}^{2} - \rho _ {i}^{2})\bar{X} _ {i}\bar{X} _ {i}^{\prime} \xrightarrow{p} 𝟎$ and $\frac{1}{\sqrt{N}}\sum _ {i=1}^{N}(\widetilde{𝑿} _ {i}^{\prime}\widetilde{𝒆} _ {i} - 𝑿 _ {i}^{\prime}\boldsymbol{\Omega} _ {i}^{-1}𝒆 _ {i}) = \sum _ {r=1}^{T} r(\widehat{\rho} _ {(r)}^{2} - \rho _ {(r)}^{2})\bigl(\frac{1}{\sqrt{N}}\sum _ {i: T _ {i}=r}\bar{X} _ {i}(u _ {i} + \bar{\varepsilon} _ {i})\bigr) = o _ {p}(1) \cdot O _ {p}(1) = o _ {p}(1)$ (even at the boundary $\sigma _ {u}^{2} = 0$!), proving $\sqrt{N}(\widehat{\beta} _ {\mathrm{re}} - \widehat{\beta} _ {\mathrm{gls}}) \xrightarrow{p} 𝟎$ and $\sqrt{N}(\widehat{\beta} _ {\mathrm{re}} - \beta) \xrightarrow{d} \mathrm{N}(𝟎, \sigma _ {\varepsilon}^{2}(𝔼[𝑿 _ {i}^{\prime}\boldsymbol{\Omega} _ {i}^{-1}𝑿 _ {i}])^{-1})$ (Swamy and Arora (1972)).

**Note.** Section 17.15 Feasible GLS. Source passage: Ch_17/Ch_17.md, lines 868-886; manuscript p. 619.

**Note (references).** (1) Maddala, G. S. (1971): “The use of variance components models in pooling cross section and time series data,” *Econometrica*, 39, 341-358. · [DOI 10.2307/1913349](https://doi.org/10.2307/1913349) (2) Mundlak, Y. (1978). "On the Pooling of Time Series and Cross Section Data." Econometrica, 46(1), 69–85. · [DOI 10.2307/1913646](https://doi.org/10.2307/1913646) (3) Swamy, P. A. V. B. and S. S. Arora (1972): “The exact finite sample properties of the estimators of coefficients in the error components regression models,” *Econometrica*, 40, 261-275. · [DOI 10.2307/1909405](https://doi.org/10.2307/1909405)

---

### Definition (17.16 intercept estimator in fixed effects regression)

**Depends on:** Definition (17.9 fixed effects estimator)

**Statement.**
The fixed effect estimator does not apply to any regressor which is time-invariant for all individuals. This includes an intercept. Yet some authors and packages (e.g. Amemiya (1971) and xtreg in Stata) report an intercept. To see how to construct an estimator of an intercept take the components regression equation adding an explicit intercept

$$
    Y _ {i t}=\alpha+X _ {i t}^{\prime} \beta+u _ {i}+\varepsilon _ {i t} .
$$

We have already discussed estimation of $\beta$ by $\widehat{\beta} _ {\mathrm{fe}}$. Replacing $\beta$ in this equation with $\widehat{\beta} _ {\mathrm{fe}}$ and then estimating $\alpha$ by least squares, we obtain

$$
    \widehat{\alpha} _ {\mathrm{fe}}=\bar{Y}-\bar{X}^{\prime} \widehat{\beta} _ {\mathrm{fe}}
$$

where $\bar{Y}$ and $\bar{X}$ are averages from the full sample. This is the estimator reported by xtreg.

**Note (addendum).** Mathematical completion: In $Y _ {it} = \alpha + X _ {it}^{\prime}\beta + u _ {i} + \varepsilon _ {it}$, the parameter tuple $(\alpha, u _ {1}, \dots, u _ {N})$ has one additive collinearity $(\alpha + c, u _ {1} - c, \dots, u _ {N} - c)$, so $\alpha$ is not identified without a location normalization on $u _ {i}$. Minimizing $\sum _ {i=1}^{N}\sum _ {t \in S _ {i}}(Y _ {it} - \alpha - X _ {it}^{\prime}\widehat{\beta} _ {\mathrm{fe}})^{2}$ over $\alpha \in ℝ$ yields $\widehat{\alpha} _ {\mathrm{fe}} = \bar{Y} - \bar{X}^{\prime}\widehat{\beta} _ {\mathrm{fe}}$ where $\bar{Y} = n^{-1}\sum _ {i=1}^{N}\sum _ {t \in S _ {i}} Y _ {it} = n^{-1}\sum _ {i=1}^{N} T _ {i}\bar{Y} _ {i}$ and $\bar{X} = n^{-1}\sum _ {i=1}^{N} T _ {i}\bar{X} _ {i}$ are *observation-weighted* full-sample means; correspondingly, the centered fixed-effect estimates (17.52) $\widehat{u} _ {i} = \bar{Y} _ {i} - \bar{X} _ {i}^{\prime}\widehat{\beta} _ {\mathrm{fe}} - \widehat{\alpha} _ {\mathrm{fe}}$ satisfy the exact sample constraint $\sum _ {i=1}^{N} T _ {i}\widehat{u} _ {i} = 0$ (which coincides with $N^{-1}\sum _ {i=1}^{N}\widehat{u} _ {i} = 0$ in balanced panels). Asymptotically as $N \to \infty$ under `Assumption 17.3` with $𝔼[\vert u _ {i}\vert] \lt \infty$, $\widehat{\alpha} _ {\mathrm{fe}} \xrightarrow{p} \alpha + 𝔼[T _ {i}u _ {i}]/𝔼[T _ {i}]$, so $\widehat{\alpha} _ {\mathrm{fe}}$ is consistent for $\alpha$ under the population normalization $𝔼[T _ {i}u _ {i}] = 0$ ($𝔼[u _ {i}] = 0$ when $T _ {i} \equiv T$ or $T _ {i} {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} u _ {i}$).

**Note.** Section 17.16 Intercept in Fixed Effects Regression. Source passage: Ch_17/Ch_17.md, lines 896-908; manuscript p. 620.

**Note (references).** (1) Amemiya, Takeshi (1971): “The estimation of the variances in a variance-components model,” *International Economic Review*, 12, 1-13. · [DOI 10.2307/2525492](https://doi.org/10.2307/2525492)

---

[Previous part](part_03.md) · [Next part](part_05.md)
