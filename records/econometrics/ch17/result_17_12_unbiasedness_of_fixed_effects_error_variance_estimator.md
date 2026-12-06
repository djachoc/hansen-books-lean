[Econometrics: records](../README.md) / [`ch17`](README.md)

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
