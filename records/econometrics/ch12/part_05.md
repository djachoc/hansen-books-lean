[Econometrics: records](../README.md) / [`ch12`](../ch12.md) / part 5 of 14

### Result (12.18 invalidity of second-stage OLS residuals and standard errors in 2SLS)

**Depends on:** Definition (12.12 projection-matrix and fitted-value representations of 2SLS), Definition (12.18 homoskedastic and heteroskedasticity-robust 2SLS covariance matrix estimators)

**Regime.** deterministic sample algebra comparing second-stage OLS regression (12.41) on X_hat to structural residuals

**Delivers.** residual discrepancy v_hat_i = e_hat_i + u_hat_i' beta_hat_2sls != e_hat_i showing naive second-stage OLS standard errors are inconsistent

**Statement.**
It is important that the covariance matrix be constructed using the correct residual formula $\widehat{e} _ {i}=Y _ {i}-$ $X _ {i}^{\prime} \widehat{\beta} _ {2 \text { sls }}$. This is different than what would be obtained if the "two-stage" computation method were used. To see this let's walk through the two-stage method. First, we estimate the reduced form $X _ {i}=\widehat{\Gamma}^{\prime} Z _ {i}+\widehat{u} _ {i}$ to obtain the predicted values $\widehat{X} _ {i}=\widehat{\Gamma}^{\prime} Z _ {i}$. Second, we regress $Y$ on $\widehat{X}$ to obtain the 2SLS estimator $\widehat{\beta} _ {2 \text { sls }}$. This latter regression takes the form

$$
    Y _ {i}=\widehat{X} _ {i}^{\prime} \widehat{\beta} _ {2 \text { sls }}+\widehat{v} _ {i} \qquad (12.41)
$$

**Proof.**
where $\widehat{v} _ {i}$ are least squares residuals. The covariance matrix (and standard errors) reported by this regression are constructed using the residual $\widehat{v} _ {i}$. For example, the homoskedastic formula is

$$
    \begin{aligned}
    \widehat{𝑽} _ {\beta} & =\left(\frac{1}{n} \widehat{𝑿}^{\prime} \widehat{𝑿}\right)^{-1} \widehat{\sigma} _ {v}^{2}=\left(\widehat{𝑸} _ {X Z} \widehat{𝑸} _ {Z Z}^{-1} \widehat{𝑸} _ {Z X}\right)^{-1} \widehat{\sigma} _ {v}^{2} \cr
    \widehat{\sigma} _ {v}^{2} & =\frac{1}{n} \sum _ {i=1}^{n} \widehat{v} _ {i}^{2}
    \end{aligned}
$$

which is proportional to the variance estimator $\widehat{\sigma} _ {v}^{2}$ rather than $\widehat{\sigma}^{2}$. This is important because the residual $\widehat{v}$ differs from $\widehat{e}$. We can see this because the regression (12.41) uses the regressor $\widehat{X}$ rather than $X$. Indeed, we calculate that

$$
    \widehat{v} _ {i}=Y _ {i}-X _ {i}^{\prime} \widehat{\beta} _ {2 \mathrm{sls}}+\left(X _ {i}-\widehat{X} _ {i}\right)^{\prime} \widehat{\beta} _ {2 \mathrm{sls}}=\widehat{e} _ {i}+\widehat{u} _ {i}^{\prime} \widehat{\beta} _ {2 \mathrm{sls}} \neq \widehat{e} _ {i} .
$$

This means that standard errors reported by the regression (12.41) will be incorrect.

**Note (addendum).** Mathematical completion: Under `Assumption 12.1`, we derive the exact probability limit of the naive second-stage OLS error-variance estimator $\widehat{\sigma} _ {v}^{2} = n^{-1}\sum _ {i=1}^{n}\widehat{v} _ {i}^{2}$ (and naive robust middle matrix) to quantify the exact asymptotic inconsistency of second-stage OLS standard errors: Write the full $k$-dimensional reduced form as $X _ {i} = \bar{\Gamma}^{\prime}Z _ {i} + u _ {i}$ where $\bar{\Gamma} = 𝑸 _ {ZZ}^{-1}𝑸 _ {ZX}$ and $u _ {i} = (0 _ {k _ {1}}^{\prime}, u _ {2i}^{\prime})^{\prime}$ satisfies $𝔼[Z _ {i}u _ {i}^{\prime}] = 0$. Since $\widehat{X} _ {i} = \widehat{\Gamma}^{\prime}Z _ {i}$ with $\widehat{\Gamma} := (𝒁^{\prime}𝒁)^{-1}(𝒁^{\prime}𝑿) \xrightarrow{p} \bar{\Gamma}$ and $\widehat{\beta} _ {2\mathrm{sls}} \xrightarrow{p} \beta$ (`Theorem 12.1`), the second-stage OLS residual satisfies $\widehat{v} _ {i} = Y _ {1i} - \widehat{X} _ {i}^{\prime}\widehat{\beta} _ {2\mathrm{sls}} = (e _ {i} + u _ {i}^{\prime}\beta) - Z _ {i}^{\prime}(\widehat{\Gamma}\widehat{\beta} _ {2\mathrm{sls}} - \bar{\Gamma}\beta) = u _ {1i} - Z _ {i}^{\prime}\delta _ {n}$, where $u _ {1i} := e _ {i} + u _ {2i}^{\prime}\beta _ {2} = Y _ {1i} - Z _ {i}^{\prime}\lambda$ is the *reduced-form error for* $Y _ {1}$ from (12.15) and $\delta _ {n} := \widehat{\Gamma}\widehat{\beta} _ {2\mathrm{sls}} - \bar{\Gamma}\beta \xrightarrow{p} 0$! By the exact same WLLN remainder bound as in `Theorem 12.3` (using only second moments $𝔼[Y _ {1}^{2}], 𝔼\Vert X\Vert^{2}, 𝔼\Vert Z\Vert^{2} \lt \infty$), $\widehat{\sigma} _ {v}^{2} = n^{-1}\sum _ {i=1}^{n}u _ {1i}^{2} + o _ {p}(1) \xrightarrow{p} \sigma _ {v}^{2} := 𝔼[(e + u _ {2}^{\prime}\beta _ {2})^{2}] = \sigma _ {e}^{2} + 2\beta _ {2}^{\prime}𝔼[u _ {2}e] + \beta _ {2}^{\prime}𝔼[u _ {2}u _ {2}^{\prime}]\beta _ {2}$, where $\sigma _ {e}^{2} := 𝔼[e^{2}]$! Consequently, $\sigma _ {v}^{2} = \sigma _ {e}^{2}$ holds if and only if $\beta _ {2}^{\prime}(2𝔼[u _ {2}e] + 𝔼[u _ {2}u _ {2}^{\prime}]\beta _ {2}) = 0$: remarkably, even when $X _ {2}$ is completely *exogenous* ($𝔼[u _ {2}e] = 0$), $\sigma _ {v}^{2} = \sigma _ {e}^{2} + \beta _ {2}^{\prime}\Sigma _ {22}\beta _ {2} \gt \sigma _ {e}^{2}$ strictly *overestimates* $\sigma _ {e}^{2}$ whenever $\beta _ {2} \neq 0$ and $\Sigma _ {22} := 𝔼[u _ {2}u _ {2}^{\prime}] \gt 0$, whereas under negative endogeneity $2\beta _ {2}^{\prime}𝔼[u _ {2}e] \lt -\beta _ {2}^{\prime}\Sigma _ {22}\beta _ {2}$ it strictly *underestimates* $\sigma _ {e}^{2}$! Likewise, under `Assumption 12.2`, naive Eicker–Huber–White standard errors from (12.41) replace $\widehat{\Omega}$ with $n^{-1}\sum _ {i=1}^{n}Z _ {i}Z _ {i}^{\prime}\widehat{v} _ {i}^{2} \xrightarrow{p} 𝔼[ZZ^{\prime}(e + u _ {2}^{\prime}\beta _ {2})^{2}] \neq \Omega$ and are equally inconsistent whenever $\beta _ {2} \neq 0$.

**Note.** The algebraic comparison of $\widehat{v} _ i$ and $\widehat{e} _ i$ immediately follows (12.41). Section 12.18 Covariance Matrix Estimation. Source passage: Ch_12/Ch_12.md, lines 1160-1164; proof lines 1166-1181; manuscript p. 356.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/TwoSLSAndAsymptotics.lean#L3921-L4143)

---

### Result (12.19 asymptotic equivalence of LIML and 2SLS)

**Depends on:** Definition (12.12 projection-matrix and fitted-value representations of 2SLS), Definition (12.13 limited information maximum likelihood estimator), Result (12.13 k-class representation of the LIML estimator), Assumption 12.2, Theorem 12.2

**Regime.** i.i.d. strong-instrument asymptotics; same regularity conditions as 2SLS; inherited: Assumption 12.2

**Delivers.** n * mu_hat = O_p(1) and sqrt(n)(beta_hat_liml - beta) = sqrt(n)(beta_hat_2sls - beta) + o_p(1)

**Statement.**
In this section we show that the LIML estimator is asymptotically equivalent to the 2SLS estimator. We recommend, however, a different covariance matrix estimator based on the IV representation.

**Referenced equations:**

$$
    \begin{aligned}
    \vec{Y} & =\left[\begin{array}{cc}
    \lambda _ {1}^{\prime} & \lambda _ {2} \cr
    \Gamma _ {12}^{\prime} & \Gamma _ {22}^{\prime}
    \end{array}\right]\binom{Z _ {1}}{Z _ {2}}+u \cr
    & =\Pi _ {1}^{\prime} Z _ {1}+\Pi _ {2}^{\prime} Z _ {2}+u \qquad (12.33)
    \end{aligned}
$$

$$
    \begin{aligned}
    & \lambda _ {2}=\Gamma _ {22} \beta _ {2}  \qquad (12.15)\cr
    & u _ {1}=u _ {2}^{\prime} \beta _ {2}+e .
    \end{aligned}
$$

**Proof.**
We start by deriving the asymptotic distribution. Recall that the LIML estimator has several representations including

$$
    \widehat{\beta} _ {\mathrm{liml}}=\left(𝑿^{\prime}\left(𝑰 _ {n}-\widehat{\kappa} 𝑴 _ {𝒁}\right) 𝑿\right)^{-1}\left(𝑿^{\prime}\left(𝑰 _ {n}-\widehat{\kappa} 𝑴 _ {𝒁}\right) 𝒀 _ {1}\right)
$$

where

$$
    \widehat{\kappa}=\min _ {\gamma} \frac{\gamma^{\prime} \overrightarrow{𝒀}^{\prime} 𝑴 _ {1} \overrightarrow{𝒀} \gamma}{\gamma^{\prime} \overrightarrow{𝒀}^{\prime} 𝑴 _ {𝒁} \overrightarrow{𝒀} \gamma}
$$

and $\gamma=\left(1,-\beta _ {2}^{\prime}\right)^{\prime}$. For the distribution theory it is useful to rewrite the slope coefficient as

$$
    \widehat{\beta} _ {\mathrm{liml}}=\left(𝑿^{\prime} 𝑷 _ {𝒁} 𝑿-\widehat{\mu} 𝑿^{\prime} 𝑴 _ {𝒁} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝑷 _ {𝒁} 𝒀 _ {1}-\widehat{\mu} 𝑿^{\prime} 𝑴 _ {𝒁} 𝒀 _ {1}\right)
$$

where

$$
    \widehat{\mu}=\widehat{\kappa}-1=\min _ {\gamma} \frac{\gamma^{\prime} \overrightarrow{𝒀}^{\prime} 𝑴 _ {1} 𝒁 _ {2}\left(𝒁 _ {2}^{\prime} 𝑴 _ {1} 𝒁 _ {2}\right)^{-1} 𝒁 _ {2}^{\prime} 𝑴 _ {1} \overrightarrow{𝒀} \gamma}{\gamma^{\prime} \overrightarrow{𝒀}^{\prime} 𝑴 _ {𝒁} \overrightarrow{𝒀} \gamma} .
$$

This second equality holds because the span of $𝒁=\left[𝒁 _ {1}, 𝒁 _ {2}\right]$ equals the span of $\left[𝒁 _ {1}, 𝑴 _ {1} 𝒁 _ {2}\right]$. This implies

$$
    𝑷 _ {𝒁}=𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime}=𝒁 _ {1}\left(𝒁 _ {1}^{\prime} 𝒁 _ {1}\right)^{-1} 𝒁 _ {1}^{\prime}+𝑴 _ {1} 𝒁 _ {2}\left(𝒁 _ {2}^{\prime} 𝑴 _ {1} 𝒁 _ {2}\right)^{-1} 𝒁 _ {2}^{\prime} 𝑴 _ {1} .
$$

We now show that $n \widehat{\mu}=O _ {p}(1)$. The reduced form (12.33) implies that

$$
    𝒀=𝒁 _ {1} \Pi _ {1}+𝒁 _ {2} \Pi _ {2}+𝒆 .
$$

It will be important to note that

$$
    \Pi _ {2}=\left[\lambda _ {2}, \Gamma _ {22}\right]=\left[\Gamma _ {22} \beta _ {2}, \Gamma _ {22}\right]
$$

using (12.15). It follows that $\Pi _ {2} \gamma=0$. Note $𝑼 \gamma=𝒆$. Then $𝑴 _ {𝒁} 𝒀 \gamma=𝑴 _ {𝒁} 𝒆$ and $𝑴 _ {1} 𝒀 \gamma=𝑴 _ {1} 𝒆$. Hence

$$
    \begin{aligned}
    n \widehat{\mu} & =\min _ {\gamma} \frac{\gamma^{\prime} \overrightarrow{𝒀}^{\prime} 𝑴 _ {1} 𝒁 _ {2}\left(𝒁 _ {2}^{\prime} 𝑴 _ {1} 𝒁 _ {2}\right)^{-1} 𝒁 _ {2}^{\prime} 𝑴 _ {1} \overrightarrow{𝒀} \gamma}{\gamma^{\prime} \frac{1}{n} \overrightarrow{𝒀}^{\prime} 𝑴 _ {𝒁} \overrightarrow{𝒀} \gamma} \cr
    & \leq \frac{\left(\frac{1}{\sqrt{n}} 𝒆^{\prime} 𝑴 _ {1} 𝒁 _ {2}\right)\left(\frac{1}{n} 𝒁 _ {2}^{\prime} 𝑴 _ {1} 𝒁 _ {2}\right)^{-1}\left(\frac{1}{\sqrt{n}} 𝒁 _ {2}^{\prime} 𝑴 _ {1} 𝒆\right)}{\frac{1}{n} 𝒆^{\prime} 𝑴 _ {𝒁} 𝒆} \cr
    & =O _ {p}(1) .
    \end{aligned}
$$

It follows that

$$
    \begin{aligned}
    \sqrt{n}\left(\widehat{\beta} _ {\mathrm{liml}}-\beta\right) & =\left(\frac{1}{n} 𝑿^{\prime} 𝑷 _ {𝒁} 𝑿-\widehat{\mu} \frac{1}{n} 𝑿^{\prime} 𝑴 _ {𝒁} 𝑿\right)^{-1}\left(\frac{1}{\sqrt{n}} 𝑿^{\prime} 𝑷 _ {𝒁} 𝒆-\sqrt{n} \widehat{\mu} \frac{1}{n} 𝑿^{\prime} 𝑴 _ {𝒁} 𝒆\right) \cr
    & =\left(\frac{1}{n} 𝑿^{\prime} 𝑷 _ {𝒁} 𝑿-o _ {p}(1)\right)^{-1}\left(\frac{1}{\sqrt{n}} 𝑿^{\prime} 𝑷 _ {𝒁} 𝒆-o _ {p}(1)\right) \cr
    & =\sqrt{n}\left(\widehat{\beta} _ {2 \mathrm{sls}}-\beta\right)+o _ {p}(1)
    \end{aligned}
$$

which means that LIML and 2SLS have the same asymptotic distribution. This holds under the same assumptions as for 2SLS.

**Note (printed slip).** In the proof, the matrix reduced-form display prints $𝒀 = 𝒁 _ 1 \Pi _ 1 + 𝒁 _ 2 \Pi _ 2 + 𝒆$, writing the structural error $𝒆$ in place of the reduced-form error matrix $𝑼$ (and omitting the arrow on $\overrightarrow{𝒀}$, as used two sentences later in $𝑼\gamma = 𝒆$).

**Note (addendum).** Mathematical completion: Under `Assumption 12.2` (with *no* normality assumption required on the errors $(e, u _ {2})$!), every step of the asymptotic equivalence $\sqrt{n}(\widehat{\beta} _ {\mathrm{liml}} - \widehat{\beta} _ {2\mathrm{sls}}) \xrightarrow{p} 0$ admits a complete `Mathlib` proof: (1) *Orthogonal projection decomposition and* $\widehat{\mu} \ge 0$: On the w.p.a.-1 event $𝒁^{\prime}𝒁 \gt 0$, Schur-complement inversion (`Result (A.6 partitioned matrix inverse)`) implies $𝒁 _ {1}^{\prime}𝒁 _ {1} \gt 0$, $𝒁 _ {2}^{\prime}𝑴 _ {1}𝒁 _ {2} \gt 0$, and $𝑴 _ {1} - 𝑴 _ {𝒁} = 𝑷 _ {𝒁} - 𝑷 _ {1} = 𝑴 _ {1}𝒁 _ {2}(𝒁 _ {2}^{\prime}𝑴 _ {1}𝒁 _ {2})^{-1}𝒁 _ {2}^{\prime}𝑴 _ {1} \ge 0$, confirming the exact Rayleigh-quotient formula for $\widehat{\mu} = \widehat{\kappa} - 1 \ge 0$. (2) *Proof that* $n\widehat{\mu} = O _ {p}(1)$: Evaluating the Rayleigh quotient at the true vector $\gamma _ {0} := (1, -\beta _ {2}^{\prime})^{\prime} \neq 0$ (where $\overrightarrow{𝒀}\gamma _ {0} = 𝒀 _ {1} - 𝒀 _ {2}\beta _ {2} = 𝒁 _ {1}\beta _ {1} + 𝒆$, so $𝑴 _ {1}\overrightarrow{𝒀}\gamma _ {0} = 𝑴 _ {1}𝒆$ and $𝑴 _ {𝒁}\overrightarrow{𝒀}\gamma _ {0} = 𝑴 _ {𝒁}𝒆$) bounds $0 \le n\widehat{\mu} \le \frac{(n^{-1/2}𝒆^{\prime}𝑴 _ {1}𝒁 _ {2})(n^{-1}𝒁 _ {2}^{\prime}𝑴 _ {1}𝒁 _ {2})^{-1}(n^{-1/2}𝒁 _ {2}^{\prime}𝑴 _ {1}𝒆)}{n^{-1}𝒆^{\prime}𝑴 _ {𝒁}𝒆}$. Here $n^{-1}𝒁 _ {2}^{\prime}𝑴 _ {1}𝒁 _ {2} = \widehat{𝑸} _ {Z _ {2}Z _ {2}} - \widehat{𝑸} _ {Z _ {2}Z _ {1}}\widehat{𝑸} _ {Z _ {1}Z _ {1}}^{-1}\widehat{𝑸} _ {Z _ {1}Z _ {2}} \xrightarrow{p} 𝑸 _ {\widetilde{Z} _ {2}\widetilde{Z} _ {2}} \gt 0$ (`Theorem 6.1`, `Theorem 6.6`), $n^{-1/2}𝒁 _ {2}^{\prime}𝑴 _ {1}𝒆 = n^{-1/2}𝒁 _ {2}^{\prime}𝒆 - \widehat{𝑸} _ {Z _ {2}Z _ {1}}\widehat{𝑸} _ {Z _ {1}Z _ {1}}^{-1}(n^{-1/2}𝒁 _ {1}^{\prime}𝒆) = O _ {p}(1)$ by the CLT (`Theorem 6.3`), and $n^{-1}𝒆^{\prime}𝑴 _ {𝒁}𝒆 = n^{-1}𝒆^{\prime}𝒆 - (n^{-1}𝒆^{\prime}𝒁)\widehat{𝑸} _ {ZZ}^{-1}(n^{-1}𝒁^{\prime}𝒆) \xrightarrow{p} 𝔼[e^{2}] - 0 = \sigma _ {e}^{2} \gt 0$, where strict positivity $\sigma _ {e}^{2} \gt 0$ is guaranteed by part 4 of `Assumption 12.2` ($\Omega = 𝔼[ZZ^{\prime}e^{2}] \gt 0 \implies ℙ(e \neq 0) \gt 0 \implies 𝔼[e^{2}] \gt 0$)! Hence $n\widehat{\mu} = O _ {p}(1)$, so $\widehat{\mu} = O _ {p}(n^{-1}) = o _ {p}(1)$ and $\sqrt{n}\widehat{\mu} = O _ {p}(n^{-1/2}) = o _ {p}(1)$ (indeed, under conditional homoskedasticity $𝔼[e^{2} \mid Z] = \sigma _ {e}^{2}$, $n\widehat{\mu} \xrightarrow{d} \chi^{2} _ {\ell _ {2} - k _ {2}}$, the Anderson and Rubin (1950, Theorem 4) likelihood-ratio overidentification limit). (3) *k-class expansion and w.p.a.-1 existence*: By WLLN (`Theorem 6.1`), $n^{-1}𝑿^{\prime}𝑴 _ {𝒁}𝑿 = n^{-1}𝑿^{\prime}𝑿 - \widehat{𝑸} _ {XZ}\widehat{𝑸} _ {ZZ}^{-1}\widehat{𝑸} _ {ZX} \xrightarrow{p} 𝔼[XX^{\prime}] - 𝑸 _ {XZ}𝑸 _ {ZZ}^{-1}𝑸 _ {ZX} = O _ {p}(1)$ and $n^{-1}𝑿^{\prime}𝑴 _ {𝒁}𝒆 = n^{-1}𝑿^{\prime}𝒆 - \widehat{𝑸} _ {XZ}\widehat{𝑸} _ {ZZ}^{-1}(n^{-1}𝒁^{\prime}𝒆) \xrightarrow{p} 𝔼[Xe] = O _ {p}(1)$. Thus $n^{-1}𝑿^{\prime}(𝑷 _ {𝒁} - \widehat{\mu}𝑴 _ {𝒁})𝑿 = \widehat{𝑸} _ {XZ}\widehat{𝑸} _ {ZZ}^{-1}\widehat{𝑸} _ {ZX} - O _ {p}(n^{-1}) \xrightarrow{p} 𝑸 _ {XZ}𝑸 _ {ZZ}^{-1}𝑸 _ {ZX} \gt 0$ (ensuring w.p.a.-1 invertibility of the LIML denominator in (12.37) whenever $\Sigma _ {22} \gt 0$ or directly from $n^{-1}𝑿^{\prime}(𝑰 _ {n} - \widehat{\kappa}𝑴 _ {𝒁})𝑿 \gt 0$ w.p.a. 1!) and $\sqrt{n}\widehat{\mu}(n^{-1}𝑿^{\prime}𝑴 _ {𝒁}𝒆) = O _ {p}(n^{-1/2}) = o _ {p}(1)$. More generally, *every* k-class estimator with $\sqrt{n}(\kappa _ {n} - 1) \xrightarrow{p} 0$ (including Fuller's estimator in `Definition (12.22 Fuller modified LIML estimator)` with $K = \widehat{\kappa} - C/(n - k){}$) satisfies $\sqrt{n}(\widehat{\beta} _ {\kappa _ {n}} - \widehat{\beta} _ {2\mathrm{sls}}) \xrightarrow{p} 0$ and $\sqrt{n}(\widehat{\beta} _ {\kappa _ {n}} - \beta) \xrightarrow{d} \mathrm{N}(0, 𝑽 _ {\beta})$.

**Note.** The derivation bounding $n\widehat{\mu} = n(\widehat{\kappa} - 1) = O _ p(1)$ and expanding $\sqrt{n}(\widehat{\beta} _ {\mathrm{liml}} - \beta)$ immediately follows the opening statement in Section 12.19. Section 12.19 LIML Asymptotic Distribution. Source passage: Ch_12/Ch_12.md, lines 1187-1187; proof lines 1189-1251; manuscript p. 356.

**Note (references).** (1) Anderson, Theodore W. and Herman Rubin (1950): “The asymptotic properties of estimates of the parameters of a single equation in a complete system of stochastic equations,” *The Annals of Mathematical Statistics*, 21, 570-582. · [DOI 10.1214/aoms/1177729752](https://doi.org/10.1214/aoms/1177729752)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/LIMLReadout.lean#L249-L304). Also: [`result_12_19_asymptotic_equivalence_liml_2sls_kclass_normal`](../../../lean/Hansen_METRICS/Ch12/TwoSLSAndAsymptotics.lean#L5382-L5437), [`result_12_19_asymptotic_equivalence_liml_2sls_normal`](../../../lean/Hansen_METRICS/Ch12/TwoSLSAndAsymptotics.lean#L5439-L5491), [`result_12_19_asymptotic_equivalence_liml_2sls`](../../../lean/Hansen_METRICS/Ch12/TwoSLSAndAsymptotics.lean#L4747-L5380)

---

### Definition (12.19 IV-representation covariance matrix estimator for LIML)

**Depends on:** Definition (12.13 k-class estimator and IV representation of LIML)

**Statement.**
Consequently, one method to obtain an asymptotically valid covariance estimator for LIML is to use the 2SLS formula. However, this is not the best choice. Rather, consider the IV representation for LIML

$$
    \widehat{\beta} _ {\mathop{\mathrm{liml}}\nolimits}=\left(\widetilde{𝑿}^{\prime} 𝑿\right)^{-1}\left(\widetilde{𝑿}^{\prime} 𝒀 _ {1}\right)
$$

where

$$
    \widetilde{𝑿}=\binom{𝑿 _ {1}}{𝑿 _ {2}-\widehat{\kappa} \widehat{𝑼} _ {2}}
$$

and $\widehat{𝑼} _ {2}=𝑴 _ {𝒁} 𝑿 _ {2}$. The asymptotic covariance matrix formula for an IV estimator is

$$
    \widehat{𝑽} _ {\beta}=\left(\frac{1}{n} \widetilde{𝑿}^{\prime} 𝑿\right)^{-1} \widehat{\Omega}\left(\frac{1}{n} 𝑿^{\prime} \widetilde{𝑿}\right)^{-1} \qquad (12.42)
$$

where

$$
    \begin{aligned}
    & \widehat{\Omega}=\frac{1}{n} \sum _ {i=1}^{n} \widetilde{X} _ {i} \widetilde{X} _ {i} \widehat{e} _ {i}^{2} \cr
    & \widehat{e} _ {i}=Y _ {1 i}-X _ {i}^{\prime} \widehat{\beta} _ {\mathop{\mathrm{liml}}\nolimits} .
    \end{aligned}
$$

This simplifies to the 2SLS formula when $\widehat{\kappa}=1$ but otherwise differs. The estimator (12.42) is a better choice than the 2SLS formula for covariance matrix estimation as it takes advantage of the LIML estimator structure.

**Note (printed slip).** Below (12.42), the formula for $\widehat{\Omega}$ prints $\frac{1}{n}\sum _ {i=1}^n \widetilde{X} _ i \widetilde{X} _ i \widehat{e} _ i^2$ without a transpose prime on the second $\widetilde{X} _ i$; read $\frac{1}{n}\sum _ {i=1}^n \widetilde{X} _ i \widetilde{X} _ i' \widehat{e} _ i^2$.

**Note (addendum).** Mathematical completion: Under `Assumption 12.2`, the IV-representation covariance estimator $\widehat{𝑽} _ {\beta}$ in (12.42) (with $\widehat{\Omega} = n^{-1}\sum _ {i=1}^{n}\widetilde{X} _ {i}\widetilde{X} _ {i}^{\prime}\widehat{e} _ {i}^{2}$) is consistent for the common strong-IV asymptotic covariance $𝑽 _ {\beta}$ of `Theorem 12.2`: writing $\widetilde{X} _ {i} = \widehat{X} _ {i} - \widehat{\mu}\widehat{u} _ {i}$ where $\widehat{X} _ {i} = \widehat{\bar{\Gamma}}^{\prime}Z _ {i}$ and $\widehat{u} _ {i} = X _ {i} - \widehat{X} _ {i}$ (row $i$ of $𝑴 _ {𝒁}𝑿$), `Result (12.19 asymptotic equivalence of LIML and 2SLS)` gives $\widehat{\mu} = O _ {p}(n^{-1})$ and $\widehat{\beta} _ {\mathrm{liml}} - \beta = O _ {p}(n^{-1/2})$, so $n^{-1}\widetilde{𝑿}^{\prime}𝑿 = n^{-1}𝑿^{\prime}𝑷 _ {𝒁}𝑿 - \widehat{\mu}(n^{-1}𝑿^{\prime}𝑴 _ {𝒁}𝑿) \xrightarrow{p} 𝑸 _ {XZ}𝑸 _ {ZZ}^{-1}𝑸 _ {ZX}$ and $n^{-1}\sum _ {i=1}^{n}\widetilde{X} _ {i}\widetilde{X} _ {i}^{\prime}\widehat{e} _ {i}^{2} = n^{-1}\sum _ {i=1}^{n}\widehat{X} _ {i}\widehat{X} _ {i}^{\prime}\widehat{e} _ {i}^{2} + O _ {p}(n^{-1}) \xrightarrow{p} 𝑸 _ {XZ}𝑸 _ {ZZ}^{-1}\Omega 𝑸 _ {ZZ}^{-1}𝑸 _ {ZX}$ under fourth moments. Crucially, under Bekker's many-instrument asymptotic regime $\ell/n \to \alpha \in (0, 1)$ (`Theorem 12.19`; Bekker (1994, Section 4); Hansen, Hausman, and Newey (2008, Section 2.2)), $\widehat{\mu} \xrightarrow{p} \frac{\alpha}{1 - \alpha} \gt 0$, so the naive 2SLS bread $(n^{-1}𝑿^{\prime}𝑷 _ {𝒁}𝑿)^{-1} \xrightarrow{p} (𝑯 + \alpha\Sigma _ {22})^{-1}$ is *inconsistent* for the true LIML inverse signal $𝑯^{-1}$, whereas (12.42)'s bread $(n^{-1}\widetilde{𝑿}^{\prime}𝑿)^{-1} = \big(n^{-1}𝑿^{\prime}(𝑷 _ {𝒁} - \widehat{\mu}𝑴 _ {𝒁})𝑿\big)^{-1} \xrightarrow{p} 𝑯^{-1}$ consistently recovers $𝑯^{-1}$ (though under many instruments the meat $\widehat{\Omega}$ requires a further Bekker/jackknife correction term because $\widetilde{X} _ {i}\widehat{e} _ {i}$ has larger variance than under fixed $\ell$).

**Note.** Section 12.19 LIML Asymptotic Distribution. Source passage: Ch_12/Ch_12.md, lines 1253-1280; manuscript p. 357.

**Note (references).** (1) Bekker, Paul A. (1994): “Alternative approximations to the distributions of instrumental variable estimators,” *Econometrica*, 62, 657-681. · [DOI 10.2307/2951662](https://doi.org/10.2307/2951662) (2) Hansen, Christian, Jerry Hausman, and Whitney Newey (2008): “Estimation with many instrumental variables,” *Journal of Business and Economic Statistics*, 26, 398-422. · [DOI 10.1198/073500108000000024](https://doi.org/10.1198/073500108000000024)

---

### Definition (12.20 plug-in 2SLS estimator of nonlinear parameter)

**Depends on:** Definition (12.12 two-stage least squares estimator)

**Statement.**
Specifically, given a function $r(\beta): ℝ^{k} \rightarrow \Theta \subset ℝ^{q}$ we define the parameter $\theta=r(\beta)$. Given $\widehat{\beta} _ {2 \text { sls }}$ a natural estimator of $\theta$ is $\widehat{\theta} _ {2 \text { sls }}=r\left(\widehat{\beta} _ {2 \text { sls }}\right)$.

**Note (addendum).** Mathematical completion: In econometric applications (such as the experience-maximizing ratio $r(\beta) = -50\beta _ {\mathrm{exp}}/\beta _ {\mathrm{exp}^{2}}$ in `Example (12.20 Card return to experience delta method estimates)`), $r$ is often defined only on an open subset $𝒰 \subseteq ℝ^{k}$ containing the true parameter $\beta$ (e.g., $\lbrace\beta _ {\mathrm{exp}^{2}} \neq 0\rbrace$) rather than on all of $ℝ^{k}$. For Lean 4 total-function formalization, one extends $r$ Borel-measurably outside $𝒰$ (e.g., to $0 \in ℝ^{q}$ on $ℝ^{k} \setminus 𝒰$); under `Assumption 12.1`, $\widehat{\beta} _ {2\mathrm{sls}} \xrightarrow{p} \beta \in 𝒰$ implies $ℙ(\widehat{\beta} _ {2\mathrm{sls}} \in 𝒰) \to 1$, so the extension coincides with $r(\widehat{\beta} _ {2\mathrm{sls}})$ with probability approaching ${1}$.

**Note.** Section 12.20 Functions of Parameters. Source passage: Ch_12/Ch_12.md, lines 1286-1286; manuscript p. 358.

---

### Theorem 12.4

**Depends on:** Assumption 12.1, Theorem 12.1, Definition (12.20 plug-in 2SLS estimator of nonlinear parameter), Assumption 7.3

**Regime.** i.i.d. with continuous transformation r(beta); inherited: Assumption 12.1, Assumption 7.3

**Delivers.** consistency theta_hat_2sls = r(beta_hat_2sls) ->\_p theta = r(beta)

**Statement.**
**Theorem 12.4** Under Assumptions 12.1 and 7.3, as $n \rightarrow \infty, \widehat{\theta} _ {2 \mathrm{sls}} \xrightarrow[p]{ } \theta$.

**Proof.**
Consistency follows from Theorem 12.1 and the continuous mapping theorem.

**Note (addendum).** Mathematical completion: Recall from Chapter 7 that `Assumption 7.3` postulates that $r : ℝ^{k} \to ℝ^{q}$ is continuously differentiable in a neighborhood $𝒩$ of the true $\beta$ and $\mathop{\mathrm{rank}}\nolimits(\frac{\partial}{\partial\beta}r(\beta)^{\prime}) = q$ ($1 \le q \le k$). For consistency $\widehat{\theta} _ {2\mathrm{sls}} = r(\widehat{\beta} _ {2\mathrm{sls}}) \xrightarrow{p} r(\beta) = \theta$ alone, neither differentiability nor the rank condition in `Assumption 7.3` is needed: continuity of $r$ at the single deterministic point $\beta \in ℝ^{k}$ suffices! Indeed, by `Theorem 12.1`, $\widehat{\beta} _ {2\mathrm{sls}} \xrightarrow{p} \beta$, and for any ${\varepsilon \gt 0}$ continuity of $r$ at $\beta$ provides ${\delta \gt 0}$ such that $\Vert b - \beta\Vert \lt \delta \implies \Vert r(b) - r(\beta)\Vert \lt \varepsilon$, hence $ℙ(\Vert\widehat{\theta} _ {2\mathrm{sls}} - \theta\Vert \ge \varepsilon) \le ℙ(\Vert\widehat{\beta} _ {2\mathrm{sls}} - \beta\Vert \ge \delta) \to 0$ (`Theorem 6.6`; `hansen_2022_probabilitystatistics :: Result (8.2 convergence to a constant)`). Dropping continuity at $\beta$ falsifies `Theorem 12.4`: for $k = q = 1$ and $r(b) := \mathbb{1}\lbrace b \gt \beta\rbrace$ under `Assumption 12.2`, $ℙ(\widehat{\theta} _ {2\mathrm{sls}} = 1) \to 1/2$ rather than $r(\beta) = 0$.

**Note.** The one-sentence proof by Theorem 12.1 and the continuous mapping theorem immediately precedes the theorem box. Section 12.20 Functions of Parameters. Source passage: Ch_12/Ch_12.md, lines 1290-1290; proof lines 1288-1288; manuscript p. 358.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/TwoSLSAndAsymptotics.lean#L5495-L5506)

---

### Definition (12.20 delta-method 2SLS covariance matrix estimator)

**Depends on:** Definition (12.18 homoskedastic and heteroskedasticity-robust 2SLS covariance matrix estimators), Definition (12.20 plug-in 2SLS estimator of nonlinear parameter)

**Statement.**
If $r(\beta)$ is differentiable then an estimator of the asymptotic covariance matrix for $\widehat{\theta} _ {2 \text { sls }}$ is

$$
    \begin{aligned}
    \widehat{𝑽} _ {\theta} & =\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta} \widehat{𝑹} \cr
    \widehat{𝑹} & =\frac{\partial}{\partial \beta} r\left(\widehat{\beta} _ {2 \mathrm{sls}}\right)^{\prime} .
    \end{aligned}
$$

We similarly define the homoskedastic variance estimator as $\widehat{𝑽} _ {\theta}^{0}=\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta}^{0} \widehat{𝑹}$.

**Note (addendum).** Mathematical completion: Following `Definition (A.20 vector derivative)`, for $r : 𝒰 \to ℝ^{q}$ ($r(\beta) = (r _ {1}(\beta), \dots, r _ {q}(\beta))^{\prime}$) differentiable on an open set $𝒰 \subseteq ℝ^{k}$, the matrix $\widehat{𝑹} = \frac{\partial}{\partial\beta}r(\widehat{\beta} _ {2\mathrm{sls}})^{\prime} \in ℝ^{k \times q}$ has $(j, m)$ entry $\frac{\partial r _ {m}}{\partial\beta _ {j}}(\widehat{\beta} _ {2\mathrm{sls}})$ (the transpose of the standard $q \times k$ Fréchet Jacobian $Dr(\widehat{\beta} _ {2\mathrm{sls}}){}$), so $\widehat{𝑽} _ {\theta} = \widehat{𝑹}^{\prime}\widehat{𝑽} _ {\beta}\widehat{𝑹} = Dr(\widehat{\beta} _ {2\mathrm{sls}})\widehat{𝑽} _ {\beta}Dr(\widehat{\beta} _ {2\mathrm{sls}})^{\prime} \in ℝ^{q \times q}$ is conformable and symmetric positive semidefinite whenever $\widehat{𝑽} _ {\beta} \ge 0$, and strictly positive definite if and only if $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑹}) = q$ and $\mathop{\mathrm{col}}\nolimits(\widehat{𝑹}) \cap \ker(\widehat{𝑽} _ {\beta}) = \lbrace0\rbrace$ (implied by $\widehat{𝑽} _ {\beta} \gt 0$ and $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑹}) = q$, `Theorem A.4`).

**Note.** Section 12.20 Functions of Parameters. Source passage: Ch_12/Ch_12.md, lines 1292-1301; manuscript p. 358.

---

### Theorem 12.5

**Depends on:** Assumption 12.2, Theorem 12.2, Theorem 12.3, Definition (12.20 plug-in 2SLS estimator of nonlinear parameter), Definition (12.20 delta-method 2SLS covariance matrix estimator), Assumption 7.3

**Regime.** i.i.d. with continuously differentiable r(beta) and full-rank Jacobian; inherited: Assumption 12.2, Assumption 7.3

**Delivers.** asymptotic normality sqrt(n)(theta_hat_2sls - theta) ->\_d N(0, R' V_beta R) and consistency V_hat_theta ->\_p V_theta

**Statement.**
**Theorem 12.5** Under Assumptions 12.2 and 7.3, as $n \rightarrow \infty$,

$$
    \sqrt{n}\left(\widehat{\theta} _ {2 \mathrm{sls}}-\theta\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\theta}\right)
$$

and $\widehat{𝑽} _ {\theta} \xrightarrow[p]{ } 𝑽 _ {\theta}$ where $𝑽 _ {\theta}=𝑹^{\prime} 𝑽 _ {\beta} 𝑹$ and $𝑹=\frac{\partial}{\partial \beta} 𝒓(\beta)^{\prime}$.

**Proof.**
The asymptotic distribution theory follows from Theorems 12.2 and 12.3 and the delta method.

**Note (addendum).** Mathematical completion: Complete step-by-step verification via the multivariate delta method (`Theorem 6.8`; `hansen_2022_probabilitystatistics :: Theorem 8.9`): Under `Assumption 7.3`, let $ℬ(\beta, \delta) \subset ℝ^{k}$ be an open ball around $\beta$ on which $r = (r _ {1}, \dots, r _ {q})^{\prime}$ is $C^{1}$ with $𝑹 := \frac{\partial}{\partial\beta}r(\beta)^{\prime} \in ℝ^{k \times q}$ of full column rank $q$. By `Theorem 12.1`, the event $A _ {n} := \lbrace\widehat{\beta} _ {2\mathrm{sls}} \in ℬ(\beta, \delta)\rbrace$ satisfies $ℙ(A _ {n}) \to 1$. On $A _ {n}$, convexity of $ℬ(\beta, \delta)$ and the scalar Mean Value Theorem applied to each coordinate $m \in \lbrace1, \dots, q\rbrace$ along the segment between $\beta$ and $\widehat{\beta} _ {2\mathrm{sls}}$ yield $\widetilde{\beta}^{(m)} = \beta + t _ {n,m}(\widehat{\beta} _ {2\mathrm{sls}} - \beta)$ ($t _ {n,m} \in [0, 1]$) such that $r _ {m}(\widehat{\beta} _ {2\mathrm{sls}}) - r _ {m}(\beta) = \nabla r _ {m}(\widetilde{\beta}^{(m)})^{\prime}(\widehat{\beta} _ {2\mathrm{sls}} - \beta)$. Stacking rows into $\widetilde{𝑹} _ {n} := [\nabla r _ {1}(\widetilde{\beta}^{(1)}), \dots, \nabla r _ {q}(\widetilde{\beta}^{(q)})] \in ℝ^{k \times q}$, since $\Vert\widetilde{\beta}^{(m)} - \beta\Vert \le \Vert\widehat{\beta} _ {2\mathrm{sls}} - \beta\Vert \xrightarrow{p} 0$ and $\nabla r _ {m}$ is continuous at $\beta$, `Theorem 6.6` gives $\widetilde{𝑹} _ {n} \xrightarrow{p} 𝑹$ and $\widehat{𝑹} = \frac{\partial}{\partial\beta}r(\widehat{\beta} _ {2\mathrm{sls}})^{\prime} \xrightarrow{p} 𝑹$. Combining $\sqrt{n}(\widehat{\beta} _ {2\mathrm{sls}} - \beta) \xrightarrow{d} \mathrm{N}(0, 𝑽 _ {\beta})$ (`Theorem 12.2`) with $\widetilde{𝑹} _ {n} \xrightarrow{p} 𝑹$ via Slutsky's theorem (`Theorem 6.7`) yields $\sqrt{n}(\widehat{\theta} _ {2\mathrm{sls}} - \theta) = \widetilde{𝑹} _ {n}^{\prime}\sqrt{n}(\widehat{\beta} _ {2\mathrm{sls}} - \beta) + o _ {p}(1) \xrightarrow{d} 𝑹^{\prime}\mathrm{N}(0, 𝑽 _ {\beta}) = \mathrm{N}(0, 𝑹^{\prime}𝑽 _ {\beta}𝑹)$. Likewise, combining $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$ (`Theorem 12.3`) and $\widehat{𝑹} \xrightarrow{p} 𝑹$ via `Theorem 6.6` gives $\widehat{𝑽} _ {\theta} = \widehat{𝑹}^{\prime}\widehat{𝑽} _ {\beta}\widehat{𝑹} \xrightarrow{p} 𝑽 _ {\theta}$, where $𝑽 _ {\theta} = 𝑹^{\prime}𝑽 _ {\beta}𝑹 \gt 0$ (`Theorem A.4`) because $𝑽 _ {\beta} \gt 0$ and $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$. Dropping $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ makes $𝑽 _ {\theta}$ singular: for $k = q = 1$ and $r(b) = (b - \beta)^{2}$, $𝑹 = 0$ gives $\sqrt{n}(\widehat{\theta} _ {2\mathrm{sls}} - \theta) \xrightarrow{p} 0$ while $n\widehat{\theta} _ {2\mathrm{sls}} \xrightarrow{d} V _ {\beta}\chi _ {1}^{2}$ is non-normal.

**Note.** The one-sentence delta-method invocation of Theorems 12.2 and 12.3 immediately precedes the theorem box. Section 12.20 Functions of Parameters. Source passage: Ch_12/Ch_12.md, lines 1305-1311; proof lines 1303-1303; manuscript p. 358.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/TwoSLSAndAsymptotics.lean#L5561-L5612)

---

### Definition (12.21 Wald statistic for 2SLS)

**Depends on:** Definition (12.20 plug-in 2SLS estimator of nonlinear parameter), Definition (12.20 delta-method 2SLS covariance matrix estimator)

**Statement.**
As in the previous section, for a given function $r(\beta): ℝ^{k} \rightarrow \Theta \subset ℝ^{q}$ we define the parameter $\theta=r(\beta)$ and consider tests of hypotheses of the form $ℍ _ {0}: \theta=\theta _ {0}$ against $ℍ _ {1}: \theta \neq \theta _ {0}$. The Wald statistic for $ℍ _ {0}$ is

$$
    W=n\left(\widehat{\theta}-\theta _ {0}\right)^{\prime} \widehat{𝑽} _ {\widehat{\theta}}^{-1}\left(\widehat{\theta}-\theta _ {0}\right) .
$$

**Note (addendum).** Mathematical completion: In the displayed formula, $\widehat{\theta}$ denotes $\widehat{\theta} _ {2\mathrm{sls}} = r(\widehat{\beta} _ {2\mathrm{sls}})$ and $\widehat{𝑽} _ {\widehat{\theta}}$ denotes the delta-method covariance estimator $\widehat{𝑽} _ {\theta} = \widehat{𝑹}^{\prime}\widehat{𝑽} _ {\beta}\widehat{𝑹}$ from `Definition (12.20 delta-method 2SLS covariance matrix estimator)`. Finite-sample well-posedness of $W$ requires $\det(\widehat{𝑽} _ {\theta}) \neq 0$, which necessitates $1 \le q \le k$, $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑹}) = q$, and $\widehat{𝑽} _ {\beta} \gt 0$ on $\mathop{\mathrm{col}}\nolimits(\widehat{𝑹})$. Algebraically, $W$ is invariant under any nonsingular *affine* reparametrization $\widetilde{r}(\beta) := 𝑨r(\beta) + c$, $\widetilde{\theta} _ {0} := 𝑨\theta _ {0} + c$ ($𝑨 \in \mathrm{GL} _ {q}(ℝ){}$), since $\widetilde{\widehat{𝑹}} = \widehat{𝑹}𝑨^{\prime}$ cancels $𝑨$ in $(𝑨\widehat{𝑽} _ {\theta}𝑨^{\prime})^{-1}$; however, for *nonlinear* diffeomorphisms $\phi$ ($ℍ _ {0} : \phi(r(\beta)) = \phi(\theta _ {0})$, e.g. testing $\beta _ {1}/\beta _ {2} = 1$ versus $\beta _ {1} - \beta _ {2} = 0$), finite-sample values of $W$ are *not* invariant (Gregory and Veall (1985, Section 2)), though all locally diffeomorphic formulations share the same first-order $\chi _ {q}^{2}$ null limit (`Theorem 12.6`).

**Note.** Section 12.21 Hypothesis Tests. Source passage: Ch_12/Ch_12.md, lines 1319-1323; manuscript p. 358.

**Note (references).** (1) Gregory, Allan W. and Michael R. Veall (1985): “On formulating Wald tests of nonlinear restrictions,” *Econometrica*, 53, 1465-1468. · [DOI 10.2307/1913221](https://doi.org/10.2307/1913221)

---

[Previous part](part_04.md) · [Next part](part_06.md)
