[Econometrics: records](../README.md) / [`ch12`](README.md)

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
