[Econometrics: records](../README.md) / [`ch17`](README.md)

### Theorem 17.1

**Depends on:** Definition (17.8 within transformation and demeaning operators), Definition (17.9 fixed effects estimator), Definition (17.11 dummy variable estimator), Theorem 3.5

**Regime.** deterministic sample algebra for linear panel regression with full-rank demeaned regressor matrix

**Delivers.** exact algebraic equality of slope estimates and residuals between the fixed effects (within) estimator and the individual dummy variable OLS estimator

**Statement.**
**Theorem 17.1** The fixed effects estimator of $\beta$ algebraically equals the dummy variable estimator of $\beta$. The two estimators have the same residuals.

**Referenced equations:**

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

$$
    𝒀=𝑿 \beta+𝑫 u+\boldsymbol{\varepsilon} . \qquad (17.34)
$$

**Proof.**
To see this start with the error-component model without a regressor:

$$
    Y _ {i t}=u _ {i}+\varepsilon _ {i t} . \qquad (17.32)
$$

Consider least squares estimation of the vector of fixed effects $u=\left(u _ {1}, \ldots, u _ {N}\right)^{\prime}$. Since each fixed effect $u _ {i}$ is an individual-specific mean and the least squares estimate of the intercept is the sample mean it follows that the least squares estimate of $u _ {i}$ is $\widehat{u} _ {i}=\bar{Y} _ {i}$. The least squares residual is then $\widehat{\varepsilon} _ {i t}=Y _ {i t}-\bar{Y} _ {i}=$ $\dot{Y} _ {i t}$, the within transformation.

If you would prefer an algebraic argument, let $d _ {i}$ be a vector of $N$ dummy variables where the $i^{t h}$ element indicates the $i^{\text {th }}$ individual. Thus the $i^{\text {th }}$ element of $d _ {i}$ is 1 and the remaining elements are zero. Notice that $u _ {i}=d _ {i}^{\prime} u$ and (17.32) equals $Y _ {i t}=d _ {i}^{\prime} u+\varepsilon _ {i t}$. This is a regression with the regressors $d _ {i}$ and coefficients $u$. We can also write this in vector notation at the level of the individual as $𝒀 _ {i}=𝟏 _ {i} d _ {i}^{\prime} u+\boldsymbol{\varepsilon} _ {i}$ or using full matrix notation as $𝒀=𝑫 u+\boldsymbol{\varepsilon}$ where $𝑫=\mathop{\mathrm{diag}}\nolimits\left\lbrace 𝟏 _ {T _ {1}}, \ldots, 𝟏 _ {T _ {N}}\right\rbrace$.

The least squares estimate of $u$ is

$$
    \begin{aligned}
    \widehat{𝒖} & =\left(𝑫^{\prime} 𝑫\right)^{-1}\left(𝑫^{\prime} 𝒀\right) \cr
    & =\mathop{\mathrm{diag}}\nolimits\left(𝟏 _ {i}^{\prime} 𝟏 _ {i}\right)^{-1}\left\lbrace 𝟏 _ {i}^{\prime} 𝒀 _ {i}\right\rbrace _ {i=1, \ldots, n} \cr
    & =\left\lbrace\left(𝟏 _ {i}^{\prime} 𝟏 _ {i}\right)^{-1} 𝟏 _ {i}^{\prime} 𝒀 _ {i}\right\rbrace _ {i=1, \ldots, n} \cr
    & =\left\lbrace\bar{Y} _ {i}\right\rbrace _ {i=1, \ldots, n} .
    \end{aligned}
$$

The least squares residuals are

$$
    \widehat{\boldsymbol{\varepsilon}}=\left(𝑰 _ {n}-𝑫\left(𝑫^{\prime} 𝑫\right)^{-1} 𝑫^{\prime}\right) 𝒀=\dot{𝒀}
$$

as shown in (17.19). Thus the least squares residuals from the simple error-component model are the within transformed variables.

By the Frisch-Waugh-Lovell Theorem (Theorem 3.5) the dummy variable estimator $\widehat{\beta}$ and residuals $\widehat{\boldsymbol{\varepsilon}}$ may be obtained by the least squares regression of the residuals from the regression of $𝒀$ on $𝑫$ on the residuals from the regression of $𝑿$ on $𝑫$. We learned above that the residuals from the regression on $𝑫$ are the within transformations. Thus the dummy variable estimator $\widehat{\beta}$ and residuals $\widehat{\boldsymbol{\varepsilon}}$ may be obtained from least squares regression of the within transformed $\dot{𝒀}$ on the within transformed $\dot{𝑿}$. This is exactly the fixed effects estimator $\widehat{\beta} _ {\mathrm{fe}}$. Thus the dummy variable and fixed effects estimators of $\beta$ are identical.

**Note (printed slip).** In the proof's display for the dummy-regression intercept vector $\widehat{𝒖}$, the index subscript is printed three times as $i = 1, \ldots, n$; read $i = 1, \ldots, N$.

**Note (addendum).** Mathematical completion (complete FWL and partitioned normal-equations proof): Assume $T _ {i} \ge 1$ for all $i = 1, \dots, N$ and $\dot{𝑿}^{\prime}\dot{𝑿} = 𝑿^{\prime}𝑴 _ {𝑫}𝑿 \gt 𝟎$, so $[𝑿, 𝑫]^{\prime}[𝑿, 𝑫] \gt 𝟎$ (`Definition (17.11 dummy variable estimator)`). In (17.34) $𝒀 = 𝑿\beta + 𝑫u + \boldsymbol{\varepsilon}$, the OLS normal equations for $(\widehat{\beta}, \widehat{u})$ are (i) $𝑿^{\prime}(𝒀 - 𝑿\widehat{\beta} - 𝑫\widehat{u}) = 𝟎$ and (ii) $𝑫^{\prime}(𝒀 - 𝑿\widehat{\beta} - 𝑫\widehat{u}) = 𝟎$. Since $𝑫^{\prime}𝑫 = \mathop{\mathrm{diag}}\nolimits(T _ {1}, \dots, T _ {N}) \gt 𝟎$ (reading $i = 1, \dots, N$ in the proof's display for $\widehat{𝒖}$), solving (ii) for $\widehat{u}$ yields $\widehat{u} = (𝑫^{\prime}𝑫)^{-1}𝑫^{\prime}(𝒀 - 𝑿\widehat{\beta}) = (\bar{Y} _ {i} - \bar{X} _ {i}^{\prime}\widehat{\beta}) _ {i=1}^{N}$. Substituting $𝑫\widehat{u} = 𝑫(𝑫^{\prime}𝑫)^{-1}𝑫^{\prime}(𝒀 - 𝑿\widehat{\beta}) = (𝑰 _ {n} - 𝑴 _ {𝑫})(𝒀 - 𝑿\widehat{\beta})$ into the residual vector gives $\widehat{\boldsymbol{\varepsilon}} = 𝒀 - 𝑿\widehat{\beta} - 𝑫\widehat{u} = 𝑴 _ {𝑫}(𝒀 - 𝑿\widehat{\beta}) = \dot{𝒀} - \dot{𝑿}\widehat{\beta}$, and substituting this into (i) using symmetry and idempotence $𝑴 _ {𝑫}^{\prime}𝑴 _ {𝑫} = 𝑴 _ {𝑫}$ yields $(𝑿^{\prime}𝑴 _ {𝑫}𝑿)\widehat{\beta} = 𝑿^{\prime}𝑴 _ {𝑫}𝒀$, i.e. $\widehat{\beta} = (\dot{𝑿}^{\prime}\dot{𝑿})^{-1}\dot{𝑿}^{\prime}\dot{𝒀} = \widehat{\beta} _ {\mathrm{fe}}$ and $\widehat{\boldsymbol{\varepsilon}} = \dot{𝒀} - \dot{𝑿}\widehat{\beta} _ {\mathrm{fe}}$ (`Theorem 3.5`), matching (17.23) entry-by-entry.

**Note.** Proved in the paragraphs preceding the theorem statement: first showing that regressing on the individual dummies yields the within-transformed variables, and then applying the Frisch-Waugh-Lovell Theorem (Theorem 3.5) to (17.34). Section 17.11 Dummy Variables Regression. Source passage: Ch_17/Ch_17.md, lines 664-664; proof lines 617-644, 660-660; manuscript p. 614.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/Dummies.lean#L72-L97)
