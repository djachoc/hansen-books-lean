[Econometrics: records](../README.md) / [`ch17`](../ch17.md) / part 5 of 12

### Definition (17.17 least squares estimators of individual fixed effects)

**Depends on:** Definition (17.9 fixed effects estimator), Definition (17.11 dummy variable estimator), Definition (17.16 intercept estimator in fixed effects regression)

**Statement.**
For most applications researchers are interested in the coefficients $\beta$ not the fixed effects $u _ {i}$. But in some cases the fixed effects themselves are interesting. This arises when we want to measure the distribution of $u _ {i}$ to understand its heterogeneity. It also arises in the context of prediction. As discussed in Section 17.11 the fixed effects estimate $\widehat{u}$ is obtained by least squares applied to the regression (17.33). To find their solution, replace $\beta$ in (17.33) with the least squares minimizer $\widehat{\beta} _ {\mathrm{fe}}$ and apply least squares. Since this is the individual-specific intercept the solution is

$$
    \widehat{u} _ {i}=\frac{1}{T _ {i}} \sum _ {t \in S _ {i}}\left(Y _ {i t}-X _ {i t}^{\prime} \widehat{\beta} _ {\mathrm{fe}}\right)=\bar{Y} _ {i}-\bar{X} _ {i}^{\prime} \widehat{\beta} _ {\mathrm{fe}} . \qquad (17.51)
$$

Alternatively, using (17.34) this is

$$
    \begin{aligned}
    \widehat{u} & =\left(𝑫^{\prime} 𝑫\right)^{-1} 𝑫^{\prime}\left(𝒀-𝑿 \widehat{\beta} _ {\mathrm{fe}}\right) \cr
    & =\mathop{\mathrm{diag}}\nolimits\left\lbrace T _ {i}^{-1}\right\rbrace \sum _ {i=1}^{N} d _ {i} 𝟏 _ {i}^{\prime}\left(𝒀 _ {i}-𝑿 _ {i} \widehat{\beta} _ {\mathrm{fe}}\right) \cr
    & =\sum _ {i=1}^{N} d _ {i}\left(\bar{Y} _ {i}-\bar{X} _ {i}^{\prime} \widehat{\beta} _ {\mathrm{fe}}\right) \cr
    & =\left(\widehat{u} _ {1}, \ldots, \widehat{u} _ {N}\right)^{\prime} .
    \end{aligned}
$$

Thus the least squares estimates of the fixed effects can be obtained from the individual-specific means and does not require a regression with $N+k$ regressors.

If an intercept has been estimated (as discussed in the previous section) it should be subtracted from (17.51). In this case the estimated fixed effects are

$$
    \widehat{u} _ {i}=\bar{Y} _ {i}-\bar{X} _ {i}^{\prime} \widehat{\beta} _ {\mathrm{fe}}-\widehat{\alpha} _ {\mathrm{fe}} . \qquad (17.52)
$$

With either estimator when the number of time series observations $T _ {i}$ is small $\widehat{u} _ {i}$ will be an imprecise estimator of $u _ {i}$. Thus calculations based on $\widehat{u} _ {i}$ should be interpreted cautiously.

The fixed effects (17.52) may be obtained in Stata after ivreg, fe using the predict u command or after areg using the predict d command.

**Referenced equations:**

$$
    Y _ {i t}=X _ {i t}^{\prime} \beta+d _ {i}^{\prime} u+\varepsilon _ {i t} \qquad (17.33)
$$

$$
    𝒀=𝑿 \beta+𝑫 u+\boldsymbol{\varepsilon} . \qquad (17.34)
$$

**Note (printed slip).** The Stata note prints 'after ivreg, fe using the predict u command'; Stata's ivreg has no fe option (read 'xtreg, fe').

**Note (addendum).** Mathematical completion: Substituting $Y _ {it} = X _ {it}^{\prime}\beta + u _ {i} + \varepsilon _ {it}$ into (17.51) yields the exact error decomposition $\widehat{u} _ {i} - u _ {i} = \bar{\varepsilon} _ {i} - \bar{X} _ {i}^{\prime}(\widehat{\beta} _ {\mathrm{fe}} - \beta)$. Under `Assumption 17.2` or `Assumption 17.3` as $N \to \infty$ with $T _ {i}$ fixed, $\widehat{\beta} _ {\mathrm{fe}} - \beta = O _ {p}(N^{-1/2}) \xrightarrow{p} 𝟎$, so $\widehat{u} _ {i} - u _ {i} = \bar{\varepsilon} _ {i} + O _ {p}(N^{-1/2})$ does *not* converge in probability to ${0}$ ($\mathop{\mathrm{var}}\nolimits[\widehat{u} _ {i} - u _ {i} \mid 𝑿] = T _ {i}^{-2}𝟏 _ {i}^{\prime}\boldsymbol{\Sigma} _ {i}𝟏 _ {i} + O(N^{-1}) = \sigma _ {\varepsilon}^{2}/T _ {i} + O(N^{-1})$ under (17.25)–(17.26), requiring $T _ {i} \to \infty$ for consistency of $\widehat{u} _ {i}$). Consequently, plugging $\widehat{u} _ {i}$ directly into nonlinear functionals or empirical moments induces Neyman–Scott incidental-parameters bias: for instance, in a balanced panel with i.i.d. individuals and homoskedastic serially uncorrelated $\varepsilon _ {it}$ uncorrelated with $u _ {i}$, the sample variance of $\widehat{u} _ {i}$ satisfies $N^{-1}\sum _ {i=1}^{N}(\widehat{u} _ {i} - \bar{\widehat{u}})^{2} \xrightarrow{p} \mathop{\mathrm{var}}\nolimits(u _ {i}) + \sigma _ {\varepsilon}^{2}/T \gt \mathop{\mathrm{var}}\nolimits(u _ {i})$, inflating measured cross-sectional heterogeneity by noise variance $\sigma _ {\varepsilon}^{2}/T$ unless bias-corrected.

**Note.** Section 17.17 Estimation of Fixed Effects. Source passage: Ch_17/Ch_17.md, lines 912-939; manuscript p. 620.

---

### Result (17.18 system 2SLS equivalence to fixed effects estimator)

**Depends on:** Definition (17.8 within transformation and demeaning operators), Definition (17.9 fixed effects estimator)

**Regime.** deterministic sample algebra for balanced panel system of T within-transformed equations with instrument matrix (17.53)

**Delivers.** exact algebraic equality between system 2SLS (GMM with 2SLS weight matrix) and the fixed effects estimator

**Statement.**
Take the fixed effects model after applying the within transformation (17.21). We can view this as a system of $T$ equations, one for each time period $t$. This is a multivariate regression model. Using the notation of Chapter 11 define the $T \times k T$ regressor matrix

$$
    \overline{𝑿} _ {i}=\left(\begin{array}{cccc}
    \dot{X} _ {i 1}^{\prime} & 0 & \cdots & 0 \cr
    \vdots & \dot{X} _ {i 2}^{\prime} & & \vdots \cr
    0 & 0 & \cdots & \dot{X} _ {i T}^{\prime}
    \end{array}\right) . \qquad (17.53)
$$

If we treat each time period as a separate equation we have the $k T$ moment conditions

$$
    𝔼\left[\overline{𝑿} _ {i}^{\prime}\left(\dot{𝒀} _ {i}-\dot{𝑿} _ {i} \beta\right)\right]=0 .
$$

This is an overidentified system of equations when $T \geq 3$ as there are $k$ coefficients and $k T$ moments. (However, the moments are collinear due to the within transformation. There are $k(T-1)$ effective moments.) Interpreting this model in the context of multivariate regression, overidentification is achieved by the restriction that the coefficient vector $\beta$ is constant across time periods.

This shows that if we treat each time period as a separate equation with its separate moment equation so that the system is over-identified, and then estimate by GMM using the 2SLS weight matrix, the resulting GMM estimator equals the simple fixed effects estimator. There is no change by adding the additional moment conditions.

**Referenced equations:**

$$
    \dot{Y} _ {i t}=\dot{X} _ {i t}^{\prime} \beta+\dot{\varepsilon} _ {i t} \qquad (17.21)
$$

**Proof.**
This model can be interpreted as a regression of $\dot{𝒀} _ {i}$ on $\dot{𝑿} _ {i}$ using the instruments $\overline{𝑿} _ {i}$. The 2SLS estimator using matrix notation is

$$
    \widehat{\beta}=\left(\left(\dot{𝑿}^{\prime} \overline{𝑿}\right)\left(\overline{𝑿}^{\prime} \overline{𝑿}\right)^{-1}\left(\overline{𝑿}^{\prime} \dot{𝑿}\right)\right)^{-1}\left(\left(\dot{𝑿}^{\prime} \overline{𝑿}\right)\left(\overline{𝑿}^{\prime} \overline{𝑿}\right)^{-1}\left(\overline{𝑿}^{\prime} \dot{𝒀}\right)\right) .
$$

Notice that

$$
    \begin{aligned}
    & \overline{𝑿}^{\prime} \overline{𝑿}=\sum _ {i=1}^{n}\left(\begin{array}{cccc}
    \dot{X} _ {i 1} & 0 & \cdots & 0 \cr
    \vdots & \dot{X} _ {i 2} & & \vdots \cr
    0 & 0 & \cdots & \dot{X} _ {i T}
    \end{array}\right)\left(\begin{array}{cccc}
    \dot{X} _ {i 1}^{\prime} & 0 & \cdots & 0 \cr
    \vdots & \dot{X} _ {i 2}^{\prime} & & \vdots \cr
    0 & 0 & \cdots & \dot{X} _ {i T}^{\prime}
    \end{array}\right) \cr
    &=\left(\begin{array}{cccc}
    \sum _ {i=1}^{n} \dot{X} _ {i 1} \dot{X} _ {i 1}^{\prime} & 0 & \cdots & 0 \cr
    \vdots & \sum _ {i=1}^{n} \dot{X} _ {i 2} \dot{X} _ {i 2}^{\prime} & & \vdots \cr
    0 & 0 & \cdots & \sum _ {i=1}^{n} \dot{X} _ {i T} \dot{X} _ {i T}^{\prime}
    \end{array}\right), \cr
    & \overline{𝑿}^{\prime} \dot{𝑿}=\left(\begin{array}{c}
    \sum _ {i=1}^{n} \dot{X} _ {i 1} \dot{X} _ {i 1}^{\prime} \cr
    \vdots \cr
    \sum _ {i=1}^{n} \dot{X} _ {i T} \dot{X} _ {i T}^{\prime}
    \end{array}\right),
    \end{aligned}
$$

and

$$
    \overline{𝑿}^{\prime} \dot{𝒀}=\left(\begin{array}{c}
    \sum _ {i=1}^{n} \dot{X} _ {i 1} \dot{Y} _ {i 1} \cr
    \vdots \cr
    \sum _ {i=1}^{n} \dot{X} _ {i T} \dot{Y} _ {i T}
    \end{array}\right) .
$$

Thus the 2SLS estimator simplifies to

$$
    \begin{aligned}
    \widehat{\beta} _ {2 \mathrm{sls}} & =\left(\sum _ {t=1}^{T}\left(\sum _ {i=1}^{n} \dot{X} _ {i t} \dot{X} _ {i t}^{\prime}\right)\left(\sum _ {i=1}^{n} \dot{X} _ {i t} \dot{X} _ {i t}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} \dot{X} _ {i t} \dot{X} _ {i t}^{\prime}\right)\right)^{-1} \cr
    & \times\left(\sum _ {t=1}^{T}\left(\sum _ {i=1}^{n} \dot{X} _ {i t} \dot{X} _ {i t}^{\prime}\right)\left(\sum _ {i=1}^{n} \dot{X} _ {i t} \dot{X} _ {i t}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} \dot{X} _ {i t} \dot{Y} _ {i t}\right)\right) \cr
    & =\left(\sum _ {t=1}^{T} \mkern0mu \sum _ {i=1}^{n} \dot{X} _ {i t} \dot{X} _ {i t}^{\prime}\right)^{-1}\left(\sum _ {t=1}^{T} \mkern0mu \sum _ {i=1}^{n} \dot{X} _ {i t} \dot{Y} _ {i t}\right) \cr
    & =\widehat{\beta} _ {\mathrm{fe}}
    \end{aligned}
$$

the fixed effects estimator!

**Note (printed slip).** In the proof's displays for $\overline{𝑿}^{\prime} \overline{𝑿}$, $\overline{𝑿}^{\prime} \dot{𝑿}$, $\overline{𝑿}^{\prime} \dot{𝒀}$, and $\widehat{\beta} _ {2\mathrm{sls}}$, every sum over individuals $i$ prints upper limit $n$ instead of $N$.

**Note (addendum).** Mathematical completion (exact rank conditions and resolution of $T = 2$ singular inverse): Reading upper summation limit $N$ in place of printed $n$ throughout the proof, examine the block-diagonal instrument Gram matrix $\overline{𝑿}^{\prime}\overline{𝑿} = \mathop{\mathrm{diag}}\nolimits(\widehat{𝑺} _ {1}, \dots, \widehat{𝑺} _ {T})$ where $\widehat{𝑺} _ {t} := \sum _ {i=1}^{N}\dot{X} _ {it}\dot{X} _ {it}^{\prime} \in ℝ^{k \times k}$. For $T \ge 2$, although $\sum _ {t=1}^{T}\dot{X} _ {it} = 𝟎$ makes the *rows* of $\dot{𝑿} _ {i}$ sum to zero (and for $T = 2$, $\dot{X} _ {i1} = -\dot{X} _ {i2}$ gives $\widehat{𝑺} _ {1} = \widehat{𝑺} _ {2}$), each $k \times k$ block $\widehat{𝑺} _ {t}$ is invertible w.p.a. 1 whenever $𝔼[\dot{X} _ {it}\dot{X} _ {it}^{\prime}] \gt 𝟎$ for every $t = 1, \dots, T$ (requiring $N \ge k$ in sample; note that $\widehat{𝑺} _ {t} = 𝟎$ can still occur at a specific period $t$, e.g. at $t = 2$ when $T = 3$ and $X _ {i2} = \frac{1}{2}(X _ {i1} + X _ {i3})$ identically so $\dot{X} _ {i2} \equiv 𝟎$). Whenever $\widehat{𝑺} _ {t}$ is singular for some $t$, replacing $(\overline{𝑿}^{\prime}\overline{𝑿})^{-1}$ by the Moore–Penrose pseudoinverse $(\overline{𝑿}^{\prime}\overline{𝑿})^{+} = \mathop{\mathrm{diag}}\nolimits(\widehat{𝑺} _ {1}^{+}, \dots, \widehat{𝑺} _ {T}^{+})$ still satisfies $\widehat{𝑺} _ {t}\widehat{𝑺} _ {t}^{+}\widehat{𝑺} _ {t} = \widehat{𝑺} _ {t}$ and $\widehat{𝑺} _ {t}\widehat{𝑺} _ {t}^{+}\sum _ {i=1}^{N}\dot{X} _ {it}\dot{Y} _ {it} = \sum _ {i=1}^{N}\dot{X} _ {it}\dot{Y} _ {it}$ (since $\sum _ {i=1}^{N}\dot{X} _ {it}\dot{Y} _ {it} \in \mathop{\mathrm{col}}\nolimits(\widehat{𝑺} _ {t})$ as $\widehat{𝑺} _ {t} = \dot{𝑿} _ {(t)}^{\prime}\dot{𝑿} _ {(t)}$ implies $\mathop{\mathrm{col}}\nolimits(\dot{𝑿} _ {(t)}^{\prime}) = \mathop{\mathrm{col}}\nolimits(\widehat{𝑺} _ {t})$!), so the 2SLS projection identity $\widehat{\beta} _ {2\mathrm{sls}} = (\sum _ {t=1}^{T}\widehat{𝑺} _ {t})^{-1}(\sum _ {t=1}^{T}\sum _ {i=1}^{N}\dot{X} _ {it}\dot{Y} _ {it}) = \widehat{\beta} _ {\mathrm{fe}}$ holds *unconditionally* whenever $\sum _ {t=1}^{T}\widehat{𝑺} _ {t} = \dot{𝑿}^{\prime}\dot{𝑿} \gt 𝟎$! Note also that for $T = 2$, $\dot{X} _ {i1}\dot{\varepsilon} _ {i1} = (-\frac{1}{2}\Delta X _ {i2})(-\frac{1}{2}\Delta\varepsilon _ {i2}) = \dot{X} _ {i2}\dot{\varepsilon} _ {i2}$ makes the two $k$-blocks of $\overline{𝑿} _ {i}^{\prime}(\dot{𝒀} _ {i} - \dot{𝑿} _ {i}\beta)$ identically equal (leaving $k(T - 1) = k$ effective moments), whereas for $T \ge 3$ the $k T$ moments are generally linearly independent (for $k = 1$, $\sum _ {t} c _ {t}\dot{X} _ {it}\dot{\varepsilon} _ {it} = 𝑿 _ {i}^{\prime}𝑴 _ {T}\mathop{\mathrm{diag}}\nolimits(c)𝑴 _ {T}\boldsymbol{\varepsilon} _ {i}$ vanishes identically only if $c = 𝟎$, so the book's count of $k(T - 1)$ effective moments is right only at $T = 2$) while $\dot{\boldsymbol{\varepsilon}} _ {i} = 𝑴 _ {T}\boldsymbol{\varepsilon} _ {i}$ has singular covariance $\sigma _ {\varepsilon}^{2}𝑴 _ {T}$ under spherical errors.

**Note.** Derived in the intervening paragraphs by evaluating the block-diagonal instrument cross-products and simplifying the 2SLS formula. Section 17.18 GMM Interpretation of Fixed Effects. Source passage: Ch_17/Ch_17.md, lines 945-961, 1018-1018; proof lines 963-1016; manuscript p. 621-622.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/SystemIV.lean#L11-L47)

---

### Definition (17.18 two-step system GMM estimator for fixed effects)

**Depends on:** Definition (17.9 fixed effects estimator)

**Statement.**
The 2SLS estimator is the appropriate GMM estimator when the equation error is serially uncorrelated and homoskedastic. If we use a two-step efficient weight matrix which allows for heteroskedasticity and serial correlation the GMM estimator is

$$
    \begin{aligned}
    \widehat{\beta} _ {\mathrm{gmm}} & =\left(\sum _ {t=1}^{T}\left(\sum _ {i=1}^{n} \dot{X} _ {i t} \dot{X} _ {i t}^{\prime}\right)\left(\sum _ {i=1}^{n} \dot{X} _ {i t} \dot{X} _ {i t}^{\prime} \mkern0mu \widehat{e} _ {i t}^{2}\right)^{-1}\left(\sum _ {i=1}^{n} \dot{X} _ {i t} \dot{X} _ {i t}^{\prime}\right)\right)^{-1} \cr
    & \times\left(\sum _ {t=1}^{T}\left(\sum _ {i=1}^{n} \dot{X} _ {i t} \dot{X} _ {i t}^{\prime}\right)\left(\sum _ {i=1}^{n} \dot{X} _ {i t} \dot{X} _ {i t}^{\prime} \mkern0mu \widehat{e} _ {i t}^{2}\right)^{-1}\left(\sum _ {i=1}^{n} \dot{X} _ {i t} \dot{Y} _ {i t}\right)\right)
    \end{aligned}
$$

where $\widehat{e} _ {i t}$ are the fixed effects residuals.

Notationally, this GMM estimator has been written for a balanced panel. For an unbalanced panel the sums over $i$ need to be replaced by sums over individuals observed during time period $t$. Otherwise no changes need to be made.

**Note (printed slip).** In the display for $\widehat{\beta} _ {\mathrm{gmm}}$, all six sums over individuals $i$ print upper limit $n$ instead of $N$.

**Note (addendum).** The text introduces $\widehat{\beta} _ {\mathrm{gmm}}$ as using a two-step weight matrix that 'allows for heteroskedasticity and serial correlation', but the displayed formula sums period-by-period over $t = 1, \ldots, T$ with weight matrix $\left(\sum _ i \dot{X} _ {it}\dot{X} _ {it}^{\prime} \mkern0mu \widehat{e} _ {it}^2\right)^{-1}$. That weight matrix is block-diagonal across $t$ and therefore accounts for heteroskedasticity only, not cross-period serial correlation.

**Note (addendum).** Mathematical completion: Beyond the addendum noting that the displayed period-by-period formula omits cross-period terms (and reading upper limit $N$ for printed $n$), two further $\text{fixed-}T$ properties are critical: (1) Even when the underlying idiosyncratic errors $\varepsilon _ {it}$ are conditionally serially uncorrelated ((17.26)), the *within-transformed* errors $\dot{\varepsilon} _ {it} = \varepsilon _ {it} - T^{-1}\sum _ {s=1}^{T}\varepsilon _ {is}$ are mechanically negatively correlated across $s \ne t$ ($\mathop{\mathrm{cov}}\nolimits[\dot{\varepsilon} _ {is}, \dot{\varepsilon} _ {it} \mid 𝑿 _ {i}] = -T^{-1}(\sigma _ {is}^{2} + \sigma _ {it}^{2}) + T^{-2}\sum _ {r=1}^{T}\sigma _ {ir}^{2} \ne 0$) and $𝔼[\dot{\varepsilon} _ {it}^{2} \mid 𝑿 _ {i}] = \frac{T - 2}{T}\sigma _ {it}^{2} + \frac{1}{T}\bar{\sigma} _ {i}^{2}$ ((17.57)), so the displayed block-diagonal weight matrix is *not* the efficient GMM weight matrix for $𝔼[\overline{𝑿} _ {i}^{\prime}(\dot{𝒀} _ {i} - \dot{𝑿} _ {i}\beta)] = 𝟎$ even under zero serial correlation of $\varepsilon _ {it}$! (2) To achieve genuine two-step GMM efficiency under heteroskedasticity and arbitrary serial correlation on a balanced panel (`Theorem 13.4`), one must invert the full individual-clustered covariance matrix $\widehat{\boldsymbol{\Omega}} _ {\mathrm{sys}} = N^{-1}\sum _ {i=1}^{N}\overline{𝑿} _ {i,-T}^{\prime}\widehat{\boldsymbol{\varepsilon}} _ {i,-T}\widehat{\boldsymbol{\varepsilon}} _ {i,-T}^{\prime}\overline{𝑿} _ {i,-T}$ after dropping one redundant time period when $T = 2$ (since at $T = 2$, $\dot{X} _ {i1}\widehat{\varepsilon} _ {i1} \equiv \dot{X} _ {i2}\widehat{\varepsilon} _ {i2}$ makes the full $2k \times 2k$ cluster covariance strictly singular; more generally, Chamberlain (1982) instruments $T - 1$ linearly independent first-differenced equations $\Delta 𝒀 _ {i} - \Delta 𝑿 _ {i}\beta$ with the full regressor history $𝑰 _ {T-1} \otimes \mathop{\mathrm{vec}}\nolimits(𝑿 _ {i})^{\prime}$ to exploit all $k T(T - 1)$ strict-exogeneity moments).

**Note.** Section 17.18 GMM Interpretation of Fixed Effects. Source passage: Ch_17/Ch_17.md, lines 1020-1031; manuscript p. 622.

**Note (references).** (1) Chamberlain, Gary (1982): “Multivariate regression models for panel data,” *Journal of Econometrics*, 18, 5-46. · [DOI 10.1016/0304-4076(82)90094-x](https://doi.org/10.1016/0304-4076%2882%2990094-x)

---

### Condition (17.19 identification condition for fixed effects model)

**Depends on:** Definition (17.8 within transformation and demeaning operators), Definition (17.9 fixed effects estimator)

**Regime.** i.i.d. individuals in the fixed effects regression model

**Statement.**
In any given sample the fixed effects estimator is only defined if $\sum _ {i=1}^{N} \dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i}$ is full rank. The population analog (when individuals are i.i.d.) is

$$
    𝔼\left[\dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i}\right]\gt0 . \qquad (17.54)
$$

Equation (17.54) is the identification condition for the fixed effects estimator. It requires that the regressor matrix is full-rank in expectation after application of the within transformation. The regressors cannot contain any variable which does not have time-variation at the individual level nor a set of regressors whose time-variation at the individual level is collinear.

**Note (addendum).** Mathematical completion: Well-posedness of (17.54) $𝑸 _ {T} := 𝔼[\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i}] \gt 𝟎$ requires $T \ge 2$ and finite second moments $𝔼\Vert 𝑿 _ {i}\Vert^{2} \lt \infty$ (since $\Vert\dot{𝑿} _ {i}\Vert _ {\mathrm{F}}^{2} = \mathop{\mathrm{tr}}\nolimits(𝑿 _ {i}^{\prime}𝑴 _ {i}𝑿 _ {i}) \le \mathop{\mathrm{tr}}\nolimits(𝑿 _ {i}^{\prime}𝑿 _ {i}) = \Vert 𝑿 _ {i}\Vert _ {\mathrm{F}}^{2}$ guarantees $𝔼\Vert\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i}\Vert \lt \infty$). Because $c^{\prime}𝑸 _ {T}c = 𝔼[\Vert\dot{𝑿} _ {i}c\Vert^{2}]$ for every $c \in ℝ^{k}$, (17.54) holds if and only if for every $c \in ℝ^{k} \setminus \lbrace 𝟎\rbrace$, $ℙ(\dot{𝑿} _ {i}c = 𝟎) \lt 1$, i.e. with positive probability $X _ {it}^{\prime}c$ is non-constant across $t \in \lbrace1, \dots, T\rbrace$. Combined with (17.17) $𝔼[X _ {is}\varepsilon _ {it}] = 0$ ($\forall s, t$, with $𝔼[\varepsilon _ {it}^{2}] \lt \infty$), (17.22) gives $𝔼[\dot{𝑿} _ {i}^{\prime}\dot{𝒀} _ {i}] = 𝑸 _ {T}\beta + 𝔼[\dot{𝑿} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i}] = 𝑸 _ {T}\beta$, uniquely identifying $\beta = 𝑸 _ {T}^{-1}𝔼[\dot{𝑿} _ {i}^{\prime}\dot{𝒀} _ {i}]$; moreover, under i.i.d. sampling across $i$, `Theorem 6.1` and continuity of the minimum eigenvalue $\lambda _ {\min}$ (`Theorem 6.6`) imply $ℙ(\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} \gt 𝟎) \to 1$ as $N \to \infty$.

**Note.** Section 17.19 Identification in the Fixed Effects Model. Source passage: Ch_17/Ch_17.md, lines 1041-1047; manuscript p. 622.

---

### Assumption 17.2

**Depends on:** Definition (17.7 fixed effect model), Definition 17.1, Definition (17.8 within transformation and demeaning operators)

**Regime.** balanced panel with T >= 2 fixed; i.i.d. individuals; strict exogeneity E[X\_{is} varepsilon\_{it}] = 0; positive definite E[\dot{X}\_i' \dot{X}\_i]; finite fourth moments of varepsilon\_{it} and X\_{it}

**Statement.**
**Assumption 17.2**

1. $Y _ {i t}=X _ {i t}^{\prime} \beta+u _ {i}+\varepsilon _ {i t}$ for $i=1, \ldots, N$ and $t=1, \ldots, T$ with $T \geq 2$.
2. The variables $\left(\boldsymbol{\varepsilon} _ {i}, 𝑿 _ {i}\right), i=1, \ldots, N$, are independent and identically distributed.
3. $𝔼\left[X _ {i s} \varepsilon _ {i t}\right]=0$ for all $s=1, \ldots, T$.
4. $𝑸 _ {T}=𝔼\left[\dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i}\right]\gt0$.
5. $𝔼\left[\varepsilon _ {i t}^{4}\right]\lt\infty$.
6. $𝔼\left\Vert X _ {i t}\right\Vert^{4}\lt\infty$.

**Note (addendum).** Mathematical completion: Two structural features of `Assumption 17.2` are essential for Lean 4 formalization: (1) *Complete absence of assumptions on* $u _ {i}$: part 2 requires i.i.d. $(\boldsymbol{\varepsilon} _ {i}, 𝑿 _ {i})$ across $i = 1, \dots, N$ without requiring $u _ {i}$ to be i.i.d., independent across $i$, or even integrable, because $𝑴 _ {i}𝟏 _ {i}u _ {i} = 𝟎$ eliminates $u _ {i}$ algebraically from $\dot{𝒀} _ {i} = \dot{𝑿} _ {i}\beta + \dot{\boldsymbol{\varepsilon}} _ {i}$ before probability limits are taken! (2) *Moment bounds via Minkowski and Cauchy–Schwarz*: Under parts 5–6 ($𝔼[\varepsilon _ {it}^{4}] \lt \infty$ and $𝔼\Vert X _ {it}\Vert^{4} \lt \infty$ for $t = 1, \dots, T$), Jensen's inequality gives $𝔼\Vert\bar{X} _ {i}\Vert^{4} \le T^{-1}\sum _ {t=1}^{T}𝔼\Vert X _ {it}\Vert^{4} \lt \infty$ and $𝔼\Vert\dot{X} _ {it}\Vert^{4} \le 8(𝔼\Vert X _ {it}\Vert^{4} + 𝔼\Vert\bar{X} _ {i}\Vert^{4}) \lt \infty$, whence Cauchy–Schwarz yields both $𝔼\Vert\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i}\Vert _ {\mathrm{F}}^{2} \lt \infty$ and $𝔼\Vert\dot{𝑿} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i}\Vert^{2} \le T\sum _ {t=1}^{T}(𝔼\Vert\dot{X} _ {it}\Vert^{4})^{1/2}(𝔼[\varepsilon _ {it}^{4}])^{1/2} \lt \infty$ (ensuring $\boldsymbol{\Omega} _ {T}$ is finite and symmetric positive semidefinite). Note that `Theorem 17.2` itself holds under the weaker second-moment conditions $𝔼\Vert X _ {it}\Vert^{2} \lt \infty$ and $𝔼\Vert\dot{𝑿} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i}\Vert^{2} \lt \infty$, whereas fourth moments in parts 5–6 additionally guarantee consistency of the cluster-robust covariance estimator $N\widehat{𝑽} _ {\mathrm{fe}}^{\mathrm{cluster}} \xrightarrow{p} 𝑽 _ {\beta}$ ((17.38)).

**Note.** Section 17.20 Asymptotic Distribution of Fixed Effects Estimator. Source passage: Ch_17/Ch_17.md, lines 1055-1062; manuscript p. 623.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/PanelLimits.lean#L230-L243)

---

### Theorem 17.2

**Depends on:** Assumption 17.2, Definition (17.9 fixed effects estimator), Theorem 6.3

**Regime.** N -> infinity with T >= 2 fixed; inherited: Assumption 17.2

**Delivers.** sqrt(N)-asymptotic normality of the fixed effects estimator with cluster-sandwich asymptotic variance Q_T^{-1} Omega_T Q_T^{-1}

**Statement.**
**Theorem 17.2** Under Assumption 17.2, as $N \rightarrow \infty, \sqrt{N}\left(\widehat{\beta} _ {\mathrm{fe}}-\beta\right) \xrightarrow[d]{ } \mathrm{N}\left(0, 𝑽 _ {\boldsymbol{\beta}}\right)$ where $𝑽 _ {\beta}=𝑸 _ {T}^{-1} \Omega _ {T} 𝑸 _ {T}^{-1}$ and $\Omega _ {T}=𝔼\left[\dot{𝑿} _ {i}^{\prime} \boldsymbol{\varepsilon} _ {i} \boldsymbol{\varepsilon} _ {i}^{\prime} \dot{𝑿} _ {i}\right]$.

**Proof.**
We now prove Theorem 17.2. The assumptions imply that the variables $\left(\dot{𝑿} _ {i}, \boldsymbol{\varepsilon} _ {i}\right)$ are i.i.d. across $i$ and have finite fourth moments. Thus by the WLLN

$$
    \frac{1}{N} \sum _ {i=1}^{N} \dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i} \underset{p}{\longrightarrow} 𝔼\left[\dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i}\right]=𝑸 _ {T} .
$$

Assumption 17.2.3 implies

$$
    𝔼\left[\dot{𝑿} _ {i}^{\prime} \boldsymbol{\varepsilon} _ {i}\right]=\sum _ {t=1}^{T} 𝔼\left[\dot{X} _ {i t} \varepsilon _ {i t}\right]=\sum _ {t=1}^{T} 𝔼\left[X _ {i t} \varepsilon _ {i t}\right]-\sum _ {t=1}^{T} \sum _ {j=1}^{T} 𝔼\left[X _ {i j} \varepsilon _ {i t}\right]=0
$$

so they are mean zero. Assumptions 17.2.5 and 17.2.6 imply that $\dot{𝑿} _ {i}^{\prime} \boldsymbol{\varepsilon} _ {i}$ has a finite covariance matrix $\Omega _ {T}$. The assumptions for the CLT (Theorem 6.3) hold, thus

$$
    \frac{1}{\sqrt{N}} \sum _ {i=1}^{N} \dot{𝑿} _ {i}^{\prime} \boldsymbol{\varepsilon} _ {i} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, \Omega _ {T}\right) .
$$

Together we find

$$
    \sqrt{N}\left(\widehat{\beta} _ {\mathrm{fe}}-\beta\right)=\left(\frac{1}{N} \sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i}\right)^{-1}\left(\frac{1}{\sqrt{N}} \sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \boldsymbol{\varepsilon} _ {i}\right) \xrightarrow[d]{ } 𝑸 _ {T}^{-1} \mathrm{\nobreakspace N}\left(0, \Omega _ {T}\right)=\mathrm{N}\left(0, 𝑽 _ {\beta}\right)
$$

as stated.

**Note (printed slip).** In the proof's expansion of $𝔼[\dot{𝑿} _ {i}^{\prime} \boldsymbol{\varepsilon} _ {i}]$, the double sum $-\sum _ {t=1}^{T} \sum _ {j=1}^{T} 𝔼[X _ {i j} \varepsilon _ {i t}]$ omits the factor ${1}/T$ from $\bar{X} _ i = T^{-1} \sum _ {j=1}^T X _ {ij}$ (each term is zero by Assumption 17.2.3, so the result is unaffected).

**Note (addendum).** Mathematical completion (rigorous verification of WLLN, CLT, invertibility w.p.a. 1, and Slutsky steps): Under `Assumption 17.2`, let $𝑾 _ {i} := (\boldsymbol{\varepsilon} _ {i}, 𝑿 _ {i})$ ($i = 1, \dots, N$), which are i.i.d. random elements in $ℝ^{T} \times ℝ^{T \times k}$. Since $𝑴 _ {T} = 𝑰 _ {T} - T^{-1}𝟏 _ {T}𝟏 _ {T}^{\prime}$ is a fixed Borel-measurable linear map, $\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i}$ and $𝒈 _ {i} := \dot{𝑿} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i}$ are i.i.d. across $i = 1, \dots, N$. By Cauchy–Schwarz and parts 5–6 of `Assumption 17.2`, $𝔼\Vert\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i}\Vert _ {\mathrm{F}} \le \sum _ {t=1}^{T}𝔼\Vert X _ {it}\Vert^{2} \lt \infty$ and $𝔼\Vert 𝒈 _ {i}\Vert^{2} \le T\sum _ {t=1}^{T}(𝔼\Vert\dot{X} _ {it}\Vert^{4})^{1/2}(𝔼[\varepsilon _ {it}^{4}])^{1/2} \lt \infty$, so $\boldsymbol{\Omega} _ {T} = 𝔼[𝒈 _ {i}𝒈 _ {i}^{\prime}]$ is finite and symmetric positive semidefinite. By Khinchine's WLLN (`Theorem 6.1`), $\widehat{𝑸} _ {N} := N^{-1}\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} \xrightarrow{p} 𝑸 _ {T}$; since $𝑸 _ {T} \gt 𝟎$ (part 4) and the matrix inverse is continuous on the open cone of symmetric positive definite matrices, `Theorem 6.6` implies $ℙ(\widehat{𝑸} _ {N} \gt 𝟎) \to 1$ and $\widehat{𝑸} _ {N}^{-1} \xrightarrow{p} 𝑸 _ {T}^{-1}$. Using part 3 ((17.17)), $𝔼[𝒈 _ {i}] = \sum _ {t=1}^{T}𝔼[X _ {it}\varepsilon _ {it}] - T^{-1}\sum _ {t=1}^{T}\sum _ {j=1}^{T}𝔼[X _ {ij}\varepsilon _ {it}] = 𝟎$ (restoring the omitted $T^{-1}$ factor in the proof's display), so the multivariate Lindeberg–Lévy CLT (`Theorem 6.3`) yields $N^{-1/2}\sum _ {i=1}^{N}𝒈 _ {i} \xrightarrow{d} \mathrm{N}(𝟎, \boldsymbol{\Omega} _ {T})$ (a possibly degenerate Gaussian supported on $\mathop{\mathrm{col}}\nolimits(\boldsymbol{\Omega} _ {T})$ if $\boldsymbol{\Omega} _ {T}$ is singular; nonsingular Gaussian inference additionally requires $\boldsymbol{\Omega} _ {T} \gt 𝟎$). Combining $\widehat{𝑸} _ {N}^{-1} \xrightarrow{p} 𝑸 _ {T}^{-1}$ with $N^{-1/2}\sum _ {i=1}^{N}𝒈 _ {i} \xrightarrow{d} \mathrm{N}(𝟎, \boldsymbol{\Omega} _ {T})$ via Slutsky's theorem (`Theorem 6.7` / `hansen_2022_probabilitystatistics :: Theorem 8.7`) on the event $\lbrace\widehat{𝑸} _ {N} \gt 𝟎\rbrace$ (using $𝑴 _ {T}𝟏 _ {T}u _ {i} = 𝟎$ to eliminate $u _ {i}$ identically without any assumptions on $u _ {i}$) yields $\sqrt{N}(\widehat{\beta} _ {\mathrm{fe}} - \beta) \xrightarrow{d} \mathrm{N}(𝟎, 𝑸 _ {T}^{-1}\boldsymbol{\Omega} _ {T}𝑸 _ {T}^{-1})$. *Counterexample if part 3 is weakened to contemporaneous exogeneity*: As shown in `Definition 17.1`, for $T = 2$ with $(X _ {i1}, \varepsilon _ {i1}, \varepsilon _ {i2}) \sim \mathrm{N}(𝟎, 𝑰 _ {3})$ and $X _ {i2} = \varepsilon _ {i1}$, $𝔼[X _ {it}\varepsilon _ {it}] = 0$ holds for $t = 1, 2$ yet $\widehat{\beta} _ {\mathrm{fe}} - \beta \xrightarrow{p} -1/2 \ne 0$.

**Note.** Proved in running text following the discussion of Assumption 17.2 ('We now prove Theorem 17.2.'). Section 17.20 Asymptotic Distribution of Fixed Effects Estimator. Source passage: Ch_17/Ch_17.md, lines 1066-1066; proof lines 1082-1106; manuscript p. 623.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/PanelLimits.lean#L426-L454). Also: [`theorem_17_2_second_moments`](../../../lean/Hansen_METRICS/Ch17/PanelLimits.lean#L488-L531), [`theorem_17_2`](../../../lean/Hansen_METRICS/Ch17/PanelLimits.lean#L360-L402)

---

### Definition (17.21 selection indicators and unbalanced within operator)

**Depends on:** Definition (17.2 balanced and unbalanced panel data), Definition (17.8 within transformation and demeaning operators), Definition (17.9 fixed effects estimator)

**Statement.**
Think of an unbalanced panel as a shortened version of an idealized balanced panel where the shortening is due to "missing" observations due to random selection. Thus suppose that the underlying (potentially latent) variables are $𝒀 _ {i}=\left(Y _ {i 1}, \ldots, Y _ {i T}\right)^{\prime}$ and $𝑿 _ {i}=\left(X _ {i 1}, \ldots, X _ {i T}\right)^{\prime}$. Let $𝒔 _ {i}=\left(s _ {i 1}, \ldots, s _ {i T}\right)^{\prime}$ be a vector of selection indicators, meaning that $s _ {i t}=1$ if the time period $t$ is observed for individual $i$ and $s _ {i t}=0$ otherwise. Then we can describe the estimators algebraically as follows.

Let $𝑺 _ {i}=\mathop{\mathrm{diag}}\nolimits\left(𝒔 _ {i}\right)$ and $𝑴 _ {i}=𝑺 _ {i}-𝒔 _ {i}\left(𝒔 _ {i}^{\prime} 𝒔 _ {i}\right)^{-1} 𝒔 _ {i}^{\prime}$, which is idempotent. The within transformations can be written as $\dot{𝒀} _ {i}=𝑴 _ {i} 𝒀 _ {i}$ and $\dot{𝑿} _ {i}=𝑴 _ {i} 𝑿 _ {i}$. They have the property that if $s _ {i t}=0$ (so that time period $t$ is missing) then the $t^{\text {th }}$ element of $\dot{𝒀} _ {i}$ and the $t^{\text {th }}$ row of $\dot{𝑿} _ {i}$ are all zeros. The missing observations have been replaced by zeros. Consequently, they do not appear in matrix products and sums.

The fixed effects estimator of $\beta$ based on the observed sample is

$$
    \widehat{\beta} _ {\mathrm{fe}}=\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \dot{𝒀} _ {i}\right) .
$$

Centered and normalized,

$$
    \sqrt{N}\left(\widehat{\beta} _ {\mathrm{fe}}-\beta\right)=\left(\frac{1}{N} \sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i}\right)^{-1}\left(\frac{1}{\sqrt{N}} \sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \boldsymbol{\varepsilon} _ {i}\right) .
$$

Notationally this appears to be identical to the case of a balanced panel but the difference is that the within operator $𝑴 _ {i}$ incorporates the sample selection induced by the unbalanced panel structure.

**Note (addendum).** Mathematical completion: Well-posedness of $𝑴 _ {i} = 𝑺 _ {i} - 𝒔 _ {i}(𝒔 _ {i}^{\prime}𝒔 _ {i})^{-1}𝒔 _ {i}^{\prime}$ on $ℝ^{T}$ requires $T _ {i} := 𝒔 _ {i}^{\prime}𝒔 _ {i} = \sum _ {t=1}^{T} s _ {it} \ge 1$ (if $T _ {i} = 0$, one sets $𝑴 _ {i} := 𝟎$ via the Moore–Penrose pseudoinverse $(0)^{+} = 0$; if $T _ {i} = 1$, $𝑴 _ {i} = 𝑺 _ {i} - 𝑺 _ {i} = 𝟎$). Because $s _ {it} \in \lbrace0, 1\rbrace$ satisfies $s _ {i t}^{2} = s _ {i t}$, the diagonal matrix $𝑺 _ {i} = \mathop{\mathrm{diag}}\nolimits(𝒔 _ {i})$ satisfies $𝑺 _ {i}^{\prime} = 𝑺 _ {i}$, $𝑺 _ {i}^{2} = 𝑺 _ {i}$, and $𝑺 _ {i}𝒔 _ {i} = 𝒔 _ {i}$, whence direct multiplication verifies symmetry $𝑴 _ {i}^{\prime} = 𝑴 _ {i}$, idempotence $𝑴 _ {i}^{2} = 𝑺 _ {i}^{2} - T _ {i}^{-1}𝑺 _ {i}𝒔 _ {i}𝒔 _ {i}^{\prime} - T _ {i}^{-1}𝒔 _ {i}𝒔 _ {i}^{\prime}𝑺 _ {i} + T _ {i}^{-2}𝒔 _ {i}(𝒔 _ {i}^{\prime}𝒔 _ {i})𝒔 _ {i}^{\prime} = 𝑺 _ {i} - T _ {i}^{-1}𝒔 _ {i}𝒔 _ {i}^{\prime} = 𝑴 _ {i}$, individual-effect annihilation $𝑴 _ {i}𝟏 _ {T} = 𝒔 _ {i} - 𝒔 _ {i}T _ {i}^{-1}(𝒔 _ {i}^{\prime}𝟏 _ {T}) = 𝟎$ (since $𝒔 _ {i}^{\prime}𝟏 _ {T} = T _ {i}$), missing-row annihilation $𝑴 _ {i} = 𝑺 _ {i}𝑴 _ {i}𝑺 _ {i}$ (so latent unobserved values $(Y _ {i t}, X _ {i t})$ when $s _ {i t} = 0$ multiply ${0}$ and never enter $\dot{𝒀} _ {i}$ or $\dot{𝑿} _ {i}$!), and $\mathop{\mathrm{rank}}\nolimits(𝑴 _ {i}) = \mathop{\mathrm{tr}}\nolimits(𝑴 _ {i}) = \max(T _ {i} - 1, 0)$.

**Note.** Section 17.21 Asymptotic Distribution for Unbalanced Panels. Source passage: Ch_17/Ch_17.md, lines 1112-1128; manuscript p. 624-625.

---

[Previous part](part_04.md) · [Next part](part_06.md)
