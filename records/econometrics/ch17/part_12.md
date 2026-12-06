[Econometrics: records](../README.md) / [`ch17`](../ch17.md) / part 12 of 12

### Definition 17.2

**Depends on:** Definition (17.36 dynamic panel autoregression model)

**Statement.**
**Definition 17.2** The regressor $X _ {i t}$ is **predetermined** for the error $\varepsilon _ {i t}$ if

$$
    𝔼\left[X _ {i, t-s} \varepsilon _ {i t}\right]=0 \qquad (17.98)
$$

for all $s \geq 0$.

**Note (addendum).** Mathematical completion: Well-posedness of (17.98) requires $𝔼\Vert X _ {i,t-s}\varepsilon _ {it}\Vert \lt \infty$ (implied by $𝔼\Vert X _ {i,t-s}\Vert^{2} \lt \infty$ and $𝔼[\varepsilon _ {it}^{2}] \lt \infty$) for all $1 \le t - s \le t \le T$ ($s \ge 0$). `Definition 17.2` sits strictly between strict exogeneity (`Definition 17.1`, which requires $𝔼[X _ {i,t-s}\varepsilon _ {it}] = 𝟎$ for **all integers $s \in ℤ$**, including future leads $s \lt 0$ where $t - s \gt t$) and endogeneity ($𝔼[X _ {it}\varepsilon _ {it}] \ne 𝟎$ at $s = 0$): under `Definition 17.2`, $\text{period-}t$ shocks $\varepsilon _ {it}$ are orthogonal to past and current regressors $(X _ {i1}, \dots, X _ {it})$ ($s \ge 0$) *but may feed back arbitrarily into future regressors* $(X _ {i,t+1}, \dots, X _ {iT})$ ($𝔼[X _ {i,t+1}\varepsilon _ {it}] \ne 𝟎$, $s = -1$). Notice the one-lag shift relative to endogenous regressors: in first differences $\Delta\varepsilon _ {it} = \varepsilon _ {it} - \varepsilon _ {i,t-1}$, a predetermined regressor has $𝔼[X _ {it}\Delta\varepsilon _ {it}] = -𝔼[X _ {it}\varepsilon _ {i,t-1}] \ne 𝟎$ (invalidating $X _ {i t}$) while **once-lagged $X _ {i,t-1}$ is valid** ($𝔼[X _ {i,t-1}\Delta\varepsilon _ {it}] = 𝔼[X _ {i,t-1}\varepsilon _ {it}] - 𝔼[X _ {i,t-1}\varepsilon _ {i,t-1}] = 𝟎 - 𝟎 = 𝟎$ by $s = 1$ and $s = 0$ of (17.98)!), whereas if $X _ {i t}$ is *contemporaneously endogenous* ($𝔼[X _ {it}\varepsilon _ {it}] \ne 𝟎$, $𝔼[X _ {i,t-s}\varepsilon _ {it}] = 𝟎$ only for $s \ge 1$, as with $Y _ {i,t-1}$ where $W _ {i t} := Y _ {i,t-1}$ is predetermined!), valid instruments for $\Delta X _ {it}$ must start one lag deeper at $X _ {i,t-2}$!

**Note.** Section 17.41 Dynamic Panels with Predetermined Regressors. Source passage: Ch_17/Ch_17.md, lines 2080-2086; manuscript p. 645.

---

### Definition (17.41 Arellano-Bond GMM instrument matrix with predetermined regressors)

**Depends on:** Definition (17.39 Arellano-Bond one-step and two-step GMM estimators), Definition 17.2

**Statement.**
To solve the correlation problem we can use instruments for $\Delta X _ {i t}$. A valid instrument is $X _ {i, t-1}$ because it is generally correlated with $\Delta X _ {i t}$ yet uncorrelated with $\Delta \varepsilon _ {i t}$. Indeed, for any $s \geq 1$

$$
    𝔼\left[X _ {i, t-s} \Delta \varepsilon _ {i t}\right]=𝔼\left[X _ {i, t-s} \varepsilon _ {i t}\right]-𝔼\left[X _ {i, t-s} \varepsilon _ {i, t-1}\right]=0 .
$$

Consequently, Arellano and Bond (1991) recommend the instrument set $\left(X _ {i 1}, X _ {i 2}, \ldots, X _ {i t-1}\right)$. When the number of time periods is large it is advised to limit the number of instrument lags to avoid the many weak instruments problem.

Algebraically, GMM estimation is the same as the estimators described in Section 17.39, except that the instrument matrix (17.89) is modified to

$$
    𝒁 _ {i}=\left[\begin{array}{cccc}
    {\left[Y _ {i 1}, \ldots, Y _ {i p}, X _ {i 1}^{\prime}, . ., X _ {i, p+1}^{\prime}\right]} & 0 & & 0 \cr
    0 & {\left[Y _ {i 1}, \ldots, Y _ {i, p+1}, X _ {i 1}^{\prime}, . ., X _ {i, p+2}^{\prime}\right]} & & 0 \cr
    & & \ddots & \cr
    0 & 0 & & {\left[Y _ {i 1}, \ldots, Y _ {i, T-2}, X _ {i 1}^{\prime}, . ., X _ {i, T-1}^{\prime}\right]}
    \end{array}\right] . \qquad (17.99)
$$

The method generalizes to handle multiple lags of the predetermined regressors. To see this, write the model explicitly as

$$
    Y _ {i t}=\alpha _ {1} Y _ {i, t-1}+\cdots+\alpha _ {p} Y _ {i, t-p}+X _ {i t}^{\prime} \beta _ {1}+\cdots+X _ {i, t-q}^{\prime} \beta _ {q}+u _ {i}+\varepsilon _ {i t} .
$$

In first differences the model is

$$
    \Delta Y _ {i t}=\alpha _ {1} \Delta Y _ {i, t-1}+\cdots+\alpha _ {p} \Delta Y _ {i, t-p}+\Delta X _ {i t}^{\prime} \beta _ {1}+\cdots+\Delta X _ {i, t-q}^{\prime} \beta _ {q}+\Delta \varepsilon _ {i t} .
$$

A sufficient set of instruments for the regressors are $\left(X _ {i t-1}, \Delta X _ {i, t-1}, \ldots, \Delta X _ {i, t-q}\right)$ or equivalently $\left(X _ {i, t-1}, X _ {i, t-2}, \ldots, X _ {i, t-q-1}\right)$.

**Referenced equations:**

$$
    𝒁 _ {i}=\left[\begin{array}{cccc}
    {\left[Y _ {i 1}, \ldots, Y _ {i p}, \Delta X _ {i, p+2}^{\prime}\right]} & 0 & & 0 \cr
    0 & {\left[Y _ {i 1}, \ldots, Y _ {i, p+1}, \Delta X _ {i, p+3}^{\prime}\right]} & & 0 \cr
    & & \ddots & \cr
    0 & 0 & & {\left[Y _ {i 1}, Y _ {i 2}, \ldots, Y _ {i, T-2}, \Delta X _ {i, T}^{\prime}\right]}
    \end{array}\right] . \qquad (17.89)
$$

**Note (addendum).** Mathematical completion: (1) *Exact dimension and column count of (17.99)*: In (17.99) ($t = p + 2, \dots, T$), row $r = t - p - 1 \in \lbrace1, \dots, T - p - 1\rbrace$ contains $(t - 2)$ lagged $Y$ instruments $(Y _ {i1}, \dots, Y _ {i,t-2})$ plus $(t - 1)k$ predetermined $X$ instruments $(X _ {i1}^{\prime}, \dots, X _ {i,t-1}^{\prime})$ (provided (17.98) holds for $s \ge 0$ and level errors $\varepsilon _ {it}$ are serially uncorrelated across $t$), so $𝒁 _ {i}$ in (17.99) has dimension $(T - p - 1) \times \ell _ {\mathrm{pred}}$ with $\ell _ {\mathrm{pred}} = \sum _ {t=p+2}^{T}[(t - 2) + k(t - 1)] = \frac{(T - 2)(T - 1) - p(p - 1)}{2} + k\frac{(T - 1)T - p(p + 1)}{2}$. (2) *Column-space equivalence in the distributed-lag model*: For the $q$-lag model $Y _ {it} = \sum _ {j=1}^{p}\alpha _ {j}Y _ {i,t-j} + \sum _ {m=0}^{q} X _ {i,t-m}^{\prime}\beta _ {m+1} + u _ {i} + \varepsilon _ {it}$ (note: the text indexes $\beta _ {1}$ on $X _ {i t}$ through $\beta _ {q}$ on $X _ {i,t-q}$, which has $q + 1$ lag terms $m = 0, \dots, q$, or $q$ terms if starting at $X _ {i,t-1}$ as in Section 17.44!), the two instrument tuples $(X _ {i,t-1}^{\prime}, \Delta X _ {i,t-1}^{\prime}, \dots, \Delta X _ {i,t-q}^{\prime})$ and $(X _ {i,t-1}^{\prime}, X _ {i,t-2}^{\prime}, \dots, X _ {i,t-q-1}^{\prime})$ are related by an invertible lower-bidiagonal block matrix of determinant ${\pm 1}$ ($\Delta X _ {i,t-m} = X _ {i,t-m} - X _ {i,t-m-1}$) and therefore generate the **exact same instrument subspace** (requiring $T \ge \max(p, q) + 2$, where $(\Delta X _ {i,t-1}^{\prime}, \dots, \Delta X _ {i,t-q}^{\prime})$ act as included exogenous regressors for themselves because $𝔼[\Delta X _ {i,t-m}\Delta\varepsilon _ {it}] = 𝟎$ for every $m \ge 1$ under `Definition 17.2`, while $X _ {i,t-1}$ instruments the sole endogenous difference $\Delta X _ {it}$—or if using the full Arellano–Bond GMM stack (17.99) on $t = \max(p, q + 1) + 1, \dots, T$, all available lags $(X _ {i1}^{\prime}, \dots, X _ {i,t-1}^{\prime})$ remain valid!).

**Note.** Section 17.41 Dynamic Panels with Predetermined Regressors. Source passage: Ch_17/Ch_17.md, lines 2109-2126, 2136-2148; manuscript p. 645-646.

**Note (references).** (1) Arellano, Manuel and Stephen Bond (1991): “Some tests of specification for panel data: Monte Carlo evidence and an application to employment equations,” *Review of Economic Studies*, 58, 277-297. · [DOI 10.2307/2297968](https://doi.org/10.2307/2297968)

---

### Result (17.42 Blundell-Bond initial-condition orthogonality for level equation)

**Depends on:** Definition (17.36 dynamic panel autoregression model), Result (17.36 stationary representation and conditional moments of panel AR(1))

**Regime.** panel AR(1) model (17.82) with serially uncorrelated varepsilon\_{it} uncorrelated with u_i and initial-condition mean-stationarity orthogonality (17.101)

**Delivers.** orthogonality E[Delta Y\_{i,t-1} u_i] = 0 in (17.100) validating lagged differences as level-equation instruments

**Statement.**

$$
    𝔼\left[\Delta Y _ {i t-1} u _ {i}\right]=0 . \qquad (17.100)
$$

Blundell and Bond (1998) show that a sufficient condition for (17.100) is

$$
    𝔼\left[\left(Y _ {i 1}-\frac{u _ {i}}{1-\alpha}\right) u _ {i}\right]=0 . \qquad (17.101)
$$

Recall that $u _ {i} /(1-\alpha)$ is the conditional mean of $Y _ {i t}$ under stationarity. Condition (17.101) states that the deviation of the initial condition $Y _ {i 1}$ from this conditional mean is uncorrelated with the individual effect $u _ {i}$. Condition (17.101) is implied by stationarity but is somewhat weaker.

**Referenced equations:**

$$
    Y _ {i t}=\alpha Y _ {i, t-1}+u _ {i}+\varepsilon _ {i t} \qquad (17.82)
$$

$$
    \Delta Y _ {i t}=\alpha _ {1} \Delta Y _ {i, t-1}+\alpha _ {2} \Delta Y _ {i, t-2}+\cdots+\alpha _ {p} \Delta Y _ {i, t-p}+\Delta X _ {i t}^{\prime} \beta+\Delta \varepsilon _ {i t} . \qquad (17.87)
$$

**Proof.**
To see that (17.101) implies (17.100), by applying recursion to (17.87) we find that

$$
    \Delta Y _ {i, t-1}=\alpha^{t-3} \Delta Y _ {i 2}+\sum _ {j=0}^{t-3} \alpha^{j} \Delta \varepsilon _ {i, t-1-j} .
$$

Also,

$$
    \Delta Y _ {i 2}=(\alpha-1) Y _ {i 1}+u _ {i}+\varepsilon _ {i 2}=(\alpha-1)\left(Y _ {i 1}-\frac{u _ {i}}{1-\alpha}\right)+\varepsilon _ {i 2} .
$$

Hence

$$
    \begin{aligned}
    𝔼\left[\Delta Y _ {i, t-1} u _ {i}\right] & =𝔼\left[\left(\alpha^{t-3}(\alpha-1)\left(Y _ {i 1}-\frac{u _ {i}}{1-\alpha}\right)+\alpha^{t-3} \varepsilon _ {i 2}+\sum _ {j=0}^{t-3} \alpha^{j} \Delta \varepsilon _ {i, t-1-j}\right) u _ {i}\right] \cr
    & =\alpha^{t-3}(\alpha-1) 𝔼\left[\left(Y _ {i 1}-\frac{u _ {i}}{1-\alpha}\right) u _ {i}\right] \cr
    & =0
    \end{aligned}
$$

under (17.101), as claimed.

**Note (addendum).** Mathematical completion (correction of printed summation index $t - 3 \to t - 4$ and sharp interpretation of (17.101)): Assume (17.82) $Y _ {it} = \alpha Y _ {i,t-1} + u _ {i} + \varepsilon _ {it}$ for $t = 2, \dots, T$ ($T \ge 3$, ${\alpha \ne 1}$ so $(1 - \alpha)^{-1}u _ {i}$ is defined) with finite second moments $𝔼[Y _ {i1}^{2} + u _ {i}^{2} + \varepsilon _ {it}^{2}] \lt \infty$ and $𝔼[u _ {i}\varepsilon _ {is}] = 0$ for all $s = 2, \dots, T$. **Printed summation-limit correction in the proof**: In both displays of the proof (lines 2917 and 2930), the backward recursion for $\Delta Y _ {i,t-1}$ ($t \ge 3$) prints upper summation limit $t - 3$ instead of **$t - 4$**! Indeed, at $t = 3$ we have $\Delta Y _ {i,t-1} = \Delta Y _ {i2} = \alpha^{0}\Delta Y _ {i2} + 0$ (whereas $\sum _ {j=0}^{3-3}\alpha^{j}\Delta\varepsilon _ {i,2-j} = \Delta\varepsilon _ {i2}$ is extraneous and undefined at $\varepsilon _ {i1}$ if only $Y _ {i1}$ is given!), and at $t = 4$ we have $\Delta Y _ {i3} = \alpha\Delta Y _ {i2} + \Delta\varepsilon _ {i3} = \alpha^{1}\Delta Y _ {i2} + \sum _ {j=0}^{0}\alpha^{j}\Delta\varepsilon _ {i,3-j}$. By induction on $t \ge 3$ using $\Delta Y _ {is} = \alpha\Delta Y _ {i,s-1} + \Delta\varepsilon _ {is}$ for $s = 3, \dots, t - 1$, the **exact** identity for all $t \ge 3$ is $\Delta Y _ {i,t-1} = \alpha^{t-3}\Delta Y _ {i2} + \sum _ {j=0}^{t-4}\alpha^{j}\Delta\varepsilon _ {i,t-1-j}$ (interpreting the empty sum $\sum _ {j=0}^{-1}$ at $t = 3$ as ${0}$). Substituting $\Delta Y _ {i2} = (\alpha - 1)(Y _ {i1} - \frac{u _ {i}}{1 - \alpha}) + \varepsilon _ {i2}$ gives $\Delta Y _ {i,t-1} = \alpha^{t-3}(\alpha - 1)(Y _ {i1} - \frac{u _ {i}}{1 - \alpha}) + \alpha^{t-3}\varepsilon _ {i2} + \sum _ {j=0}^{t-4}\alpha^{j}(\varepsilon _ {i,t-1-j} - \varepsilon _ {i,t-2-j})$, where every $\varepsilon$ index lies in $\lbrace2, \dots, t - 1\rbrace$; taking expectations after multiplying by $u _ {i}$ and using $𝔼[\varepsilon _ {is}u _ {i}] = 0$ ($2 \le s \le t - 1$) yields $𝔼[\Delta Y _ {i,t-1}u _ {i}] = \alpha^{t-3}(\alpha - 1)𝔼[(Y _ {i1} - \frac{u _ {i}}{1 - \alpha})u _ {i}] = 0$ under (17.101), proving (17.100)! Note *why* (17.101) is strictly weaker than full covariance stationarity (Blundell and Bond (1998, Assumption (B))): writing $Y _ {i1} = \frac{u _ {i}}{1 - \alpha} + d _ {i1}$, (17.101) requires only **mean-stationarity orthogonality** $𝔼[d _ {i1}u _ {i}] = 0$ while allowing $\mathop{\mathrm{var}}\nolimits(d _ {i1})$ to differ arbitrarily from the stationary variance $\sigma _ {\varepsilon}^{2}/(1 - \alpha^{2})$ (for example, initial variance far from steady state after a common shock, provided initial deviations $d _ {i1}$ are uncorrelated with permanent heterogeneity $u _ {i}$; conversely, if $Y _ {i1} = 0$ identically while $\sigma _ {u}^{2} \gt 0$, then $𝔼[(Y _ {i1} - \frac{u _ {i}}{1 - \alpha})u _ {i}] = -\frac{\sigma _ {u}^{2}}{1 - \alpha} \ne 0$ **violates (17.101)** and makes Blundell–Bond system GMM inconsistent!).

**Note.** Proved immediately after the statement by backward recursion on the differenced AR(1) equation. Section 17.42 Blundell-Bond Estimator. Source passage: Ch_17/Ch_17.md, lines 2164-2174; proof lines 2176-2198; manuscript p. 647.

**Note (references).** (1) Blundell, Richard and Stephen Bond (1998): “Initial conditions and moment restrictions in dynamic panel data models,” *Journal of Econometrics*, 87, 115-143. · [DOI 10.1016/s0304-4076(98)00009-8](https://doi.org/10.1016/s0304-4076%2898%2900009-8)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/Dynamic.lean#L115-L164)

---

### Definition (17.42 Blundell-Bond one-step and two-step system GMM estimators)

**Depends on:** Definition (17.39 Arellano-Bond one-step and two-step GMM estimators), Definition 17.2

**Statement.**
Now consider the full model (17.81) with predetermined regressors. Consider the assumption that the regressors have constant correlation with the individual effect

$$
    𝔼\left[X _ {i t} u _ {i}\right]=𝔼\left[X _ {i s} u _ {i}\right]
$$

for all $s$. This implies

$$
    𝔼\left[\Delta X _ {i t} u _ {i}\right]=0 \qquad (17.102)
$$

which means that the differenced predetermined regressors $\Delta X _ {i t}$ can also be used as instruments for the level equation.

Using (17.100) and (17.102) Blundell and Bond propose the following moment conditions for GMM estimation

$$
    \begin{gathered}
    𝔼\left[\Delta Y _ {i, t-1}\left(Y _ {i t}-\alpha _ {1} Y _ {i, t-1}-\cdots-\alpha _ {p} Y _ {i, t-p}-X _ {i t}^{\prime} \beta\right)\right]=0  \qquad (17.103)
    \end{gathered}
$$

$$
    \begin{gathered}
    𝔼\left[\Delta X _ {i, t}\left(Y _ {i t}-\alpha _ {1} Y _ {i, t-1}-\cdots-\alpha _ {p} Y _ {i, t-p}-X _ {i t}^{\prime} \beta\right)\right]=0 \qquad (17.104)
    \end{gathered}
$$

for $t=p+2, \ldots, T$. Notice that these are for the levels (undifferenced) equation while the Arellano-Bond (17.90) moments are for the differenced equation (17.87). We can write (17.103)-(17.104) in vector notation if we set $𝒁 _ {2 i}=\mathop{\mathrm{diag}}\nolimits\left(\Delta Y _ {i 2}, \ldots, \Delta Y _ {i T-1}, \Delta X _ {i 3}, \ldots, \Delta X _ {i T}\right)$. Then (17.103)-(17.104) equals

$$
    𝔼\left[𝒁 _ {2 i}\left(𝒀 _ {i}-𝑿 _ {i} \theta\right)\right]=0 . \qquad (17.105)
$$

Blundell and Bond proposed combining the $\ell$ Arellano-Bond moments with the levels moments. This can be done by stacking the moment conditions (17.90) and (17.105). Recall from Section 17.39 the variables $\Delta 𝒀 _ {i}, \Delta 𝑿 _ {i}$, and $𝒁 _ {i}$. Define the stacked variables $\overline{𝒀} _ {i}=\left(\Delta 𝒀 _ {i}^{\prime}, 𝒀 _ {i}^{\prime}\right)^{\prime}, \overline{𝑿} _ {i}=\left(\Delta 𝑿 _ {i}^{\prime}, 𝑿 _ {i}^{\prime}\right)^{\prime}$ and $\overline{𝒁} _ {i}=$ $\mathop{\mathrm{diag}}\nolimits\left(𝒁 _ {i}, 𝒁 _ {2 i}\right)$. The stacked moment conditions are

$$
    𝔼\left[\overline{𝒁} _ {i}\left(\overline{𝒀} _ {i}-\overline{𝑿} _ {i} \theta\right)\right]=0 .
$$

The Blundell-Bond estimator is found by applying GMM to this equation. They call this a systems GMM estimator. Let $\overline{𝒀}, \overline{𝑿}$, and $\overline{𝒁}$ denote $\overline{𝒀} _ {i}, \overline{𝑿} _ {i}$, and $\overline{𝒁} _ {i}$ stacked into matrices. Define $\overline{𝑯}=\mathop{\mathrm{diag}}\nolimits\left(𝑯, 𝑰 _ {T-2}\right)$ where $𝑯$ is from (17.31) and set

$$
    \widehat{\Omega} _ {1}=\sum _ {i=1}^{N} \overline{𝒁} _ {i}^{\prime} \overline{𝑯} \overline{𝒁} _ {i} .
$$

The **Blundell-Bond one-step GMM estimator** is

$$
    \widehat{\theta} _ {1}=\left(\overline{𝑿}^{\prime} \overline{𝒁} \widehat{\Omega} _ {1}^{-1} \overline{𝒁}^{\prime} \overline{𝑿}\right)^{-1}\left(\overline{𝑿}^{\prime} \overline{𝒁} \widehat{\Omega} _ {1}^{-1} \overline{𝒁}^{\prime} \overline{𝒀}\right) . \qquad (17.106)
$$

The systems residuals are $\widehat{\boldsymbol{\varepsilon}} _ {i}=\overline{𝒀} _ {i}-\overline{𝑿} _ {i} \widehat{\theta} _ {1}$. A robust covariance matrix estimator is

$$
    \widehat{𝑽} _ {1}=\left(\overline{𝑿}^{\prime} \overline{𝒁} \widehat{\Omega} _ {1}^{-1} \overline{𝒁}^{\prime} \overline{𝑿}\right)^{-1}\left(\overline{𝑿}^{\prime} \overline{𝒁} \widehat{\Omega} _ {1}^{-1} \overline{𝒁}^{\prime} \widehat{\Omega} _ {2} \overline{𝒁} \widehat{\Omega} _ {1}^{-1} \overline{𝒁}^{\prime} \overline{𝑿}\right)\left(\overline{𝑿}^{\prime} \overline{𝒁} \widehat{\Omega} _ {1}^{-1} \overline{𝒁}^{\prime} \overline{𝑿}\right)^{-1} \qquad (17.107)
$$

where

$$
    \widehat{\Omega} _ {2}=\sum _ {i=1}^{N} \overline{𝒁} _ {i}^{\prime} \widehat{\boldsymbol{\varepsilon}} _ {i} \widehat{\boldsymbol{\varepsilon}} _ {i}^{\prime} \overline{𝒁} _ {i} .
$$

The **Blundell-Bond two-step GMM estimator** is

$$
    \widehat{\theta} _ {2}=\left(\overline{𝑿}^{\prime} \overline{𝒁} \widehat{\Omega} _ {2}^{-1} \overline{𝒁}^{\prime} \overline{𝑿}\right)^{-1}\left(\overline{𝑿}^{\prime} \overline{𝒁} \widehat{\Omega} _ {2}^{-1} \overline{𝒁}^{\prime} \overline{𝒀}\right) . \qquad (17.108)
$$

The two-step systems residuals are $\widehat{\boldsymbol{\varepsilon}} _ {i}=\overline{𝒀} _ {i}-\overline{𝑿} _ {i} \widehat{\theta} _ {2}$. A robust covariance matrix estimator is

$$
    \widehat{𝑽} _ {2}=\left(\overline{𝑿}^{\prime} \overline{𝒁} \widehat{\Omega} _ {2}^{-1} \overline{𝒁}^{\prime} \overline{𝑿}\right)^{-1}\left(\overline{𝑿}^{\prime} \overline{𝒁} \widehat{\Omega} _ {2}^{-1} \overline{𝒁}^{\prime} \widehat{\Omega} _ {3} \overline{𝒁} \widehat{\Omega} _ {2}^{-1} \overline{𝒁}^{\prime} \overline{𝑿}\right)\left(\overline{𝑿}^{\prime} \overline{𝒁} \widehat{\Omega} _ {2}^{-1} \overline{𝒁}^{\prime} \overline{𝑿}\right)^{-1} \qquad (17.109)
$$

where

$$
    \widehat{\Omega} _ {3}=\sum _ {i=1}^{N} \overline{𝒁} _ {i}^{\prime} \widehat{\boldsymbol{\varepsilon}} _ {i} \widehat{\boldsymbol{\varepsilon}} _ {i}^{\prime} \overline{𝒁} _ {i} .
$$

Asymptotically, $\widehat{𝑽} _ {2}$ is equivalent to

$$
    \widetilde{𝑽} _ {2}=\left(\overline{𝑿}^{\prime} \overline{𝒁} \widehat{\Omega} _ {2}^{-1} \overline{𝒁}^{\prime} \overline{𝑿}\right)^{-1} . \qquad (17.110)
$$

The GMM estimator can be iterated until convergence to produce an iterated GMM estimator.

**Referenced equations:**

$$
    𝑯=𝑫 _ {i} 𝑫 _ {i}^{\prime}=\left(\begin{array}{cccc}
    2 & -1 & 0 & 0 \cr
    -1 & 2 & \ddots & 0 \cr
    0 & \ddots & \ddots & -1 \cr
    0 & 0 & -1 & 2
    \end{array}\right) . \qquad (17.31)
$$

$$
    Y _ {i t}=\alpha _ {1} Y _ {i, t-1}+\cdots+\alpha _ {p} Y _ {i, t-p}+X _ {i t}^{\prime} \beta+u _ {i}+\varepsilon _ {i t} . \qquad (17.81)
$$

$$
    \Delta Y _ {i t}=\alpha _ {1} \Delta Y _ {i, t-1}+\alpha _ {2} \Delta Y _ {i, t-2}+\cdots+\alpha _ {p} \Delta Y _ {i, t-p}+\Delta X _ {i t}^{\prime} \beta+\Delta \varepsilon _ {i t} . \qquad (17.87)
$$

$$
    𝔼\left[𝒁 _ {i}^{\prime}\left(\Delta 𝒀 _ {i}-\Delta 𝑿 _ {i} \alpha\right)\right]=0 . \qquad (17.90)
$$

$$
    𝔼\left[\Delta Y _ {i t-1} u _ {i}\right]=0 . \qquad (17.100)
$$

**Note (printed slip).** Equation (17.105) and the stacked moment display omit transpose primes on $𝒁 _ {2 i}$ and $\overline{𝒁} _ {i}$; read $𝔼[𝒁 _ {2 i}^{\prime}(𝒀 _ {i} - 𝑿 _ {i} \theta)] = 0$ and $𝔼[\overline{𝒁} _ {i}^{\prime}(\overline{𝒀} _ {i} - \overline{𝑿} _ {i} \theta)] = 0$.

**Note (printed slip).** In $\overline{𝑯} = \mathop{\mathrm{diag}}\nolimits(𝑯, 𝑰 _ {T-2})$, the identity block has dimension $T - p - 1$ for general autoregressive order $p$ (matching $T - 2$ when $p = 1$).

**Note (printed slip).** In the robust covariance formulas (17.107) and (17.109), the middle factors print non-conformable $\overline{𝒁}^{\prime} \widehat{\Omega} _ {2} \overline{𝒁}$ and $\overline{𝒁}^{\prime} \widehat{\Omega} _ {3} \overline{𝒁}$; read $\widehat{\Omega} _ {2}$ and $\widehat{\Omega} _ {3}$ without the surrounding $\overline{𝒁}^{\prime} \cdots \overline{𝒁}$.

**Note (addendum).** Mathematical completion: In addition to the three slip notes (missing transposes $𝒁 _ {2i}^{\prime}$ and $\overline{𝒁} _ {i}^{\prime}$, identity block $𝑰 _ {T-p-1}$ in $\overline{𝑯}$, and dropping $\overline{𝒁}^{\prime}\cdots\overline{𝒁}$ in (17.107) and (17.109)), four structural properties are vital for Lean 4 formalization of Blundell and Bond (1998) and Arellano and Bover (1995): (1) *Conformable block structure of* $𝒁 _ {2i}$*, general* $p \ge 1$ *initial conditions, and intercept*: For the $(T - p - 1)$ stacked level equations $t = p + 2, \dots, T$, row $r = t - p - 1$ has ${1} + k$ (or $p + k$, or ${2} + k$ with an intercept ${1}$—which **must** be included whenever $𝔼[u _ {i}] \ne 0$ or variables are uncentered!) instruments $[\Delta Y _ {i,t-1}, \Delta X _ {it}^{\prime}] \in ℝ^{1 \times (1+k)}$, so $𝒁 _ {2i} = \mathop{\mathrm{diag}}\nolimits([\Delta Y _ {i,p+1}, \Delta X _ {i,p+2}^{\prime}], \dots, [\Delta Y _ {i,T-1}, \Delta X _ {iT}^{\prime}]) \in ℝ^{(T-p-1) \times (T-p-1)(1+k)}$ (rather than a ${2}(T - 2)$-row diagonal matrix separating $\Delta Y$ and $\Delta X$); for $p \ge 2$, validity of (17.103) additionally requires all $p$ initial deviations $(Y _ {i1} - \mu _ {i}, \dots, Y _ {ip} - \mu _ {i})$ ($\mu _ {i} := (1 - \sum _ {j=1}^{p}\alpha _ {j})^{-1}(u _ {i} + 𝔼[X _ {it} \mid u _ {i}]^{\prime}\beta)$ under mean-stationary $X _ {i t}$) to be uncorrelated with $u _ {i}$ plus $𝔼[\Delta X _ {is}u _ {i}] = 𝟎$ ((17.102)). (2) **Why only ONE lag $\Delta Y _ {i,t-1}$ (and $\Delta X _ {it}$) is included per level period $t$**: Why not include earlier differences $\Delta Y _ {i,t-2}, \dots, \Delta Y _ {i2}$ in row $t$ of $𝒁 _ {2i}$? Because for any $s \le t - 2$, $\Delta Y _ {is} = Y _ {is} - Y _ {i,s-1}$ and the level-equation error can be rewritten via (17.89): $𝔼[\Delta Y _ {is}e _ {it}] - 𝔼[\Delta Y _ {is}e _ {i,t-1}] = 𝔼[(Y _ {is} - Y _ {i,s-1})\Delta\varepsilon _ {it}] = 0$ is **already a linear combination of the Arellano–Bond difference moments (17.90)** together with the $\text{period-}(t - 1)$ level moment $𝔼[\Delta Y _ {i,t-2}e _ {i,t-1}] = 0$ (Blundell and Bond (1998, Section 3)), so adding deeper lagged differences in $𝒁 _ {2i}$ would make $\overline{𝒁} _ {i}$ collinear and $\boldsymbol{\Omega}$ singular! (3) *Why system GMM cures the* ${\alpha \to 1}$ *weak-IV problem*: In the AR(1) level equation $Y _ {i3} = \alpha Y _ {i2} + u _ {i} + \varepsilon _ {i3}$ under stationarity ((17.83)), the reduced-form projection of $Y _ {i2}$ on the level instrument $\Delta Y _ {i2}$ has slope $\frac{𝔼[\Delta Y _ {i2}Y _ {i2}]}{𝔼[(\Delta Y _ {i2})^{2}]} = \frac{𝔼[\Delta Y _ {i2}(\xi _ {i2} + (1-\alpha)^{-1}u _ {i})]}{𝔼[(\Delta Y _ {i2})^{2}]} = \frac{\sigma _ {\varepsilon}^{2}/(1 + \alpha)}{2\sigma _ {\varepsilon}^{2}/(1 + \alpha)} = \frac{1}{2} \ne 0$—**completely independent of both $\alpha \in (-1, 1)$ and $\sigma _ {u}^{2}/\sigma _ {\varepsilon}^{2}$** (Blundell and Bond (1998, Eq. 3.4)), remaining strongly relevant even as ${\alpha \uparrow 1}$! (4) *Why* $\overline{𝑯} = \mathop{\mathrm{diag}}\nolimits(𝑯, 𝑰 _ {T-p-1})$ *is only a working one-step matrix*: Because the true stacked error $\overline{𝒆} _ {i} = (\Delta\boldsymbol{\varepsilon} _ {i}^{\prime}, (𝟏u _ {i} + \boldsymbol{\varepsilon} _ {i,\mathrm{lev}})^{\prime})^{\prime}$ has $\mathop{\mathrm{var}}\nolimits(𝟏u _ {i} + \boldsymbol{\varepsilon} _ {i,\mathrm{lev}}) = \sigma _ {u}^{2}𝟏𝟏^{\prime} + \sigma _ {\varepsilon}^{2}𝑰$ and nonzero cross-covariance $\mathop{\mathrm{cov}}\nolimits(\Delta\boldsymbol{\varepsilon} _ {i}, 𝟏u _ {i} + \boldsymbol{\varepsilon} _ {i,\mathrm{lev}}) \ne 𝟎$, $\overline{𝑯}$ is *not* proportional to $\mathop{\mathrm{var}}\nolimits(\overline{𝒆} _ {i})$ even under homoskedastic spherical errors whenever $\sigma _ {u}^{2} \gt 0$, so one-step system GMM **always** requires the cluster-robust sandwich covariance (17.107) (and two-step (17.108) achieves asymptotic efficiency under `Theorem 13.4`, with Windmeijer (2005) finite-sample SE correction).

**Note.** Section 17.42 Blundell-Bond Estimator. Source passage: Ch_17/Ch_17.md, lines 2200-2288; manuscript p. 647-648.

**Note (references).** (1) Arellano, Manuel and Olympia Bover (1995): “Another look at the instrumental variable estimation of error-components models,” *Journal of Econometrics*, 68, 29-51. · [DOI 10.1016/0304-4076(94)01642-d](https://doi.org/10.1016/0304-4076%2894%2901642-d) (2) Blundell, Richard and Stephen Bond (1998): “Initial conditions and moment restrictions in dynamic panel data models,” *Journal of Econometrics*, 87, 115-143. · [DOI 10.1016/s0304-4076(98)00009-8](https://doi.org/10.1016/s0304-4076%2898%2900009-8) (3) Windmeijer, Frank (2005): “A finite sample correction for the variance of linear efficient two-step GMM estimators”, *Journal of Econometrics*, 126, 25-51. · [DOI 10.1016/j.jeconom.2004.02.005](https://doi.org/10.1016/j.jeconom.2004.02.005)

---

### Definition (17.43 forward orthogonal transformation and GMM estimators)

**Depends on:** Definition (17.8 within transformation and demeaning operators), Definition (17.36 dynamic panel autoregression model), Definition (17.39 Arellano-Bond one-step and two-step GMM estimators), Definition (17.41 Arellano-Bond GMM instrument matrix with predetermined regressors)

**Statement.**
Arellano and Bover (1995) proposed an alternative transformation which eliminates the individual-specific effect and may have advantages in dynamic panel models. The **forward orthogonal transformation** is

$$
    Y _ {i t}^{\ast}=c _ {i t}\left(Y _ {i t}-\frac{1}{T _ {i}-t}\left(Y _ {i, t+1}+\cdots+Y _ {i T _ {i}}\right)\right) \qquad (17.111)
$$

where $c _ {i t}^{2}=\left(T _ {i}-t\right) /\left(T _ {i}-t+1\right)$. This can be applied to all but the final observation (which is lost). Essentially, $Y _ {i t}^{\ast}$ subtracts from $Y _ {i t}$ the average of the remaining values and then rescales so that the variance is constant under the assumption of homoskedastic errors. The transformation (17.111) was originally proposed for time-series observations by Hayashi and Sims (1983).

At the level of the individual this can be written as $𝒀 _ {i}^{\ast}=𝑨 _ {i} 𝒀 _ {i}$ where $𝑨 _ {i}$ is the $\left(T _ {i}-1\right) \times T _ {i}$ orthogonal deviation operator

$$
    𝑨 _ {i}=\mathop{\mathrm{diag}}\nolimits\left(\sqrt{\frac{T _ {i}-1}{T _ {i}}}, \ldots, \sqrt{\frac{1}{2}}\right)\left[\begin{array}{ccccccc}
    1 & -\frac{1}{T _ {i}-1} & -\frac{1}{T _ {i}-1} & \cdots & -\frac{1}{T _ {i}-1} & -\frac{1}{T _ {i}-1} & -\frac{1}{T _ {i}-1} \cr
    0 & 1 & -\frac{1}{T _ {i}-2} & \cdots & -\frac{1}{T _ {i}-2} & -\frac{1}{T _ {i}-2} & -\frac{1}{T _ {i}-2} \cr
    \vdots & \vdots & \vdots & & \vdots & \vdots & \vdots \cr
    0 & 0 & 0 & \cdots & 1 & -\frac{1}{2} & -\frac{1}{2} \cr
    0 & 0 \vdots & 0 & \cdots & 0 & -1 & 1
    \end{array}\right] .
$$

Important properties of the matrix $𝑨 _ {i}$ are that $𝑨 _ {i} 𝟏 _ {i}=0$ (so it eliminates individual effects), $𝑨 _ {i}^{\prime} 𝑨 _ {i}=𝑴 _ {i}$, and $𝑨 _ {i} 𝑨 _ {i}^{\prime}=𝑰 _ {T _ {i}-1}$. These can be verified by direct multiplication.

Applying the transformation $𝑨 _ {i}$ to (17.81) we obtain

$$
    Y _ {i t}^{\ast}=\alpha _ {1} Y _ {i, t-1}^{\ast}+\cdots+\alpha _ {p} Y _ {i, t-p}^{\ast}+X _ {i t}^{\ast \prime} \beta+\varepsilon _ {i t}^{\ast} . \qquad (17.112)
$$

for $t=p+1, \ldots, T-1$. This is equivalent to first differencing (17.87) when $T=3$ but differs for $T\gt3$.

What is special about the transformed equation (17.112) is that under the assumption that $\varepsilon _ {i t}$ are serially uncorrelated and homoskedastic the error vector $\boldsymbol{\varepsilon} _ {i}^{\ast}$ has variance $\sigma _ {\varepsilon}^{2} 𝑨 _ {i} 𝑨 _ {i}^{\prime}=\sigma _ {\varepsilon}^{2} 𝑰 _ {T _ {i}-1}$. This means that $\boldsymbol{\varepsilon} _ {i}^{\ast}$ has the same covariance structure as $\boldsymbol{\varepsilon} _ {i}$. Thus the orthogonal transformation operator eliminates the fixed effect while preserving the covariance structure. This is in contrast to (17.87) which has serially correlated errors $\Delta \varepsilon _ {i t}$.

The transformed error $\varepsilon _ {i t}^{\ast}$ is a function of $\varepsilon _ {i t}, \varepsilon _ {i t+1}, \ldots, \varepsilon _ {i T}$. Thus valid instruments are $Y _ {i t-1}, Y _ {i t-2}, \ldots$. Using the instrument matrix $𝒁 _ {i}$ from (17.89) in the case of strictly exogenous regressors or (17.99) with predetermined regressors the $\ell$ moment conditions can be written using matrix notation as

$$
    𝔼\left[𝒁 _ {i}^{\prime}\left(𝒀 _ {i}^{\ast}-𝑿 _ {i}^{\ast} \theta\right)\right]=0 . \qquad (17.113)
$$

Define the $\ell \times \ell$ covariance matrix

$$
    \Omega=𝔼\left[𝒁 _ {i}^{\prime} \mkern0mu \boldsymbol{\varepsilon} _ {i}^{\ast} \mkern0mu \boldsymbol{\varepsilon} _ {i}^{\ast \prime} 𝒁 _ {i}\right] .
$$

If the errors $\varepsilon _ {i t}$ are conditionally homoskedastic then $\Omega=𝔼\left[𝒁 _ {i}^{\prime} 𝒁 _ {i}\right] \sigma _ {\varepsilon}^{2}$. Thus an asymptotically efficient GMM estimator is 2SLS applied to the orthogonalized equation using $𝒁 _ {i}$ as an instrument. In matrix notation,

$$
    \widehat{\theta} _ {1}=\left(𝑿^{\ast \prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝑿^{\ast}\right)^{-1} 𝒀^{\ast} .
$$

This is the one-step GMM estimator.

Given the residuals $\widehat{\boldsymbol{\varepsilon}} _ {i}=𝒀 _ {i}^{\ast}-𝑿 _ {i}^{\ast} \widehat{\theta} _ {1}$ the two-step GMM estimator which is robust to heteroskedasticity and arbitrary serial correlation is

$$
    \widehat{\theta} _ {2}=\left(𝑿^{\ast \prime} 𝒁 \widehat{\Omega} _ {2}^{-1} 𝒁^{\prime} 𝑿^{\ast}\right)^{-1}\left(𝑿^{\ast \prime} 𝒁 \widehat{\Omega} _ {2}^{-1} 𝒁^{\prime} 𝒀^{\ast}\right)
$$

where

$$
    \widehat{\Omega} _ {2}=\sum _ {i=1}^{N} 𝒁 _ {i}^{\prime} \widehat{\boldsymbol{\varepsilon}} _ {i} \widehat{\boldsymbol{\varepsilon}} _ {i}^{\prime} 𝒁 _ {i} .
$$

Standard errors for $\widehat{\theta} _ {1}$ and $\widehat{\theta} _ {2}$ can be obtained using cluster-robust methods.

**Referenced equations:**

$$
    Y _ {i t}=\alpha _ {1} Y _ {i, t-1}+\cdots+\alpha _ {p} Y _ {i, t-p}+X _ {i t}^{\prime} \beta+u _ {i}+\varepsilon _ {i t} . \qquad (17.81)
$$

$$
    \Delta Y _ {i t}=\alpha _ {1} \Delta Y _ {i, t-1}+\alpha _ {2} \Delta Y _ {i, t-2}+\cdots+\alpha _ {p} \Delta Y _ {i, t-p}+\Delta X _ {i t}^{\prime} \beta+\Delta \varepsilon _ {i t} . \qquad (17.87)
$$

$$
    𝒁 _ {i}=\left[\begin{array}{cccc}
    {\left[Y _ {i 1}, \ldots, Y _ {i p}, \Delta X _ {i, p+2}^{\prime}\right]} & 0 & & 0 \cr
    0 & {\left[Y _ {i 1}, \ldots, Y _ {i, p+1}, \Delta X _ {i, p+3}^{\prime}\right]} & & 0 \cr
    & & \ddots & \cr
    0 & 0 & & {\left[Y _ {i 1}, Y _ {i 2}, \ldots, Y _ {i, T-2}, \Delta X _ {i, T}^{\prime}\right]}
    \end{array}\right] . \qquad (17.89)
$$

$$
    𝒁 _ {i}=\left[\begin{array}{cccc}
    {\left[Y _ {i 1}, \ldots, Y _ {i p}, X _ {i 1}^{\prime}, . ., X _ {i, p+1}^{\prime}\right]} & 0 & & 0 \cr
    0 & {\left[Y _ {i 1}, \ldots, Y _ {i, p+1}, X _ {i 1}^{\prime}, . ., X _ {i, p+2}^{\prime}\right]} & & 0 \cr
    & & \ddots & \cr
    0 & 0 & & {\left[Y _ {i 1}, \ldots, Y _ {i, T-2}, X _ {i 1}^{\prime}, . ., X _ {i, T-1}^{\prime}\right]}
    \end{array}\right] . \qquad (17.99)
$$

**Note (printed slip).** In the last row, second column of the orthogonal deviation operator matrix $𝑨 _ {i}$, a stray vertical ellipsis is overprinted beside ${0}$ ($\text{'}{0 \vdots}$'); read ${0}$.

**Note (printed slip).** The display for the one-step estimator prints $\widehat{\theta} _ {1} = (𝑿^{\ast\prime} 𝒁 (𝒁^{\prime} 𝒁)^{-1} 𝒁^{\prime} 𝑿^{\ast})^{-1} 𝒀^{\ast}$, omitting $𝑿^{\ast\prime} 𝒁 (𝒁^{\prime} 𝒁)^{-1} 𝒁^{\prime}$ before $𝒀^{\ast}$.

**Note (addendum).** Mathematical completion: Beyond the two slip notes, three algebraic clarifications are critical for Section 17.43 (Arellano and Bover (1995, Section 2.2)): (1) **Sign correction in the last row of $𝑨 _ {i}$**: The displayed matrix $𝑨 _ {i}$ prints `0 0 ... 0 -1 1` in its bottom row ($t = T _ {i} - 1$), which computes $\sqrt{\frac{1}{2}}(Y _ {i,T _ {i}} - Y _ {i,T _ {i}-1})$ instead of (17.111) $Y _ {i,T _ {i}-1}^{\ast} = \sqrt{\frac{1}{2}}(Y _ {i,T _ {i}-1} - Y _ {i,T _ {i}})$; read `0 0 ... 0 1 -1` (note that flipping one row's sign preserves $𝑨 _ {i}𝟏 _ {i} = 𝟎$, $𝑨 _ {i}𝑨 _ {i}^{\prime} = 𝑰 _ {T _ {i}-1}$, and $𝑨 _ {i}^{\prime}𝑨 _ {i} = 𝑴 _ {i}$, which we verify cleanly: row $t$ of $𝑨 _ {i}$ is $u _ {t}^{\prime}$ with $u _ {t} = \sqrt{\frac{T _ {i}-t}{T _ {i}-t+1}}(0, \dots, 0, 1, -\frac{1}{T _ {i}-t}, \dots, -\frac{1}{T _ {i}-t})^{\prime}$ satisfying $u _ {t}^{\prime}𝟏 _ {i} = 0$, $\Vert u _ {t}\Vert^{2} = \frac{T _ {i}-t}{T _ {i}-t+1}(1 + \frac{T _ {i}-t}{(T _ {i}-t)^{2}}) = 1$, and for $s \lt t$, $u _ {s}$ is constant on coordinates $\lbrace t, \dots, T _ {i}\rbrace$ where $u _ {t}$ sums to ${0}$ so $u _ {s}^{\prime}u _ {t} = 0$! Thus $\lbrace u _ {1}, \dots, u _ {T _ {i}-1}\rbrace$ is an orthonormal basis of $\mathop{\mathrm{span}}\nolimits(𝟏 _ {i})^{\perp} = \mathop{\mathrm{col}}\nolimits(𝑴 _ {i})$, immediately proving $𝑨 _ {i}𝑨 _ {i}^{\prime} = 𝑰 _ {T _ {i}-1}$ and $𝑨 _ {i}^{\prime}𝑨 _ {i} = \sum _ {t=1}^{T _ {i}-1} u _ {t}u _ {t}^{\prime} = 𝑴 _ {i}$!). (2) **Exact meaning of (17.112) and instrument alignment**: Caution—if one transforms $𝒀 _ {i} \in ℝ^{T _ {i}}$ first via $𝑨 _ {T _ {i}}$ and then takes lags $Y _ {i,t-1}^{\ast}$, the coefficients $c _ {i,t-1}$ and forward-mean windows $[t, T _ {i}]$ vs $[t+1, T _ {i}]$ do *not* match! Rather, stacking the $(T _ {i} - p)$ defined level equations $(Y _ {is} = \sum _ {j=1}^{p}\alpha _ {j}Y _ {i,s-j} + X _ {is}^{\prime}\beta + u _ {i} + \varepsilon _ {is}) _ {s=p+1}^{T _ {i}}$ into $𝒀 _ {i,\mathrm{sys}} = 𝑿 _ {i,\mathrm{sys}}\theta + 𝟏 _ {T _ {i}-p}u _ {i} + \boldsymbol{\varepsilon} _ {i,\mathrm{sys}}$ and premultiplying the **entire $(T _ {i} - p)$-row system** by the $(T _ {i} - p - 1) \times (T _ {i} - p)$ Helmert operator $𝑨 _ {T _ {i}-p}$ yields (17.112) $𝒀 _ {i}^{\ast} = 𝑿 _ {i}^{\ast}\theta + \boldsymbol{\varepsilon} _ {i}^{\ast}$ indexed by $t = p + 1, \dots, T _ {i} - 1$, where row $r = t - p \in \lbrace1, \dots, T _ {i} - p - 1\rbrace$ has error $\varepsilon _ {i,p+r}^{\ast}$ supported on $\lbrace\varepsilon _ {i,p+r}, \dots, \varepsilon _ {iT _ {i}}\rbrace$—the **exact same error support** as row $r$ ($\Delta\varepsilon _ {i,p+1+r}$ at period $p + 1 + r$) of (17.87), which is why the $(T _ {i} - p - 1) \times \ell$ instrument matrix $𝒁 _ {i}$ from (17.89) or (17.99) aligns row-for-row with (17.113)! (3) *Arellano–Bover invariance vs unbalanced-panel advantage*: Because $𝑨 _ {m}$ and $𝑫 _ {m}$ share the $(m - 1)$-dimensional row space $\mathop{\mathrm{span}}\nolimits(𝟏 _ {m})^{\perp}$, $𝑨 _ {m} = 𝑭 _ {m}𝑫 _ {m}$ for an invertible upper-triangular matrix $𝑭 _ {m} := 𝑨 _ {m}𝑫 _ {m}^{\prime}(𝑫 _ {m}𝑫 _ {m}^{\prime})^{-1}$; Arellano and Bover (1995, Proposition 1) prove that if every row of $𝒁 _ {i}$ used the *same* instrument vector ($𝒁 _ {i} = 𝑰 _ {m-1} \otimes z _ {i}^{\prime}$), FOD GMM and FD GMM would be **numerically identical**, and the same holds for nested (predetermined-type) instrument sets such as (17.99), since then $𝒁 _ {i}^{\prime}𝑭 _ {m} = 𝑮𝒁 _ {i}^{\prime}$ with $𝑮$ invertible block-upper-triangular; they may differ when instruments are not nested, e.g. the $\Delta X _ {it}$ columns of (17.89)—with FOD enjoying the major advantage on unbalanced panels with internal missing periods that subtracting the mean of all available future observations loses only the final observed period per unit rather than two rows per gap (Roodman (2009)).

**Note.** Section 17.43 Forward Orthogonal Transformation. Source passage: Ch_17/Ch_17.md, lines 2300-2364; manuscript p. 649-650.

**Note (references).** (1) Arellano, Manuel and Olympia Bover (1995): “Another look at the instrumental variable estimation of error-components models,” *Journal of Econometrics*, 68, 29-51. · [DOI 10.1016/0304-4076(94)01642-d](https://doi.org/10.1016/0304-4076%2894%2901642-d) (2) Hayashi, Fumio and Christopher Sims (1983): “Nearly efficient estimation of time series models with predetermined, but not exogenous, instruments,” *Econometrica*, 51, 783-798. · [DOI 10.2307/1912158](https://doi.org/10.2307/1912158) (3) Roodman, David (2009): “How to do xtabond2: An introduction to difference and system GMM in Stata,” *The Stata Journal*, 9, 86-136. · [DOI 10.1177/1536867x0900900106](https://doi.org/10.1177/1536867x0900900106)

---

[Previous part](part_11.md) · End of [`ch17`](../ch17.md)
