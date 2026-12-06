[Econometrics: records](../README.md) / [`ch17`](README.md)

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
