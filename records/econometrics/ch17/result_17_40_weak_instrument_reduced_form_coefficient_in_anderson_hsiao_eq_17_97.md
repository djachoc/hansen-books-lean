[Econometrics: records](../README.md) / [`ch17`](README.md)

### Result (17.40 weak-instrument reduced-form coefficient in Anderson-Hsiao Eq. 17.97)

**Depends on:** Result (17.36 stationary representation and conditional moments of panel AR(1)), Definition (17.38 Anderson-Hsiao IV estimator)

**Regime.** stationary panel AR(1) model (17.82)-(17.83) with &#124;alpha&#124; < 1, E[u_i^2] = sigma_u^2, and E[varepsilon\_{it}^2] = sigma_varepsilon^2

**Delivers.** closed-form projection slope (17.97) of Delta Y\_{i,t-1} on Y\_{i,t-2} showing identification failure as alpha -> 1 or sigma_u^2 / sigma_varepsilon^2 -> infinity

**Statement.**

$$
    \gamma=(\alpha-1)\left(\frac{k}{k+\sigma _ {u}^{2} / \sigma _ {\varepsilon}^{2}}\right) \qquad (17.97)
$$

where $k=(1-\alpha) /(1+\alpha)$.

The Anderson-Hsiao instrument $Y _ {i, t-2}$ is weak if $\gamma$ is close to zero. From (17.97) we see that $\gamma=0$ when either $\alpha=1$ (a unit root) or $\sigma _ {u}^{2} / \sigma _ {\varepsilon}^{2}=\infty$ (the idiosyncratic effect is small relative to the individual-specific effect). In either case the coefficient $\alpha$ is not identified. We know from our earlier study of the weak instruments problem (Section 12.36) that when $\gamma$ is close to zero then $\alpha$ is weakly identified and the estimators will perform poorly. This means that when the autoregressive coefficient $\alpha$ is large or the individual-specific effect dominates the idiosyncratic effect these estimators will be weakly identified, have poor performance, and conventional inference methods will be misleading. Since the value of $\alpha$ and the relative variances are unknown a priori this means that we should generically treat this class of estimators as weakly identified.

**Referenced equations:**

$$
    Y _ {i t}=\sum _ {j=0}^{\infty} \alpha^{j}\left(u _ {i}+\varepsilon _ {i t}\right)=(1-\alpha)^{-1} u _ {i}+\sum _ {j=0}^{\infty} \alpha^{j} \varepsilon _ {i, t-j} . \qquad (17.83)
$$

**Proof.**
Blundell and Bond (1998) pointed out that the Anderson-Hsiao and Arellano-Bond estimators suffer from weak instruments. This can be seen easiest in the AR(1) model with the Anderson-Hsiao estimator which uses $Y _ {i, t-2}$ as an instrument for $\Delta Y _ {i, t-1}$. The reduced form equation for $\Delta Y _ {i t-1}$ is

$$
    \Delta Y _ {i, t-1}=Y _ {i, t-2} \gamma+v _ {i t} .
$$

The reduced form coefficient $\gamma$ is defined by projection. Using $\Delta Y _ {i, t-1}=(\alpha-1) Y _ {i, t-2}+u _ {i}+\varepsilon _ {i, t-1}$ and $𝔼\left[Y _ {i t-2} \varepsilon _ {i, t-1}\right]=0$ we calculate that

$$
    \gamma=\frac{𝔼\left[Y _ {i, t-2} \Delta Y _ {i, t-1}\right]}{𝔼\left[Y _ {i t-2}^{2}\right]}=(\alpha-1)+\frac{𝔼\left[Y _ {i, t-2} u _ {i}\right]}{𝔼\left[Y _ {i, t-2}^{2}\right]} .
$$

Assuming stationarity so that (17.83) holds,

$$
    𝔼\left[Y _ {i, t-2} u _ {i}\right]=𝔼\left[\left(\frac{u _ {i}}{1-\alpha}+\sum _ {j=0}^{\infty} \alpha^{j} \varepsilon _ {i, t-2-j}\right) u _ {i}\right]=\frac{\sigma _ {u}^{2}}{1-\alpha}
$$

and

$$
    𝔼\left[Y _ {i, t-2}^{2}\right]=𝔼\left[\left(\frac{u _ {i}}{1-\alpha}+\sum _ {j=0}^{\infty} \alpha^{j} \varepsilon _ {i t-2-j}\right)^{2}\right]=\frac{\sigma _ {u}^{2}}{(1-\alpha)^{2}}+\frac{\sigma _ {\varepsilon}^{2}}{\left(1-\alpha^{2}\right)}
$$

where $\sigma _ {u}^{2}=𝔼\left[u _ {i}^{2}\right]$ and $\sigma _ {\varepsilon}^{2}=𝔼\left[\varepsilon _ {i t}^{2}\right]$. Using these expressions and a fair amount of algebra, Blundell and Bond (1998) found that the reduced form coefficient equals

**Note (addendum).** Mathematical completion (complete skipped algebra for (17.97) and comparison with lag-difference $\Delta Y _ {i,t-2}$): Assume (17.82)–(17.83) with ${\vert\alpha\vert \lt 1}$, $\sigma _ {\varepsilon}^{2} \gt 0$, $\sigma _ {u}^{2} \ge 0$, $𝔼[u _ {i}\varepsilon _ {is}] = 0$ ($\forall s$), and $𝔼[\varepsilon _ {is}\varepsilon _ {it}] = 0$ ($s \ne t$). (1) *Skipped algebra from* $\gamma = (\alpha - 1) + \frac{𝔼[Y _ {i,t-2}u _ {i}]}{𝔼[Y _ {i,t-2}^{2}]}$ *to (17.97) (Blundell and Bond (1998, Section 2.1))*: Using $1 - \alpha^{2} = (1 - \alpha)(1 + \alpha)$ and setting $k := \frac{1 - \alpha}{1 + \alpha} \gt 0$ and $\lambda := \frac{\sigma _ {u}^{2}}{\sigma _ {\varepsilon}^{2}} \ge 0$, write $𝔼[Y _ {i,t-2}^{2}] = \frac{\sigma _ {u}^{2}}{(1 - \alpha)^{2}} + \frac{\sigma _ {\varepsilon}^{2}}{(1 - \alpha)(1 + \alpha)} = \frac{\sigma _ {\varepsilon}^{2}}{(1 - \alpha)^{2}}\bigl[\frac{\sigma _ {u}^{2}}{\sigma _ {\varepsilon}^{2}} + \frac{1 - \alpha}{1 + \alpha}\bigr] = \frac{\sigma _ {\varepsilon}^{2}}{(1 - \alpha)^{2}}(\lambda + k) \gt 0$. Dividing $𝔼[Y _ {i,t-2}u _ {i}] = \frac{\sigma _ {u}^{2}}{1 - \alpha}$ by $𝔼[Y _ {i,t-2}^{2}]$ cancels $\sigma _ {\varepsilon}^{2}/(1 - \alpha)$ to yield $\frac{𝔼[Y _ {i,t-2}u _ {i}]}{𝔼[Y _ {i,t-2}^{2}]} = \frac{(1 - \alpha)\lambda}{\lambda + k}$. Adding $(\alpha - 1)$ gives $\gamma = (\alpha - 1) + (1 - \alpha)\frac{\lambda}{\lambda + k} = (\alpha - 1)\bigl(1 - \frac{\lambda}{\lambda + k}\bigr) = (\alpha - 1)\bigl(\frac{k}{k + \lambda}\bigr) = (\alpha - 1)\bigl(\frac{k}{k + \sigma _ {u}^{2}/\sigma _ {\varepsilon}^{2}}\bigr)$, establishing (17.97)! Even more transparently, the *population first-stage partial* $R^{2}$ of $\Delta Y _ {i,t-1}$ on $Y _ {i,t-2}$ is $R _ {\mathrm{FS}}^{2} = \frac{(𝔼[Y _ {i,t-2}\Delta Y _ {i,t-1}])^{2}}{𝔼[Y _ {i,t-2}^{2}]𝔼[(\Delta Y _ {i,t-1})^{2}]} = \frac{[\sigma _ {\varepsilon}^{2}/(1+\alpha)]^{2}}{\bigl[\frac{\sigma _ {\varepsilon}^{2}}{(1-\alpha)^{2}}(\lambda + k)\bigr]\bigl[\frac{2\sigma _ {\varepsilon}^{2}}{1+\alpha}\bigr]} = \frac{(1 - \alpha)^{2}}{2(1 + \alpha)(k + \lambda)} = \frac{(1 + \alpha)k^{2}}{2(k + \sigma _ {u}^{2}/\sigma _ {\varepsilon}^{2})}$, which vanishes at **quadratic** rate $O((1 - \alpha)^{2})$ when $\sigma _ {u}^{2} \gt 0$ as ${\alpha \uparrow 1}$ (and at linear rate $\frac{1 - \alpha}{2}$ even when $\sigma _ {u}^{2} = 0$!). (2) *Comparison with lag-difference instrument* $\Delta Y _ {i,t-2}$: If one instruments $\Delta Y _ {i,t-1}$ with $\Delta Y _ {i,t-2}$ instead of $Y _ {i,t-2}$, $u _ {i}$ drops out of *both* variables, giving projection slope $\gamma _ {\Delta} = \frac{𝔼[\Delta Y _ {i,t-2}\Delta Y _ {i,t-1}]}{𝔼[(\Delta Y _ {i,t-2})^{2}]} = -\frac{1 - \alpha}{2}$ and $R _ {\mathrm{FS},\Delta}^{2} = \frac{1}{4}(1 - \alpha)^{2}$, which avoids $\sigma _ {u}^{2}/\sigma _ {\varepsilon}^{2} \to \infty$ degradation but **still vanishes as ${\alpha \to 1}$**—proving that *any* difference-equation GMM estimator (Section 17.39) becomes weakly identified near a unit root!

**Note.** Derived in the preceding paragraphs by evaluating $𝔼[Y _ {i,t-2} u _ i]$ and $𝔼[Y _ {i,t-2}^2]$ under the stationary representation (17.83). Section 17.40 Weak Instruments. Source passage: Ch_17/Ch_17.md, lines 2066-2072; proof lines 2040-2064; manuscript p. 644-645.

**Note (references).** (1) Blundell, Richard and Stephen Bond (1998): “Initial conditions and moment restrictions in dynamic panel data models,” *Journal of Econometrics*, 87, 115-143. · [DOI 10.1016/s0304-4076(98)00009-8](https://doi.org/10.1016/s0304-4076%2898%2900009-8)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/Dynamic.lean#L72-L113)
