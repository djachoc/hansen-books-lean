[Econometrics: records](../README.md) / [`ch17`](README.md)

### Result (17.37 Nickell inconsistency of fixed effects in dynamic panel AR(1))

**Depends on:** Definition (17.9 fixed effects estimator), Definition (17.10 first-differencing transformation and differenced estimator), Definition (17.36 dynamic panel autoregression model), Result (17.36 stationary representation and conditional moments of panel AR(1))

**Regime.** balanced stationary panel AR(1) model (17.82) with &#124;alpha&#124; < 1, serially uncorrelated homoskedastic varepsilon\_{it}, and fixed T as N -> infinity

**Delivers.** exact inconsistency (Nickell bias) formulas (17.85) for T = 3 and (17.86) of order O(1/T) for T > 3

**Statement.**

$$
    \mathop{\mathrm{plim}}\nolimits _ {N \rightarrow \infty}\left(\widehat{\alpha} _ {\mathrm{fe}}-\alpha\right)=\frac{𝔼\left[\Delta Y _ {i 2} \Delta \varepsilon _ {i 3}\right]}{𝔼\left[\left(\Delta Y _ {i 2}\right)^{2}\right]}=-\frac{1+\alpha}{2} . \qquad (17.85)
$$

It is typical to call (17.85) the "bias" of $\widehat{\alpha} _ {\mathrm{fe}}$, though it is technically a probability limit.

Now take the case $T\gt3$. From Nickell's (1981) expressions and some algebra, we can calculate that the probability limit of the fixed effects estimator for ${\vert\alpha\vert\lt1}$ is

$$
    \mathop{\mathrm{plim}}\nolimits _ {N \rightarrow \infty}\left(\widehat{\alpha} _ {\mathrm{fe}}-\alpha\right)=\frac{1+\alpha}{\frac{2 \alpha}{1-\alpha}-\frac{T-1}{1-\alpha^{T-1}}} . \qquad (17.86)
$$

It follows that the bias is of order $O(1 / T)$.

**Referenced equations:**

$$
    Y _ {i t}=\alpha Y _ {i, t-1}+u _ {i}+\varepsilon _ {i t} \qquad (17.82)
$$

**Proof.**
Applying the within operator to (17.82) we obtain

$$
    \dot{Y} _ {i t}=\alpha \dot{Y} _ {i t-1}+\dot{\varepsilon} _ {i t}
$$

for $t \geq 2$. As expected the individual effect is eliminated. The difficulty is that $𝔼\left[\dot{Y} _ {i t-1} \dot{\varepsilon} _ {i t}\right] \neq 0$ because both $\dot{Y} _ {i t-1}$ and $\dot{\varepsilon} _ {i t}$ are functions of the entire time series.

To see this clearly in a simple example, suppose we have a balanced panel with $T=3$. There are two observed pairs ( $Y _ {i t}, Y _ {i t-1}$ ) per individual so the within estimator equals the differenced estimator. Applying the differencing operator to (17.82) for $t=3$ we find

$$
    \Delta Y _ {i 3}=\alpha \Delta Y _ {i 2}+\Delta \varepsilon _ {i 3} . \qquad (17.84)
$$

Because of the lagged dependent variable and differencing there is effectively one observation per individual. Notice that the individual effect has been eliminated.

The fixed effects estimator of $\alpha$ is equal to the least squares estimator applied to (17.84), which is

$$
    \widehat{\alpha} _ {\mathrm{fe}}=\left(\sum _ {i=1}^{N} \Delta Y _ {i 2}^{2}\right)^{-1}\left(\sum _ {i=1}^{N} \Delta Y _ {i 2} \Delta Y _ {i 3}\right)=\alpha+\left(\sum _ {i=1}^{N} \Delta Y _ {i 2}^{2}\right)^{-1}\left(\sum _ {i=1}^{N} \Delta Y _ {i 2} \Delta \varepsilon _ {i 3}\right) .
$$

The differenced regressor and error are negatively correlated. Indeed

$$
    \begin{aligned}
    𝔼\left[\Delta Y _ {i 2} \Delta \varepsilon _ {i 3}\right] & =𝔼\left[\left(Y _ {i 2}-Y _ {i 1}\right)\left(\varepsilon _ {i 3}-\varepsilon _ {i 2}\right)\right] \cr
    & =𝔼\left[Y _ {i 2} \varepsilon _ {i 3}\right]-𝔼\left[Y _ {i 1} \varepsilon _ {i 3}\right]-𝔼\left[Y _ {i 2} \varepsilon _ {i 2}\right]+𝔼\left[Y _ {i 1} \varepsilon _ {i 2}\right] \cr
    & =0-0-\sigma _ {\varepsilon}^{2}+0 \cr
    & =-\sigma _ {\varepsilon}^{2} .
    \end{aligned}
$$

Using the variance formula for AR(1) models (assuming ${\vert\alpha\vert\lt1}$ ) we calculate that $𝔼\left[\left(\Delta Y _ {i 2}\right)^{2}\right]=2 \sigma _ {\varepsilon}^{2} /(1+$ $\alpha$ ). It follows that the probability limit of the fixed effects estimator $\widehat{\alpha} _ {\mathrm{fe}}$ of $\alpha$ in (17.84) is

**Note (printed slip).** Equation (17.86) prints $1 - \alpha^{T-1}$ in the denominator of $\frac{T-1}{1 - \alpha^{T-1}}$, which does not reduce to (17.85) at $T = 3$ and introduces a spurious pole on $(0, 1)$ for $T \geq 4$; in Nickell's (1981, eq. (18)) formula for $m$ regression periods per individual ($m = T - 1$ when $t = 1, \ldots, T$ is observed in levels), that term is $\frac{m - 1}{1 - \frac{1 - \alpha^{m}}{m(1 - \alpha)}}$.

**Note (addendum).** Mathematical completion (complete derivation of (17.85), exact $\text{general-}T$ Nickell (1981, Equation (18)) formula correcting (17.86), and $\text{large-}(N, T)$ Hahn and Kuersteiner (2002) asymptotics): Assume i.i.d. individuals $i = 1, \dots, N$ follow the covariance-stationary panel AR(1) (17.82)–(17.83) with ${\vert\alpha\vert \lt 1}$, $\sigma _ {\varepsilon}^{2} = 𝔼[\varepsilon _ {it}^{2}] \in (0, \infty)$, $𝔼[\varepsilon _ {it} \mid u _ {i}, \varepsilon _ {i,t-1}, \varepsilon _ {i,t-2}, \dots] = 0$, and observed levels $(Y _ {i1}, \dots, Y _ {iT})$ for fixed $T \ge 3$, so there are **$m := T - 1 \ge 2$ regression equations** $Y _ {it} = \alpha Y _ {i,t-1} + u _ {i} + \varepsilon _ {it}$ for $t = 2, \dots, T$ (note that Nickell (1981) indexes the initial condition at $t = 0$ and the regression periods at $t = 1, \dots, T _ {\mathrm{reg}}$, so Nickell's $T _ {\mathrm{reg}}$ equals $m = T - 1$!). (1) *Verification of* $T = 3$ ($m = 2$*, (17.85))*: Using `Result (17.36 stationary representation and conditional moments of panel AR(1))`, $\Delta Y _ {i2} = \xi _ {i2} - \xi _ {i1}$ (free of $u _ {i}$) has $𝔼[(\Delta Y _ {i2})^{2}] = \mathop{\mathrm{var}}\nolimits(\xi _ {i2}) + \mathop{\mathrm{var}}\nolimits(\xi _ {i1}) - 2\mathop{\mathrm{cov}}\nolimits(\xi _ {i2}, \xi _ {i1}) = \frac{2\sigma _ {\varepsilon}^{2}}{1 - \alpha^{2}}(1 - \alpha) = \frac{2\sigma _ {\varepsilon}^{2}}{1 + \alpha} \gt 0$, while $𝔼[Y _ {i2}\varepsilon _ {i2}] = 𝔼[(\frac{u _ {i}}{1-\alpha} + \varepsilon _ {i2} + \alpha\xi _ {i1})\varepsilon _ {i2}] = \sigma _ {\varepsilon}^{2}$ gives $𝔼[\Delta Y _ {i2}\Delta\varepsilon _ {i3}] = -\sigma _ {\varepsilon}^{2}$; by `Theorem 6.1` and `Theorem 6.6`, $\widehat{\alpha} _ {\mathrm{fe}} - \alpha \xrightarrow{p} \frac{-\sigma _ {\varepsilon}^{2}}{2\sigma _ {\varepsilon}^{2}/(1+\alpha)} = -\frac{1 + \alpha}{2}$, i.e. $\mathop{\mathrm{plim}}\nolimits _ {N \to \infty}\widehat{\alpha} _ {\mathrm{fe}} = \frac{\alpha - 1}{2}$ (at $\alpha = 0.5$, $\mathop{\mathrm{plim}}\nolimits _ {N \to \infty}\widehat{\alpha} _ {\mathrm{fe}} = -0.25$, of the **wrong sign**!). (2) *Complete derivation for general* $T \ge 3$ ($m = T - 1 \ge 2$*) and two corrections to (17.86)*: Within-demeaning over the $m = T - 1$ regression periods $t \in \lbrace2, \dots, T\rbrace$ sets $\dot{Y} _ {i,t-1} = Y _ {i,t-1} - m^{-1}\sum _ {s=2}^{T} Y _ {i,s-1}$ and $\dot{\varepsilon} _ {it} = \varepsilon _ {it} - m^{-1}\sum _ {s=2}^{T}\varepsilon _ {is}$ (annihilating $u _ {i}$ identically with **no** moment assumption on $u _ {i}$!). Define $A _ {m}(\alpha) := 1 - \frac{1 - \alpha^{m}}{m(1 - \alpha)} \in (0, 1)$ and verify the finite geometric identity $\frac{1}{m}\sum _ {k=1}^{m-1}(m - k)\alpha^{k-1} = \frac{m - 1}{m(1 - \alpha)} - \frac{\alpha(1 - \alpha^{m-1})}{m(1 - \alpha)^{2}} = \frac{m(1 - \alpha) - (1 - \alpha^{m})}{m(1 - \alpha)^{2}} = \frac{A _ {m}(\alpha)}{1 - \alpha}$. For the numerator, since $𝔼[Y _ {i,s-1}\varepsilon _ {it}] = \sigma _ {\varepsilon}^{2}\alpha^{s-1-t}$ when $s \ge t + 1$ and ${0}$ when $s \le t$, we have $𝔼[\sum _ {t=2}^{T}\dot{Y} _ {i,t-1}\dot{\varepsilon} _ {it}]$ ${} = \sum _ {t=2}^{T}𝔼[Y _ {i,t-1}\varepsilon _ {it}] - \frac{1}{m}\sum _ {s=2}^{T}\sum _ {t=2}^{T}𝔼[Y _ {i,s-1}\varepsilon _ {it}]$ ${} = 0 - \frac{\sigma _ {\varepsilon}^{2}}{m}\sum _ {2 \le t \lt s \le T}\alpha^{s-t-1}$ ${} = -\frac{\sigma _ {\varepsilon}^{2}}{m}\sum _ {k=1}^{m-1}(m - k)\alpha^{k-1}$ ${} = -\frac{\sigma _ {\varepsilon}^{2}}{1 - \alpha}A _ {m}(\alpha)$. For the denominator, since $\dot{Y} _ {i,t-1} = \dot{\xi} _ {i,t-1}$ and $𝔼[\xi _ {i,s-1}\xi _ {i,t-1}] = \frac{\sigma _ {\varepsilon}^{2}}{1 - \alpha^{2}}\alpha^{\vert s-t\vert}$, we obtain $𝔼[\sum _ {t=2}^{T}\dot{Y} _ {i,t-1}^{2}]$ ${} = \sum _ {t=2}^{T}𝔼[\xi _ {i,t-1}^{2}] - \frac{1}{m}\sum _ {s=2}^{T}\sum _ {t=2}^{T}𝔼[\xi _ {i,s-1}\xi _ {i,t-1}]$ ${} = \frac{\sigma _ {\varepsilon}^{2}}{1 - \alpha^{2}}\bigl[m - \frac{1}{m}\bigl(m + 2\sum _ {k=1}^{m-1}(m - k)\alpha^{k}\bigr)\bigr]$ ${} = \frac{\sigma _ {\varepsilon}^{2}}{1 - \alpha^{2}}\bigl[(m - 1) - \frac{2\alpha}{1 - \alpha}A _ {m}(\alpha)\bigr]$ ${} \gt 0$. Dividing numerator by denominator via `Theorem 6.1` and $1 - \alpha^{2} = (1 - \alpha)(1 + \alpha)$ yields the **exact Nickell (1981, Equation (18)) probability limit** $\mathop{\mathrm{plim}}\nolimits _ {N \to \infty}(\widehat{\alpha} _ {\mathrm{fe}} - \alpha) = -\frac{(1 + \alpha)A _ {m}(\alpha)}{(m - 1) - \frac{2\alpha}{1 - \alpha}A _ {m}(\alpha)} = \frac{1 + \alpha}{\frac{2\alpha}{1 - \alpha} - \frac{m - 1}{A _ {m}(\alpha)}}$ where $m = T - 1$ (correcting *both* $T - 1 \to m - 1 = T - 2$ in the numerator of the second denominator term in (17.86) and $1 - \alpha^{T-1} \to A _ {T-1}(\alpha) = 1 - \frac{1 - \alpha^{T-1}}{(T - 1)(1 - \alpha)}$: at $T = 3, m = 2$, $A _ {2}(\alpha) = \frac{1 - \alpha}{2}$ gives $\frac{1 + \alpha}{\frac{2\alpha}{1-\alpha} - \frac{2}{1-\alpha}} = -\frac{1 + \alpha}{2}$, matching (17.85)!). As $T \to \infty$, $A _ {T-1}(\alpha) = 1 + O(T^{-1})$, giving $-\frac{1 + \alpha}{T - 2} + O(T^{-2}) = -\frac{1 + \alpha}{T} + O(T^{-2})$. (3) *Joint large-*$(N, T)$ *bias (Hahn and Kuersteiner (2002, Theorem 1 and Theorem 2))*: Even when $T \to \infty$ jointly with $N \to \infty$ such that $N/T \to \rho \in (0, \infty)$, $\sqrt{NT}(\widehat{\alpha} _ {\mathrm{fe}} - \alpha) = \sqrt{NT}\cdot(-\frac{1 + \alpha}{T} + O(T^{-2})) + O _ {p}(1) \xrightarrow{d} \mathrm{N}(-\sqrt{\rho}(1 + \alpha), 1 - \alpha^{2})$ has a **non-vanishing asymptotic bias $-\sqrt{\rho}(1 + \alpha)$** unless $N/T \to 0$ (removed to first order by analytical bias correction $\frac{T}{T-1}\widehat{\alpha} _ {\mathrm{fe}} + \frac{1}{T-1}$ (book $T$; Hahn and Kuersteiner (2002, Definition (Eq. 6)) with $T - 1$ regression periods) or half-panel jackknife $2\widehat{\alpha} _ {\mathrm{fe}} - \frac{1}{2}(\widehat{\alpha} _ {1} + \widehat{\alpha} _ {2})$ in Dhaene and Jochmans (2015) / Mei, Sheng and Shi (2026, Definition (Eq. 16))!). The book's illustrative biases after (17.86) ($-0.056$ and $-0.15$ at $T = 30$ for $\alpha = 0.5, 0.9$; $-0.05$ at $T = 60$, $\alpha = 0.9$) follow the misprinted (17.86); the corrected formula gives about $-0.053$, $-0.080$ and $-0.037$.

**Note.** For $T = 3$, equation (17.85) is derived in the preceding paragraphs via first-differencing and stationary AR(1) variance algebra; for general $T \gt 3$, equation (17.86) is reported from Nickell (1981) without full derivation. Section 17.37 The Bias of Fixed Effects Estimation. Source passage: Ch_17/Ch_17.md, lines 1863-1867, 1871-1877; proof lines 1828-1861; manuscript p. 640-641.

**Note (references).** (1) Dhaene, Geert and Koen Jochmans (2015): “Split-panel jackknife estimation of fixed-effect models,” *The Review of Economic Studies*, 82, 991-1030. · [DOI 10.1093/restud/rdv007](https://doi.org/10.1093/restud/rdv007) (2) Hahn, Jinyong and Guido Kuersteiner (2002): “Asymptotically unbiased inference for a dynamic panel model with fixed effects when both n and T are large,” *Econometrica*, 70, 1639-1657. · [DOI 10.1111/1468-0262.00344](https://doi.org/10.1111/1468-0262.00344) (3) Mei, Z., Sheng, L. and Shi, Z. (2026). "Nickell bias in panel local projection: Financial crises are worse than you think." Journal of International Economics 160, 104210. · [DOI 10.1016/j.jinteco.2025.104210](https://doi.org/10.1016/j.jinteco.2025.104210) (4) Nickell, Stephen (1981): “Biases in dynamic models with fixed effects,” *Econometrica*, 49, 1417-1426. · [DOI 10.2307/1911408](https://doi.org/10.2307/1911408)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/Nickell.lean#L414-L475). Also: [`result_17_37_nickell_inconsistency_fixed_effects`](../../../lean/Hansen_METRICS/Ch17/Nickell.lean#L230-L360)
