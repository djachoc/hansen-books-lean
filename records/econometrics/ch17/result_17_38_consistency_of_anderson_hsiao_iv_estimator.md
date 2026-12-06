[Econometrics: records](../README.md) / [`ch17`](README.md)

### Result (17.38 consistency of Anderson-Hsiao IV estimator)

**Depends on:** Definition (17.38 Anderson-Hsiao IV estimator)

**Regime.** balanced dynamic AR(1) panel with T = 3, serially uncorrelated varepsilon\_{it}, E[Y\_{i1} Delta Y\_{i2}] != 0, and N -> infinity

**Delivers.** consistency of the Anderson-Hsiao IV estimator for alpha

**Statement.**
Under the assumption that $\varepsilon _ {i t}$ is serially uncorrelated, (17.88) shows that $𝔼\left[Y _ {i 1} \Delta \varepsilon _ {i 3}\right]=0$. In general, $𝔼\left[Y _ {i 1} \Delta Y _ {i 2}\right] \neq 0$. As $N \rightarrow \infty$

$$
    \widehat{\alpha} _ {\mathrm{iv}} \underset{p}{\longrightarrow} \alpha-\frac{𝔼\left[Y _ {i 1} \Delta \varepsilon _ {i 3}\right]}{𝔼\left[Y _ {i 1} \Delta Y _ {i 2}\right]}=\alpha .
$$

Thus the IV estimator is consistent for $\alpha$.

**Referenced equations:**

$$
    𝔼\left[Y _ {i, t-2} \Delta \varepsilon _ {i t}\right]=𝔼\left[Y _ {i, t-2} \varepsilon _ {i t}\right]-𝔼\left[Y _ {i, t-2} \varepsilon _ {i t-1}\right]=0 . \qquad (17.88)
$$

**Proof.**
To show that this estimator is consistent, for simplicity assume we have a balanced panel with $T=3$, $p=1$, and no regressors. In this case the Anderson-Hsiao IV estimator is

$$
    \widehat{\alpha} _ {\mathrm{iv}}=\left(\sum _ {i=1}^{N} Y _ {i 1} \Delta Y _ {i 2}\right)^{-1}\left(\sum _ {i=1}^{N} Y _ {i 1} \Delta Y _ {i 3}\right)=\alpha+\left(\sum _ {i=1}^{N} Y _ {i 1} \Delta Y _ {i 2}\right)^{-1}\left(\sum _ {i=1}^{N} Y _ {i 1} \Delta \varepsilon _ {i 3}\right) .
$$

**Note (printed slip).** In the probability limit display for $\widehat{\alpha} _ {\mathrm{iv}}$, a minus sign is printed before $𝔼[Y _ {i 1} \Delta \varepsilon _ {i 3}] / 𝔼[Y _ {i 1} \Delta Y _ {i 2}]$ instead of a plus sign (the numerator is zero, so the limit $\alpha$ is unaffected).

**Note (addendum).** Mathematical completion (rigorous proof of consistency, $\sqrt{N}$-asymptotic normality, and $\text{general-}(T, p)$ conditions): For the $T = 3, p = 1$ balanced panel (17.82) ($Y _ {it} = \alpha Y _ {i,t-1} + u _ {i} + \varepsilon _ {it}$, reading $+$ in place of the printed $-$ before $𝔼[Y _ {i1}\Delta\varepsilon _ {i3}]/𝔼[Y _ {i1}\Delta Y _ {i2}]$), assume $(Y _ {i1}, u _ {i}, \varepsilon _ {i2}, \varepsilon _ {i3}) _ {i=1}^{N}$ are i.i.d. across $i$ with: (i) $𝔼[Y _ {i1}^{2}] \lt \infty$, $𝔼[u _ {i}^{2}] \lt \infty$, $𝔼[\varepsilon _ {it}^{2}] = \sigma _ {\varepsilon}^{2} \lt \infty$ ($t = 2, 3$, ensuring $𝔼\vert Y _ {i1}\Delta Y _ {i2}\vert \lt \infty$ and $𝔼\vert Y _ {i1}\Delta\varepsilon _ {i3}\vert \lt \infty$ by Cauchy–Schwarz); (ii) orthogonality $𝔼[Y _ {i1}\varepsilon _ {i2}] = 𝔼[Y _ {i1}\varepsilon _ {i3}] = 0$ (hence $𝔼[Y _ {i1}\Delta\varepsilon _ {i3}] = 0$); and (iii) **relevance $𝔼[Y _ {i1}\Delta Y _ {i2}] \ne 0$**. Let us verify explicitly when (iii) holds and when it **fails**: under the stationary representation (17.83) (${\vert\alpha\vert \lt 1}$), $\Delta Y _ {i2} = (\alpha - 1)Y _ {i1} + u _ {i} + \varepsilon _ {i2}$ gives $𝔼[Y _ {i1}\Delta Y _ {i2}] = (\alpha - 1)(\frac{\sigma _ {u}^{2}}{(1-\alpha)^{2}} + \frac{\sigma _ {\varepsilon}^{2}}{1-\alpha^{2}}) + \frac{\sigma _ {u}^{2}}{1-\alpha} = -\frac{\sigma _ {\varepsilon}^{2}}{1 + \alpha} \lt 0$ whenever $\sigma _ {\varepsilon}^{2} \gt 0$! *Counterexample where relevance fails*: If $\alpha = 1$ (unit root $Y _ {it} = Y _ {i,t-1} + \varepsilon _ {it}$ with $u _ {i} \equiv 0$ and $𝔼[Y _ {i1}\varepsilon _ {i2}] = 0$), then $\Delta Y _ {i2} = \varepsilon _ {i2}$ satisfies $𝔼[Y _ {i1}\Delta Y _ {i2}] = 0$, so $N^{-1}\sum _ {i=1}^{N} Y _ {i1}\Delta Y _ {i2} \xrightarrow{p} 0$ and $\widehat{\alpha} _ {\mathrm{iv}}$ converges in distribution to a non-degenerate Cauchy-type ratio of normals rather than $\alpha$! Under (i)–(iii), `Theorem 6.1` gives $N^{-1}\sum _ {i=1}^{N} Y _ {i1}\Delta Y _ {i2} \xrightarrow{p} 𝔼[Y _ {i1}\Delta Y _ {i2}] \ne 0$ and $N^{-1}\sum _ {i=1}^{N} Y _ {i1}\Delta\varepsilon _ {i3} \xrightarrow{p} 0$, so `Theorem 6.6` proves $\widehat{\alpha} _ {\mathrm{iv}} \xrightarrow{p} \alpha$ (`Theorem 12.1`). If in addition $𝔼[Y _ {i1}^{2}(\Delta\varepsilon _ {i3})^{2}] \lt \infty$ (e.g., $𝔼[Y _ {i1}^{4} + \varepsilon _ {i2}^{4} + \varepsilon _ {i3}^{4}] \lt \infty$), `Theorem 6.3` and `Theorem 6.7` yield $\sqrt{N}(\widehat{\alpha} _ {\mathrm{iv}} - \alpha) \xrightarrow{d} \mathrm{N}\bigl(0, \frac{𝔼[Y _ {i1}^{2}(\Delta\varepsilon _ {i3})^{2}]}{(𝔼[Y _ {i1}\Delta Y _ {i2}])^{2}}\bigr)$ (which under stationary i.i.d. homoskedastic errors equals $\frac{2\sigma _ {\varepsilon}^{2}[\sigma _ {u}^{2}/(1-\alpha)^{2} + \sigma _ {\varepsilon}^{2}/(1-\alpha^{2})]}{[\sigma _ {\varepsilon}^{2}/(1+\alpha)]^{2}} = 2(1 + \alpha)^{2}\bigl[\frac{\sigma _ {u}^{2}/\sigma _ {\varepsilon}^{2}}{(1-\alpha)^{2}} + \frac{1}{1-\alpha^{2}}\bigr] \to \infty$ at rate $(1 - \alpha)^{-2}$ as ${\alpha \uparrow 1}$!). More generally, for stacked (17.87) ($T \ge p + 2$) with instrument vector $Z _ {it}^{\mathrm{AH}} := (Y _ {i,t-2}, \dots, Y _ {i,t-p-1}, \Delta X _ {it}^{\prime})^{\prime} \in ℝ^{p+k}$, $\widehat{\theta} _ {\mathrm{AH}} \xrightarrow{p} \theta$ and is $\sqrt{N}$-asymptotically normal whenever $\sum _ {t=p+2}^{T}𝔼[Z _ {it}^{\mathrm{AH}}\Delta\varepsilon _ {it}] = 𝟎$, $\sum _ {t=p+2}^{T}𝔼[Z _ {it}^{\mathrm{AH}}\Delta W _ {it}^{\prime}]$ is nonsingular, and fourth moments are finite.

**Note.** Derived via the sample linear representation immediately preceding the probability limit display. Section 17.38 Anderson-Hsiao Estimator. Source passage: Ch_17/Ch_17.md, lines 1915-1921; proof lines 1909-1913; manuscript p. 642.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/Dynamic.lean#L14-L70)
