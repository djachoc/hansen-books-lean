[Econometrics: records](../README.md) / [`ch17`](README.md)

### Definition (17.16 intercept estimator in fixed effects regression)

**Depends on:** Definition (17.9 fixed effects estimator)

**Statement.**
The fixed effect estimator does not apply to any regressor which is time-invariant for all individuals. This includes an intercept. Yet some authors and packages (e.g. Amemiya (1971) and xtreg in Stata) report an intercept. To see how to construct an estimator of an intercept take the components regression equation adding an explicit intercept

$$
    Y _ {i t}=\alpha+X _ {i t}^{\prime} \beta+u _ {i}+\varepsilon _ {i t} .
$$

We have already discussed estimation of $\beta$ by $\widehat{\beta} _ {\mathrm{fe}}$. Replacing $\beta$ in this equation with $\widehat{\beta} _ {\mathrm{fe}}$ and then estimating $\alpha$ by least squares, we obtain

$$
    \widehat{\alpha} _ {\mathrm{fe}}=\bar{Y}-\bar{X}^{\prime} \widehat{\beta} _ {\mathrm{fe}}
$$

where $\bar{Y}$ and $\bar{X}$ are averages from the full sample. This is the estimator reported by xtreg.

**Note (addendum).** Mathematical completion: In $Y _ {it} = \alpha + X _ {it}^{\prime}\beta + u _ {i} + \varepsilon _ {it}$, the parameter tuple $(\alpha, u _ {1}, \dots, u _ {N})$ has one additive collinearity $(\alpha + c, u _ {1} - c, \dots, u _ {N} - c)$, so $\alpha$ is not identified without a location normalization on $u _ {i}$. Minimizing $\sum _ {i=1}^{N}\sum _ {t \in S _ {i}}(Y _ {it} - \alpha - X _ {it}^{\prime}\widehat{\beta} _ {\mathrm{fe}})^{2}$ over $\alpha \in ℝ$ yields $\widehat{\alpha} _ {\mathrm{fe}} = \bar{Y} - \bar{X}^{\prime}\widehat{\beta} _ {\mathrm{fe}}$ where $\bar{Y} = n^{-1}\sum _ {i=1}^{N}\sum _ {t \in S _ {i}} Y _ {it} = n^{-1}\sum _ {i=1}^{N} T _ {i}\bar{Y} _ {i}$ and $\bar{X} = n^{-1}\sum _ {i=1}^{N} T _ {i}\bar{X} _ {i}$ are *observation-weighted* full-sample means; correspondingly, the centered fixed-effect estimates (17.52) $\widehat{u} _ {i} = \bar{Y} _ {i} - \bar{X} _ {i}^{\prime}\widehat{\beta} _ {\mathrm{fe}} - \widehat{\alpha} _ {\mathrm{fe}}$ satisfy the exact sample constraint $\sum _ {i=1}^{N} T _ {i}\widehat{u} _ {i} = 0$ (which coincides with $N^{-1}\sum _ {i=1}^{N}\widehat{u} _ {i} = 0$ in balanced panels). Asymptotically as $N \to \infty$ under `Assumption 17.3` with $𝔼[\vert u _ {i}\vert] \lt \infty$, $\widehat{\alpha} _ {\mathrm{fe}} \xrightarrow{p} \alpha + 𝔼[T _ {i}u _ {i}]/𝔼[T _ {i}]$, so $\widehat{\alpha} _ {\mathrm{fe}}$ is consistent for $\alpha$ under the population normalization $𝔼[T _ {i}u _ {i}] = 0$ ($𝔼[u _ {i}] = 0$ when $T _ {i} \equiv T$ or $T _ {i} {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} u _ {i}$).

**Note.** Section 17.16 Intercept in Fixed Effects Regression. Source passage: Ch_17/Ch_17.md, lines 896-908; manuscript p. 620.

**Note (references).** (1) Amemiya, Takeshi (1971): “The estimation of the variances in a variance-components model,” *International Economic Review*, 12, 1-13. · [DOI 10.2307/2525492](https://doi.org/10.2307/2525492)
