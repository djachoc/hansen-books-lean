[Econometrics: records](../README.md) / [`ch04`](README.md)

### Definition (4.18 regression R-squared)

**Depends on:** none

**Statement.**
As we described in the previous chapter a commonly reported measure of regression fit is the regression $R^{2}$ defined as

$$
    R^{2}=1-\frac{\sum _ {i=1}^{n} \widehat{e} _ {i}^{2}}{\sum _ {i=1}^{n}\left(Y _ {i}-\bar{Y}\right)^{2}}=1-\frac{\widehat{\sigma}^{2}}{\widehat{\sigma} _ {Y}^{2}} .
$$

where $\widehat{\sigma} _ {Y}^{2}=n^{-1} \sum _ {i=1}^{n}\left(Y _ {i}-\bar{Y}\right)^{2} . R^{2}$ is an estimator of the population parameter

$$
    \rho^{2}=\frac{\mathop{\mathrm{var}}\nolimits\left[X^{\prime} \beta\right]}{\mathop{\mathrm{var}}\nolimits[Y]}=1-\frac{\sigma^{2}}{\sigma _ {Y}^{2}} .
$$

**Note (addendum).** Mathematical completion: Well-posedness of $R^{2}$ requires $n \ge 2$ and non-constant outcomes $\sum _ {i=1}^{n}(Y _ {i} - \bar{Y})^{2} \gt 0$, while well-posedness of $\rho^{2} = 1 - \sigma^{2}/\sigma _ {Y}^{2}$ requires $0 \lt \sigma _ {Y}^{2} = \mathop{\mathrm{var}}\nolimits[Y] \lt \infty$. Two structural caveats apply: (1) $R^{2} \in [0, 1]$ holds when $𝟏 _ {n} \in \mathop{\mathrm{col}}\nolimits(𝑿)$ (an intercept is included; `Theorem 3.3` / Section 3.14), whereas in regressions without an intercept $\sum _ {i=1}^{n}\widehat{e} _ {i}^{2}$ can exceed $\sum _ {i=1}^{n}(Y _ {i} - \bar{Y})^{2}$, yielding $R^{2} \lt 0$; and (2) the identity $\frac{\mathop{\mathrm{var}}\nolimits[X'\beta]}{\mathop{\mathrm{var}}\nolimits[Y]} = 1 - \frac{\sigma^{2}}{\sigma _ {Y}^{2}}$ requires $\mathop{\mathrm{cov}}\nolimits(X'\beta, e) = 0$ and $\mathop{\mathrm{var}}\nolimits[e] = \sigma^{2}$ (automatic under `Assumption 4.2` since $𝔼[e] = 0$ and $𝔼[X e] = 𝟎$, or in any population linear projection containing an intercept).

**Note.** Section 4.18 Measures of Fit. Source passage: Ch_04/Ch_04.md, lines 1217-1227; manuscript p. 121.
