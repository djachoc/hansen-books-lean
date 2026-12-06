[Econometrics: records](../README.md) / [`ch03`](README.md)

### Definition (3.14 coefficient of determination)

**Depends on:** Definition (3.8 fitted value and residual), Definition (3.3 sample mean)

**Statement.**
A commonly reported statistic is the **coefficient of determination** or **R-squared**:

$$
    R^{2}=\frac{\sum _ {i=1}^{n}\left(\widehat{Y} _ {i}-\bar{Y}\right)^{2}}{\sum _ {i=1}^{n}\left(Y _ {i}-\bar{Y}\right)^{2}}=1-\frac{\sum _ {i=1}^{n} \widehat{e} _ {i}^{2}}{\sum _ {i=1}^{n}\left(Y _ {i}-\bar{Y}\right)^{2}} .
$$

It is often described as "the fraction of the sample variance of $Y$ which is explained by the least squares fit". $R^{2}$ is a crude measure of regression fit. We have better measures of fit, but these require a statistical (not just algebraic) analysis and we will return to these issues later.

The coefficient of determination was introduced by Wright (1921).

**Note (addendum).** Mathematical completion: Two exact hypotheses govern the well-posedness, equivalence, and $[0, 1]$ range of the two displayed expressions for $R^{2}$: (1) *Non-constant outcome*: $\mathop{\mathrm{SST}}\nolimits := \sum _ {i=1}^{n}(Y _ {i} - \bar{Y})^{2} = n s _ {Y}^{2} \gt 0$ (requiring $n \ge 2$ and $𝒀 \notin \mathop{\mathrm{span}}\nolimits\lbrace 𝟏 _ {n}\rbrace$ so the denominator is nonzero); (2) *Intercept in column space*: $𝟏 _ {n} \in \mathop{\mathrm{col}}\nolimits(𝑿)$, which ensures $𝟏 _ {n}^{\prime}\widehat{𝒆} = 0$, $n^{-1}\sum _ {i=1}^{n}\widehat{Y} _ {i} = \bar{Y}$, and $\sum _ {i=1}^{n}(\widehat{Y} _ {i} - \bar{Y})\widehat{e} _ {i} = 0$, so `Result (3.14 analysis of variance)` gives $\mathop{\mathrm{SST}}\nolimits = \mathop{\mathrm{ESS}}\nolimits + \mathop{\mathrm{SSE}}\nolimits$ with $\mathop{\mathrm{ESS}}\nolimits := \sum _ {i=1}^{n}(\widehat{Y} _ {i} - \bar{Y})^{2} \ge 0$ and $\mathop{\mathrm{SSE}}\nolimits := \sum _ {i=1}^{n}\widehat{e} _ {i}^{2} \ge 0$; dividing by $\mathop{\mathrm{SST}}\nolimits \gt 0$ makes $\mathop{\mathrm{ESS}}\nolimits/\mathop{\mathrm{SST}}\nolimits = 1 - \mathop{\mathrm{SSE}}\nolimits/\mathop{\mathrm{SST}}\nolimits$ identical and guarantees $0 \le R^{2} \le 1$ (with $R^{2} = 0 \iff \widehat{𝒀} = 𝟏 _ {n}\bar{Y}$ and $R^{2} = 1 \iff \widehat{𝒆} = 𝟎 _ {n}$). Dropping $𝟏 _ {n} \in \mathop{\mathrm{col}}\nolimits(𝑿)$ breaks equality of the two formulas and allows centered $1 - \mathop{\mathrm{SSE}}\nolimits/\mathop{\mathrm{SST}}\nolimits \lt 0$: for $n = 2, k = 1, 𝑿 = (1, -1)^{\prime}, 𝒀 = (1, 2)^{\prime}$ ($\bar{Y} = 3/2$, $\mathop{\mathrm{SST}}\nolimits = 1/2$), OLS gives $\widehat{\beta} = -1/2$, $\widehat{𝒀} = (-1/2, 1/2)^{\prime}$, and $\widehat{𝒆} = (3/2, 3/2)^{\prime}$, so $1 - \mathop{\mathrm{SSE}}\nolimits/\mathop{\mathrm{SST}}\nolimits = 1 - (9/2)/(1/2) = -8 \lt 0$ while $\mathop{\mathrm{ESS}}\nolimits/\mathop{\mathrm{SST}}\nolimits = 5/(1/2) = 10 \gt 1$. When $𝟏 _ {n} \notin \mathop{\mathrm{col}}\nolimits(𝑿)$ and $𝒀 \ne 𝟎 _ {n}$, only the **uncentered** $R _ {\text{unc}}^{2} := (\sum _ {i=1}^{n}\widehat{Y} _ {i}^{2})/(\sum _ {i=1}^{n} Y _ {i}^{2}) = 1 - (\sum _ {i=1}^{n}\widehat{e} _ {i}^{2})/(\sum _ {i=1}^{n} Y _ {i}^{2})$ satisfies $0 \le R _ {\text{unc}}^{2} \le 1$ unconditionally via $\widehat{𝒀}^{\prime}\widehat{𝒆} = 0$.

**Note.** Section 3.14 Analysis of Variance. Source passage: Ch_03/Ch_03.md, lines 762-768, 771-771; manuscript p. 76.

**Note (references).** (1) Wright, Sewell (1921): “Correlation and causation,” *Journal of Agricultural Research*, 20, 557-585.
