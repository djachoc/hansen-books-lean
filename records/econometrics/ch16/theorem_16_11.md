[Econometrics: records](../README.md) / [`ch16`](README.md)

### Theorem 16.11

**Depends on:** Definition (16.7 demeaned and detrended Brownian motions and Brownian bridge), Theorem 16.5, Theorem 16.6, Theorem 16.9, Theorem 16.10, Theorem 3.5

**Regime.** Random walk $Y _ t = Y _ {t-1} + e _ t$ under the assumptions of Theorem 16.9, estimated by OLS in an AR(1) with an intercept or with an intercept and linear time trend.

**Delivers.** Dickey-Fuller coefficient and t-ratio limit distributions with demeaned standard Brownian motion $W^\ast$ (fitted intercept) and detrended standard Brownian motion $W^{\ast\ast}$ (fitted intercept and linear trend).

**Statement.**
**Theorem 16.11** Under the assumptions of Theorem 16.9, for the case of an estimated AR(1) with an intercept

$$
    \begin{gathered}
    n(\widehat{\alpha}-1) \underset{d}{\longrightarrow} \frac{\int _ {0}^{1} W^{\ast} d W}{\int _ {0}^{1} W^{\ast 2}} \cr
    T \underset{d}{\longrightarrow} \frac{\int _ {0}^{1} W^{\ast} d W}{\left(\int _ {0}^{1} W^{\ast 2}\right)^{1 / 2}} .
    \end{gathered}
$$

For the case of an estimated AR(1) with an intercept and linear time trend

$$
    \begin{gathered}
    n(\widehat{\alpha}-1) \underset{d}{\longrightarrow} \frac{\int _ {0}^{1} W^{\ast \ast} d W}{\int _ {0}^{1} W^{\ast \ast 2}} \cr
    T \underset{d}{\longrightarrow} \frac{\int _ {0}^{1} W^{\ast \ast} d W}{\left(\int _ {0}^{1} W^{\ast \ast 2}\right)^{1 / 2}} .
    \end{gathered}
$$

**Proof.**
Suppose that $Y _ {t}$ is a random walk and we estimate an AR(1) model with an intercept. The estimated model is $Y _ {t}=\mu+\alpha Y _ {t-1}+e _ {t}$. By the Frisch-Waugh-Lovell Theorem (Theorem 3.5) the least squares estimator $\widehat{\alpha}$ of $\alpha$ can be written as the simple regression using the demeaned series $Y _ {t}^{\ast}$. That is, the normalized estimator is

$$
    n(\widehat{\alpha}-1)=\frac{\frac{1}{n} \sum _ {t=1}^{n-1} Y _ {t}^{\ast} e _ {t+1}}{\frac{1}{n^{2}} \sum _ {t=1}^{n-1} Y _ {t}^{\ast 2}}
$$

where $Y _ {t}^{\ast}=Y _ {t}-\bar{Y}$ with $\bar{Y}=\frac{1}{n} \sum _ {t=1}^{n-1} Y _ {t}$. By Theorems 16.5.1 and 16.6 the calculations from the previous section show that

$$
    n(\widehat{\alpha}-1) \underset{d}{\rightarrow} \frac{\int _ {0}^{1} W^{\ast} d W}{\int _ {0}^{1} W^{\ast 2}} .
$$

This is similar to the distribution in Theorem 16.9. This is known as the Dickey-Fuller coefficient distribution for the case of an included intercept.

Similarly if we estimate an AR(1) model with an intercept and trend the estimated model is $Y _ {t}=$ $\mu+\beta t+\alpha Y _ {t-1}+e _ {t}$. By the Frisch-Waugh-Lovell Theorem this is equivalent to regression on the detrended series $Y _ {t}^{\ast \ast}$. Applying Theorems 16.5.2 and 16.6, we find

$$
    n(\widehat{\alpha}-1) \underset{d}{\rightarrow} \frac{\int _ {0}^{1} W^{\ast \ast} d W}{\int _ {0}^{1} W^{\ast \ast 2}} .
$$

This is known as the Dickey-Fuller coefficient distribution for the case of an included intercept and linear trend.

Similar results arise for the t-ratios. We summarize the results in the following theorem.

**Note (addendum).** Mathematical completion: Assume $\sigma^{2} = 𝔼[e _ {t}^{2}] \gt 0$ (and $n \ge 4$; initial $Y _ {0}$ cancels out of both $Y _ {t}^{\ast}$ and $Y _ {t}^{\ast\ast}$ identically). A crucial measurability point for Lean-4 formalization is that `Theorem 16.6` *cannot* be applied directly to $X _ {t} = Y _ {t}^{\ast}$ or $X _ {t} = Y _ {t}^{\ast\ast}$ because $\bar{Y} = \frac{1}{n-1}\sum _ {s=1}^{n-1}Y _ {s}$ and the OLS trend projection $\widehat{\gamma} _ {n} = \bigl(\sum _ {s=1}^{n-1}X _ {s}X _ {s}^{\prime}\bigr)^{-1}\sum _ {s=1}^{n-1}X _ {s}Y _ {s}$ ($X _ {s} = (1, s)^{\prime}$) depend on future values $Y _ {t+1}, \dots, Y _ {n-1} \notin ℱ _ {t}$, violating the adaptedness premise $X _ {t} \in ℱ _ {t}$ of `Theorem 16.6`! Instead, expand the finite-sample Frisch–Waugh–Lovell numerator (`Theorem 3.5`, over the $n - 1$ regression observations $s = 1, \dots, n - 1$, where $\frac{1}{n-1}\sum _ {s=1}^{n-1}Y _ {s} = \bar{Y} _ {n} + O _ {p}(n^{-1/2})$ so $n^{-1/2}(\frac{1}{n-1}\sum _ {s=1}^{n-1}Y _ {s} - \bar{Y} _ {n}) = O _ {p}(n^{-1}) = o _ {p}(1){}$): (1) *Intercept case*: $\frac{1}{n}\sum _ {t=1}^{n-1}Y _ {t}^{\ast}e _ {t+1} = \frac{1}{n}\sum _ {t=1}^{n-1}Y _ {t}e _ {t+1} - \bigl(n^{-1/2}\bar{Y}\bigr)\bigl(n^{-1/2}\sum _ {t=1}^{n-1}e _ {t+1}\bigr)$, where every summand in the first term has $Y _ {t} \in ℱ _ {t}$ and `Theorem 16.1` + the exact telescoping identity in `Theorem 16.9` yield *joint* convergence $\bigl(n^{-1}\sum _ {t=1}^{n-1}Y _ {t}e _ {t+1},\thinspace n^{-1/2}\bar{Y},\thinspace n^{-1/2}\sum _ {t=1}^{n-1}e _ {t+1},\thinspace n^{-2}\sum _ {t=1}^{n-1}Y _ {t}^{\ast2}\bigr) \xrightarrow{d} \bigl(\sigma^{2}\int _ {0}^{1}W\thinspace dW,\thinspace \sigma\int _ {0}^{1}W,\thinspace \sigma W(1),\thinspace \sigma^{2}\int _ {0}^{1}W^{\ast2}\bigr)$, giving $\frac{1}{n}\sum _ {t=1}^{n-1}Y _ {t}^{\ast}e _ {t+1} \xrightarrow{d} \sigma^{2}\bigl[\int _ {0}^{1}W\thinspace dW - (\int _ {0}^{1}W)W(1)\bigr] = \sigma^{2}\int _ {0}^{1}W^{\ast}\thinspace dW$ (with $\int _ {0}^{1}W^{\ast}\thinspace dW = \frac{1}{2}(W(1)^{2} - 1) - W(1)\int _ {0}^{1}W$) and $\int _ {0}^{1}W^{\ast2} \gt 0$ a.s. (since $W$ is non-constant a.s.). (2) *Intercept-and-trend case*: Because deterministic $X _ {t} = (1, t)^{\prime}$ is $ℱ _ {t}$-measurable, $\frac{1}{n}\sum _ {t=1}^{n-1}Y _ {t}^{\ast\ast}e _ {t+1}$ ${} = \frac{1}{n}\sum _ {t=1}^{n-1}Y _ {t}e _ {t+1} - \bigl(n^{-1/2}\widehat{\gamma} _ {n}^{\prime}D _ {n}\bigr)\bigl(n^{-1/2}D _ {n}^{-1}\sum _ {t=1}^{n-1}X _ {t}e _ {t+1}\bigr) \xrightarrow{d} \sigma^{2}\bigl[\int _ {0}^{1}W\thinspace dW - (\int _ {0}^{1}WX^{\prime})(\int _ {0}^{1}XX^{\prime})^{-1}(\int _ {0}^{1}X\thinspace dW)\bigr]$ ${} = \sigma^{2}\int _ {0}^{1}W^{\ast\ast}\thinspace dW$ jointly with $n^{-2}\sum _ {t=1}^{n-1}Y _ {t}^{\ast\ast2} \xrightarrow{d} \sigma^{2}\int _ {0}^{1}W^{\ast\ast2} \gt 0$ a.s. (since $W \notin \mathop{\mathrm{span}}\nolimits\lbrace1, r\rbrace$ a.s.), and $\widehat{\sigma}^{2} \xrightarrow{p} \sigma^{2}$ by FWL residual algebra (Dickey and Fuller (1979, Theorem 4.2)). Note also two crucial scope facts: if the true DGP is a random walk *with nonzero drift* $Y _ {t} = \mu _ {0} + Y _ {t-1} + e _ {t}$ ($\mu _ {0} \ne 0$), the intercept-plus-trend limits in `Theorem 16.11` remain completely invariant to $\mu _ {0}$ (since $Y _ {t} = Y _ {0} + \mu _ {0}t + S _ {t}$ and $(1, t)^{\prime}$ projects out $Y _ {0} + \mu _ {0}t$), whereas in the *intercept-only* regression $\mu _ {0}t$ is not projected out and dominates $S _ {t}$, making $n^{3/2}(\widehat{\alpha} - 1) \xrightarrow{d} \mathrm{N}(0, 12\sigma^{2}/\mu _ {0}^{2})$ and $T \xrightarrow{d} \mathrm{N}(0, 1)$ (West (1988, Theorem 1))! Finally, replacing OLS detrending by local-to-unity GLS quasi-differencing at $\bar{c} = -7$ (intercept) and $\bar{c} = -13.5$ (linear trend) yields the Elliott, Rothenberg, and Stock (1996, Theorem 2) DF-GLS test with substantially higher local asymptotic power.

**Note.** Derived in Section 16.10 immediately preceding the theorem box by applying the Frisch-Waugh-Lovell Theorem (Theorem 3.5), Theorem 16.5, and Theorem 16.6. Section 16.10 AR(1) Estimation with an Intercept. Source passage: Ch_16/Ch_16.md, lines 527-543; proof lines 499-511, 517-525; manuscript p. 564.

**Note (references).** (1) Dickey, David A. and Wayne A. Fuller (1979): “Distribution of the estimators for autoregressive time series with a unit root,” *Journal of the American Statistical Association*, 74, 427-431. · [DOI 10.1080/01621459.1979.10482531](https://doi.org/10.1080/01621459.1979.10482531) (2) Elliott, Graham, Thomas J. Rothenberg, and James H. Stock (1996): “Efficient tests for an autoregressive unit root,” *Econometrica*, 64, 813-836. · [DOI 10.2307/2171846](https://doi.org/10.2307/2171846) (3) West, Kenneth D. (1988): “Asymptotic normality, when regressors have a unit root,” *Econometrica*, 56, 1397-1417. · [DOI 10.2307/1913104](https://doi.org/10.2307/1913104)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch16/DickeyFullerAffineLimit.lean#L130-L322)
