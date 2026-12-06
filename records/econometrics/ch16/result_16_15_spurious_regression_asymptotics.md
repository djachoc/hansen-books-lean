[Econometrics: records](../README.md) / [`ch16`](README.md)

### Result (16.15 spurious regression asymptotics)

**Depends on:** Definition (16.7 demeaned and detrended Brownian motions and Brownian bridge), Theorem 16.5

**Regime.** Two mutually uncorrelated unit-variance i.i.d.-innovation random walks $Y _ t = Y _ {t-1} + e _ {1t}$ (16.10) and $X _ t = X _ {t-1} + e _ {2t}$ (16.11), estimated by simple OLS $Y _ t = \alpha + \beta X _ t + \xi _ t$ (16.12).

**Delivers.** Non-degenerate Brownian functional limit distributions for the sample correlation $\widehat{\rho}$, OLS slope $\widehat{\beta}$ (inconsistency), and $n^{-1/2} T$ (so the classical t-ratio $T$ diverges at rate $n^{1/2}$ under $\beta = 0$).

**Statement.**
For a formal framework assume that the series $Y _ {t}$ and $X _ {t}$ are random walk processes

$$
    \begin{aligned}
    & Y _ {t}=Y _ {t-1}+e _ {1 t}  \qquad (16.10)
    \end{aligned}
$$

$$
    \begin{aligned}
    & X _ {t}=X _ {t-1}+e _ {2 t} \qquad (16.11)
    \end{aligned}
$$

where $\left(e _ {1 t}, e _ {2 t}\right)$ are i.i.d., mean zero, mutually uncorrelated, and normalized to have unit variance. Let $Y _ {t}^{\ast}$ and $X _ {t}^{\ast}$ denote demeaned versions of $Y _ {t}$ and $X _ {t}$. From the FCLT they satisfy

$$
    \left(\frac{1}{\sqrt{n}} Y _ {\lfloor n r\rfloor}^{\ast}, \frac{1}{\sqrt{n}} X _ {\lfloor n r\rfloor}^{\ast}\right) \underset{d}{\longrightarrow}\left(W _ {1}^{\ast}(r), W _ {2}^{\ast}(r)\right)
$$

where $W _ {1}^{\ast}(r)$ and $W _ {2}^{\ast}(r)$ are demeaned Brownian motions.

Applying the CMT the sample correlation has the asymptotic distribution

$$
    \widehat{\rho}=\frac{\frac{1}{n^{2}} \sum _ {i=1}^{n} Y _ {i}^{\ast} X _ {i}^{\ast}}{\left(\frac{1}{n^{2}} \sum _ {i=1}^{n} \mkern0mu Y _ {i}^{\ast 2}\right)^{1 / 2}\left(\frac{1}{n^{2}} \sum _ {i=1}^{n} \mkern0mu X _ {i}^{\ast 2}\right)^{1 / 2}} \underset{d}{\longrightarrow} \frac{\int _ {0}^{1} W _ {1}^{\ast} W _ {2}^{\ast}}{\left(\int _ {0}^{1} \mkern0mu W _ {1}^{\ast 2}\right)^{1 / 2}\left(\int _ {0}^{1} \mkern0mu W _ {2}^{\ast 2}\right)^{1 / 2}} .
$$

The right-hand-side is a random variable. Furthermore it is also non-degenerate (indeed, it is non-zero with probability one). Thus the sample correlation $\widehat{\rho}$ remains random in large samples.

We can also examine the regression estimators. The slope coefficient from a regression of $Y _ {t}$ on $X _ {t}$ has the asymptotic distribution

$$
    \widehat{\beta}=\frac{\frac{1}{n^{2}} \sum _ {i=1}^{n} Y _ {i}^{\ast} X _ {i}^{\ast}}{\frac{1}{n^{2}} \sum _ {i=1}^{n} X _ {i}^{\ast 2}} \xrightarrow[d]{ } \frac{\int _ {0}^{1} W _ {1}^{\ast} W _ {2}^{\ast}}{\int _ {0}^{1} W _ {2}^{\ast 2}} .
$$

This is a non-degenerate random variable. Thus the slope estimator remains random in large samples and does not converge in probability.

Now consider the classical t-ratio $T$. It has the asymptotic distribution

$$
    \frac{1}{n^{1 / 2}} T=\frac{\frac{1}{n^{2}} \sum _ {i=1}^{n} Y _ {i}^{\ast} X _ {i}^{\ast}}{\left(\frac{1}{n^{2}} \sum _ {i=1}^{n} \mkern0mu X _ {i}^{\ast 2}\right)^{1 / 2}\left(\frac{1}{n^{2}} \sum _ {i=1}^{n}\left(Y _ {i}^{\ast}-X _ {i}^{\ast} \widehat{\beta}\right)^{2}\right)^{1 / 2}} \underset{d}{\longrightarrow} \frac{\int _ {0}^{1} W _ {1}^{\ast} W _ {2}^{\ast}}{\left(\int _ {0}^{1} \mkern0mu W _ {2}^{\ast 2}\right)^{1 / 2}\left(\int _ {0}^{1}\left(W _ {1}^{\ast}-W _ {2}^{\ast} \frac{\int _ {0}^{1} W _ {1}^{\ast} W _ {2}^{\ast}}{\int _ {0}^{1} W _ {2}^{\ast 2}}\right)^{2}\right)^{1 / 2}} .
$$

This is non-degenerate. Thus the t-ratio has an asymptotic distribution only after normalization by $n^{1 / 2}$, meaning that the unnormalized t-ratio diverges in probability!

To understand the utter failure of classical inference theory observe that the regression equation is

$$
    Y _ {t}=\alpha+\beta X _ {t}+\xi _ {t} \qquad (16.12)
$$

with true values $\alpha=0$ and $\beta=0$. This means that the error $\xi _ {t}=Y _ {t}$ is a random walk. The latter is considerably more strongly autocorrelated than allowed by stationary regression theory, invalidating conventional standard errors. The latter are too small by an order of magnitude resulting in t-ratios which are misleadingly large.

**Proof.** Not proved separately in source; derived inline in the statement from Theorem 16.5 and the continuous mapping theorem.

**Note (addendum).** Mathematical completion (complete proof of Phillips (1986) spurious regression and dynamic specification (16.13) clarification): More generally than i.i.d. unit-variance innovations, suppose $Y _ {t}$ and $X _ {t}$ are two independent unit-root processes satisfying `Theorem 16.4` with strictly positive long-run variances $\omega _ {1}^{2}, \omega _ {2}^{2} \gt 0$ (initial values $Y _ {0}, X _ {0} = O _ {p}(1)$ cancel in demeaning). By independence and `Theorem 16.5`, $\bigl(n^{-1/2}Y _ {\lfloor nr \rfloor}^{\ast},\thinspace n^{-1/2}X _ {\lfloor nr \rfloor}^{\ast}\bigr) \xrightarrow{d} \bigl(\omega _ {1}W _ {1}^{\ast}(r),\thinspace \omega _ {2}W _ {2}^{\ast}(r)\bigr)$ jointly in $\ell^{\infty}([0, 1]; ℝ^{2})$, where $W _ {1}, W _ {2}$ are independent standard Brownian motions. By the continuous mapping theorem (Phillips (1986, Theorem 1)): (1) Since $\int _ {0}^{1}W _ {j}^{\ast}(r)^{2}\thinspace dr \gt 0$ a.s. ($j = 1, 2$) and, conditional on $W _ {2}$, $\int _ {0}^{1}W _ {1}^{\ast}(r)W _ {2}^{\ast}(r)\thinspace dr \sim \mathrm{N}(0, \sigma _ {W _ {2}}^{2})$ with conditional variance $\sigma _ {W _ {2}}^{2} = \int _ {0}^{1}\int _ {0}^{1}W _ {2}^{\ast}(r)\mathop{\mathrm{cov}}\nolimits(W _ {1}^{\ast}(r), W _ {1}^{\ast}(s))W _ {2}^{\ast}(s)\thinspace dr\thinspace ds = \int _ {0}^{1}\bigl(\int _ {r}^{1}W _ {2}^{\ast}(s)\thinspace ds\bigr)^{2}\thinspace dr \gt 0$ a.s. (since $W _ {2}^{\ast} \not\equiv 0$ a.s.), $\int _ {0}^{1}W _ {1}^{\ast}W _ {2}^{\ast} \ne 0$ a.s., so the slope limit has no atoms. The slope has limit $(\omega _ {1}/\omega _ {2})(\int _ {0}^{1}W _ {1}^{\ast}W _ {2}^{\ast})/(\int _ {0}^{1}W _ {2}^{\ast2})$. The correlation has limit $(\int _ {0}^{1}W _ {1}^{\ast}W _ {2}^{\ast})/\sqrt{(\int _ {0}^{1}W _ {1}^{\ast2})(\int _ {0}^{1}W _ {2}^{\ast2})}$, in which the two scale factors cancel. Consequently $R^{2} = \widehat{\rho}^{2} \xrightarrow{d} (\int _ {0}^{1}W _ {1}^{\ast}W _ {2}^{\ast})^{2}/\bigl[(\int _ {0}^{1}W _ {1}^{\ast2})(\int _ {0}^{1}W _ {2}^{\ast2})\bigr] \in (0, 1)$ a.s. (Cauchy–Schwarz is strict a.s. since $W _ {1}^{\ast}, W _ {2}^{\ast}$ are linearly independent a.s.). (2) The scaled residual variance satisfies $n^{-1}\widehat{\sigma} _ {\xi}^{2} = n^{-2}\sum _ {i=1}^{n}(Y _ {i}^{\ast} - X _ {i}^{\ast}\widehat{\beta})^{2} \xrightarrow{d} \omega _ {1}^{2}\bigl[\int _ {0}^{1}W _ {1}^{\ast2} - (\int _ {0}^{1}W _ {1}^{\ast}W _ {2}^{\ast})^{2}/(\int _ {0}^{1}W _ {2}^{\ast2})\bigr] \gt 0$ a.s. (intercept diverges as $n^{-1/2}\widehat{\alpha} \xrightarrow{d} \omega _ {1}\int _ {0}^{1}W _ {1} - \widehat{\beta} _ {\infty}\omega _ {2}\int _ {0}^{1}W _ {2}$), so $n^{-1/2}T$ converges to the stated non-zero a.s. limit, hence $\vert T\vert \xrightarrow{p} +\infty$ at rate $n^{1/2}$! Meanwhile the Durbin–Watson statistic $DW := \sum _ {t=2}^{n}(\Delta\widehat{\xi} _ {t})^{2}/\sum _ {t=1}^{n}\widehat{\xi} _ {t}^{2}$ satisfies $n\thinspace DW = \bigl(n^{-1}\sum _ {t=2}^{n}(\Delta Y _ {t} - \widehat{\beta}\Delta X _ {t})^{2}\bigr)/\bigl(n^{-2}\sum _ {t=1}^{n}\widehat{\xi} _ {t}^{2}\bigr) \xrightarrow{d} (𝔼[(\Delta Y _ {t})^{2}] + \widehat{\beta} _ {\infty}^{2}𝔼[(\Delta X _ {t})^{2}])/(\omega _ {1}^{2}\int _ {0}^{1}W _ {1\cdot 2}^{\ast2})$, where $W _ {1\cdot 2}^{\ast} := W _ {1}^{\ast} - W _ {2}^{\ast}\int _ {0}^{1}W _ {1}^{\ast}W _ {2}^{\ast}/\int _ {0}^{1}W _ {2}^{\ast2}$ and the cross term $n^{-1}\sum _ {t}\Delta Y _ {t}\Delta X _ {t} \xrightarrow{p} 0$ by independence and the ergodic theorem, so $DW = O _ {p}(n^{-1}) \xrightarrow{p} 0$ (Phillips (1986, Theorem 1(d))), the classic Granger–Newbold diagnostic ($R^{2} \gt DW$). (3) *Important correction to the prose on dynamic regression (16.13)*: In $Y _ {t} = \alpha + \beta X _ {t} + \delta Y _ {t-1} + e _ {1t}$ (with i.i.d. independent $e _ {1t}, e _ {2t}$), adding $Y _ {t-1}$ eliminates the $O _ {p}(n^{1/2})$ t-ratio divergence and makes $\widehat{\beta}$ *super-consistent* ($n\widehat{\beta} = O _ {p}(1) \implies \widehat{\beta} \xrightarrow{p} 0$), **but the classical t-ratio $T _ {\beta}$ in (16.13) is NOT asymptotically $\mathrm{N}(0, 1)$!** Because $X _ {t}$ and $Y _ {t-1}$ are two non-cointegrated $I(1)$ regressors and $X _ {t-1}$ is omitted, $\beta$ cannot be written on a zero-mean $I(0)$ regressor (Sims, Stock, and Watson (1990, Theorem 1)): by FWL, $T _ {\beta} \xrightarrow{d} \bigl[\int _ {0}^{1}W _ {2}^{\ast}\thinspace dW _ {1} - \frac{\int _ {0}^{1}W _ {2}^{\ast}W _ {1}^{\ast}}{\int _ {0}^{1}W _ {1}^{\ast2}}\int _ {0}^{1}W _ {1}^{\ast}\thinspace dW _ {1}\bigr]/\bigl[\int _ {0}^{1}W _ {2}^{\ast2} - \frac{(\int _ {0}^{1}W _ {2}^{\ast}W _ {1}^{\ast})^{2}}{\int _ {0}^{1}W _ {1}^{\ast2}}\bigr]^{1/2}$ (variance ${\approx 1.98}$, nominal $5{\char"25}$ two-sided test rejects $\approx 17{\char"25}$ of the time; Hamilton (1994, pp. 561–562)). Conventional $\mathrm{N}(0, 1)$ $t$-inference requires also including $X _ {t-1}$, i.e., $Y _ {t} = \alpha + \beta _ {0}X _ {t} + \beta _ {1}X _ {t-1} + \delta Y _ {t-1} + e _ {1t} = \alpha + \beta _ {0}\Delta X _ {t} + (\beta _ {0} + \beta _ {1})X _ {t-1} + \delta Y _ {t-1} + e _ {1t}$, where $T _ {\beta _ {0}} \xrightarrow{d} \mathrm{N}(0, 1)$ because $\Delta X _ {t}$ is $I(0)$. **Finite-sample convention.** The displayed $n^{-1/2}T=\widehat{\rho}/\sqrt{1-\widehat{\rho}^{2}}$ is exact with $\widehat{\sigma} _ {\xi}^{2}=\mathrm{RSS}/n$. With the usual $\mathrm{RSS}/(n-2)$ variance estimate, multiply the right-hand side by $\sqrt{(n-2)/n}$. This factor converges to one.

**Note.** Later in Section 16.15, the text notes that augmenting the regression with the lagged dependent variable as $Y _ t = \alpha + \beta X _ t + \delta Y _ {t-1} + e _ t$ (16.13) eliminates the random-walk error ($\delta = 1$) so conventional inference on $\beta$ applies. Section 16.15 Spurious Regression. Source passage: Ch_16/Ch_16.md, lines 845-873, 881-903; manuscript p. 574-575.

**Note (references).** (1) Hamilton, James D. (1994) *Time Series Analysis*, Princeton University Press. · [DOI 10.1515/9780691218632](https://doi.org/10.1515/9780691218632) (2) Phillips, Peter C. B. (1986): “Understanding spurious regressions in econometrics,” *Journal of Econometrics*, 33, 311-340. · [DOI 10.1016/0304-4076(86)90001-1](https://doi.org/10.1016/0304-4076%2886%2990001-1) (3) Sims, C. A., Stock, J. H., and Watson, M. W. (1990), "Inference in Linear Time Series Models with Some Unit Roots", Econometrica 58(1), 113-144. · [DOI 10.2307/2938337](https://doi.org/10.2307/2938337)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch16/SpuriousRegression.lean#L66-L126). Also: [`result_16_15_spurious_regression_asymptotics_t_algebra`](../../../lean/Hansen_METRICS/Ch16/SpuriousRegression.lean#L128-L151), [`result_16_15_spurious_regression_asymptotics_ols_t`](../../../lean/Hansen_METRICS/Ch16/SpuriousRegression.lean#L153-L181)
