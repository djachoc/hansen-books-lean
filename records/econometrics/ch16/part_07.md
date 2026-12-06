[Econometrics: records](../README.md) / [`ch16`](../ch16.md) / part 7 of 8

### Definition (16.18 VECM trend specifications)

**Depends on:** Definition 16.5

**Statement.**
The role of intercepts and trends in cointegrating VECMs gives rise to distinct models. We list some major options.

1. **Trend Model 1**. This specification has no intercept or trend terms

$$
    \Delta Y _ {t}=\alpha \beta^{\prime} Y _ {t-1}+\Gamma(\mathrm{L}) \Delta Y _ {t-1}+e _ {t} .
$$

This is convenient for pedagogy but is not relevant for empirical applications. In Stata use option `trend(none)`.

2. **Trend Model 2**. This specification is appropriate for non-trended series such as interest rates. In this model the intercept is in the cointegrating relationship

$$
    \Delta Y _ {t}=\alpha\left(\beta^{\prime} Y _ {t-1}+\mu\right)+\Gamma(\mathrm{L}) \Delta Y _ {t-1}+e _ {t} .
$$

In Stata use option `trend(rconstant)`.

3. **Trend Model 3**. This is appropriate for series which have possible linear trends. This model has an unconstrained intercept

$$
    \Delta Y _ {t}=\alpha \beta^{\prime} Y _ {t-1}+\Gamma(\mathrm{L}) \Delta Y _ {t-1}+a+e _ {t} .
$$

In this model the level series $Y _ {t}$ is the sum of a linear time trend and a unit root process. The equilibrium error $\beta^{\prime} Y _ {t}$ is stationary so eliminates the linear time trend and the unit root component. In Stata use option `trend(constant)`.

4. **Trend Model 4**. This model extends the VECM model to allow a linear trend in the cointegrating relationship. This model is

$$
    \Delta Y _ {t}=\alpha\left(\beta^{\prime} Y _ {t-1}+\mu t\right)+\Gamma(\mathrm{L}) \Delta Y _ {t-1}+a+e _ {t} .
$$

In this model the level series $Y _ {t}$ is the sum of a linear time trend and a unit root process. The equilibrium error $\beta^{\prime} Y _ {t}$ contains a linear time trend and a stationary process. Thus the cointegrating vector $\beta$ only eliminates the unit root, not the time trend component. In Stata use option `trend(rtrend)`.

5. **Trend Model 5**. This is a further extension allowing an unconstrained trend term

$$
    \Delta Y _ {t}=\alpha \beta^{\prime} Y _ {t-1}+\Gamma(\mathrm{L}) \Delta Y _ {t-1}+a+b t+e _ {t} .
$$

In this model the unconstrained trend induces a quadratic time trend into the levels series $Y _ {t}$. This is not a typical modeling choice for applied economic time series. In Stata use option `trend(trend)`.

**Note (addendum).** Mathematical completion: Under the $\text{non-}I(2)$ rank conditions of `Theorem 16.18` (with $\Gamma^{\ast}(1) := 𝑰 _ {m} - \Gamma(1)$ and impact matrix $\boldsymbol{\Xi} := \beta _ {\perp}(\alpha _ {\perp}^{\prime}\Gamma^{\ast}(1)\beta _ {\perp})^{-1}\alpha _ {\perp}^{\prime}$), decomposing any deterministic term into the orthogonal projections $𝑰 _ {m} = \alpha(\alpha^{\prime}\alpha)^{-1}\alpha^{\prime} + \alpha _ {\perp}(\alpha _ {\perp}^{\prime}\alpha _ {\perp})^{-1}\alpha _ {\perp}^{\prime}$ yields the exact levels and equilibrium-error deterministic polynomials across all five Johansen models (Johansen (1995, Section 5.7); Lütkepohl (2005, Section 6.4)): (1) *Model 1*: $𝔼[Y _ {t}] = \beta _ {\perp}\gamma _ {0}$ (from initial conditions), $𝔼[\beta^{\prime}Y _ {t}] = 0$ (${0}$ deterministic parameters). (2) *Model 2* ($a = \alpha\mu$, $\alpha _ {\perp}^{\prime}a = 0$): $𝔼[\Delta Y _ {t}] = 0$ (zero drift in levels!) and $𝔼[\beta^{\prime}Y _ {t}] = -\mu$ ($r$ free intercept parameters). (3) *Model 3* (unrestricted $a \in ℝ^{m}$): $Y _ {t}$ has linear drift $\boldsymbol{\Xi}a\thinspace t$ (nonzero iff $\alpha _ {\perp}^{\prime}a \ne 0$, which vanishes under $\beta^{\prime}\boldsymbol{\Xi} = 0$ so $\beta^{\prime}Y _ {t}$ is trend-free with $𝔼[\beta^{\prime}Y _ {t}] = (\alpha^{\prime}\alpha)^{-1}\alpha^{\prime}(\Gamma^{\ast}(1)\boldsymbol{\Xi} - 𝑰 _ {m})a$; $m$ free parameters). (4) *Model 4* ($\alpha(\beta^{\prime}Y _ {t-1} + \mu t) + a$): $𝔼[\Delta Y _ {t}] = \tau _ {1}$ is unrestricted in $ℝ^{m}$ (specifically $\beta^{\prime}\tau _ {1} = -\mu$ and $\beta _ {\perp}^{\prime}\tau _ {1}$ determined by $\alpha _ {\perp}^{\prime}a$), so $Y _ {t}$ has linear trend $\tau _ {1}t$ and $\beta^{\prime}Y _ {t} + \mu(t + 1)$ is stationary ($m + r$ free parameters). (5) *Model 5* (unrestricted $a + b t$): $\alpha _ {\perp}^{\prime}b \ne 0$ accumulates twice via $\Delta Y _ {t}$ to induce a quadratic trend $\frac{1}{2}\boldsymbol{\Xi}b\thinspace t^{2}$ in $Y _ {t}$ (cancelled by $\beta^{\prime}\boldsymbol{\Xi} = 0$, leaving at most a linear trend in $\beta^{\prime}Y _ {t}$; ${2}m$ free parameters). Notice the nested hierarchy $\text{Model 1} \subset \text{Model 2} \subset \text{Model 3} \subset \text{Model 4} \subset \text{Model 5}$ with parameter dimensions $0 \lt r \lt m \lt m + r \lt 2m$.

**Note.** Lists the five Johansen VECM deterministic specifications: Trend Model 1 (no intercept or trend), Trend Model 2 (restricted intercept $\alpha(\beta' Y _ {t-1} + \mu){}$), Trend Model 3 (unrestricted intercept $a$), Trend Model 4 (restricted linear trend $\alpha(\beta' Y _ {t-1} + \mu t) + a$), and Trend Model 5 (unrestricted linear trend $a + b t$), along with their Stata `vec` options. Section 16.18 Role of Intercept and Trend. Source passage: Ch_16/Ch_16.md, lines 1051-1078; manuscript p. 582-583.

**Note (references).** (1) Johansen, Soren (1995): *Likelihood-Based Inference in Cointegrated Vector Auto-Regressive Models*, Oxford University Press. · [DOI 10.1093/0198774508.001.0001](https://doi.org/10.1093/0198774508.001.0001) (2) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)

---

### Definition (16.19 cointegrating regression and Engle-Granger statistic)

**Depends on:** Definition 16.5, Definition (16.13 Augmented Dickey-Fuller statistic), Definition (16.18 VECM trend specifications)

**Statement.**
Partition $Y _ {t}=\left(Y _ {1 t}, Y _ {2 t}\right)$ and reparameterize $\beta$ as $(1,-\beta)$. Thus the first component of the cointegrating vector has been normalized to one (this requires that the true value is non-zero) and the remainder multiplied by -1. The coefficient of interest is $\beta$. Least squares is fit either to the equation

$$
    Y _ {1 t}=\mu+\beta^{\prime} Y _ {2 t}+u _ {1 t} \qquad (16.21)
$$

(for Trend Models 1 or 2) or to the equation

$$
    Y _ {1 t}=\mu+\theta t+\beta^{\prime} Y _ {2 t}+u _ {1 t} \qquad (16.22)
$$

(for Trend Models 3 or 4).

Define $u _ {2 t}=\Delta Y _ {2 t}, u _ {t}=\left(u _ {1 t}, u _ {2 t}^{\prime}\right)^{\prime}$, and the long-run covariance matrix $\Omega=\Sigma+\Lambda+\Lambda^{\prime}$ where $\Sigma=$ $𝔼\left[u _ {t} u _ {t-\ell}^{\prime}\right]$ and $\Lambda=\sum _ {\ell=1}^{\infty} 𝔼\left[u _ {t-\ell} u _ {t}^{\prime}\right]$. Partition the covariance matrices conformably with $Y$, e.g.

$$
    \Omega=\left[\begin{array}{ll}
    \Omega _ {11} & \Omega _ {12} \cr
    \Omega _ {21} & \Omega _ {22}
    \end{array}\right] .
$$

We are often interested in testing the hypothesis of no cointegration:

$$
    \begin{aligned}
    & ℍ _ {0}: r=0 \cr
    & ℍ _ {1}: r\gt0 .
    \end{aligned}
$$

When $\beta$ is unknown, Engle and Granger (1987) proposed testing the null hypothesis of no cointegration by applying the ADF test to the least squares residual $\widehat{u} _ {1 t}$ from either (16.21) or (16.22). The asymptotic null distribution is different from the Dickey-Fuller distribution since under $ℍ _ {0}$ the estimated regression is spurious so the least squares estimator is inconsistent. The asymptotic distribution of the statistic was worked out by Phillips and Ouliaris (1990) by combining the theory of spurious regression with Dickey-Fuller distribution theory. Let $\mathrm{EG} _ {p}$ denote the Engle-Granger ADF statistic with $p$ autoregressive lags in the ADF regression.

**Note (printed slip).** The variance definition before Theorem 16.19 prints $\Sigma = 𝔼[u _ t u _ {t-\ell}']$ with an unbound lag subscript $\ell$; read $\Sigma = 𝔼[u _ t u _ t']$.

**Note (addendum).** Mathematical completion: Here $Y _ {1t} \in ℝ$ is scalar and $Y _ {2t} \in ℝ^{m-1}$ ($m \ge 2$), so $\beta \in ℝ^{m-1}$ in (16.21)–(16.22) has $m - 1$ slope parameters (normalizing the first entry of the $m \times 1$ cointegrating vector $\widetilde{\beta} = (1, -\beta^{\prime})^{\prime}$ to ${1}$, which is valid *only* if the true cointegrating space has $\widetilde{\beta} _ {1} \ne 0$ and cointegrating rank $r = 1$; if $r \ge 2$, $\beta$ in (16.21) is under-identified without $r - 1$ further restrictions on $Y _ {2t}$!). For the partitioned long-run covariance $\Omega = \Sigma + \Lambda + \Lambda^{\prime}$ of $u _ {t} = (u _ {1t}, \Delta Y _ {2t}^{\prime})^{\prime}$ to be well-defined and finite under $ℍ _ {1}$, assume $u _ {t}$ is weakly stationary with $𝔼[u _ {t}] = 0$ (in (16.22), $\Delta Y _ {2t}$ is centered around its drift $𝔼[\Delta Y _ {2t}]$ so $u _ {2t} := \Delta Y _ {2t} - 𝔼[\Delta Y _ {2t}]$) and $\sum _ {\ell=-\infty}^{\infty}\Vert 𝔼[u _ {t}u _ {t-\ell}^{\prime}]\Vert \lt \infty$. In the Engle–Granger test, because $\widehat{u} _ {1t}$ from (16.21) or (16.22) already has zero sample mean (and zero sample trend in (16.22)), the second-stage ADF regression on $\widehat{u} _ {1t}$ is estimated *without* an intercept or time trend: $\Delta\widehat{u} _ {1t} = (\rho - 1)\widehat{u} _ {1,t-1} + \sum _ {j=1}^{p-1}\gamma _ {j}\Delta\widehat{u} _ {1,t-j} + \widehat{v} _ {t}$ (note $\mathrm{EG} _ {p}$ denotes the t-ratio on $\widehat{u} _ {1,t-1}$ in an $\mathop{\mathrm{AR}}\nolimits(p)$ residual model, i.e. $p - 1$ lagged differences $\Delta\widehat{u} _ {1,t-j}$).

**Note.** Defines the normalized single-equation cointegrating regressions $Y _ {1t} = \mu + \beta' Y _ {2t} + u _ {1t}$ (16.21) and $Y _ {1t} = \mu + \theta t + \beta' Y _ {2t} + u _ {1t}$ (16.22) for $r = 1$, the partitioned long-run covariance matrix $\Omega = \Sigma + \Lambda + \Lambda'$ of $u _ t = (u _ {1t}, \Delta Y _ {2t}')'$, the no-cointegration null $ℍ _ 0: r = 0$, and the residual-based Engle-Granger statistic $\mathrm{EG} _ p$. Section 16.19 Cointegrating Regression. Source passage: Ch_16/Ch_16.md, lines 1084-1105, 1125-1132, 1136-1136; manuscript p. 583-584.

**Note (references).** (1) Engle, Robert F. and Clive W. J. Granger (1987): “Co-integration and error correction: Representation, estimation and testing,” *Econometrica*, 55, 251-276. · [DOI 10.2307/1913236](https://doi.org/10.2307/1913236) (2) Phillips, Peter C. B. and Sam Ouliaris (1990): “Asymptotic properties of residual based tests for cointegration,” *Econometrica*, 58, 165-193. · [DOI 10.2307/2938339](https://doi.org/10.2307/2938339)

---

### Theorem 16.19

**Depends on:** Theorem 16.4, Theorem 16.5, Theorem 16.7, Definition (16.19 cointegrating regression and Engle-Granger statistic), Theorem 14.9

**Regime.** Cointegrated system with single normalized cointegrating relation (16.21) or (16.22) where $u _ t = (u _ {1t}, \Delta Y _ {2t}')'$ satisfies Theorem 16.4 and $\Omega _ {22} \gt 0$.

**Delivers.** Super-consistent $O _ p(n^{-1})$ rate and non-standard limit distribution $n(\widehat{\beta} - \beta) \xrightarrow{d} (\int _ 0^1 X X')^{-1}(\int _ 0^1 X dB _ 1 + \Sigma _ {21} + \Lambda _ {21})$ for the cointegrating OLS estimator.

**Statement.**
**Theorem 16.19** If $u _ {t}$ satisfies the conditions of Theorem 16.4 and $\Omega _ {22}\gt0$ then the least squares estimator satisfies

$$
    n(\widehat{\beta}-\beta) \underset{d}{\rightarrow}\left(\int _ {0}^{1} X X^{\prime}\right)^{-1}\left(\int _ {0}^{1} X d B _ {1}+\Sigma _ {21}+\Lambda _ {21}\right)
$$

where $B(r)=\left(B _ {1}(r), B _ {2}(r)\right)$ is a vector Brownian motion with covariance matrix $\Omega$ and $X(r)$ is determined by the model:

Trend Model 1 or 2 estimated by (16.21): $X=B _ {2}^{\ast}$ (demeaned $B _ {2}(r)$ ).

Trend Model 3 or 4 estimated by (16.22): $X=B _ {2}^{\ast \ast}$ (detrended $B _ {2}(r)$ ).

**Referenced equations:**

$$
    Y _ {1 t}=\mu+\beta^{\prime} Y _ {2 t}+u _ {1 t} \qquad (16.21)
$$

$$
    Y _ {1 t}=\mu+\theta t+\beta^{\prime} Y _ {2 t}+u _ {1 t} \qquad (16.22)
$$

**Proof.**
Set $Y _ {2 t}^{\ast}=Y _ {2 t}-\bar{Y} _ {2}$. The estimator satisfies

$$
    n(\widehat{\beta}-\beta)=\left(\frac{1}{n^{2}} \sum _ {t=1}^{n} \mkern0mu Y _ {2 t}^{\ast} \mkern0mu Y _ {2 t}^{\ast \prime}\right)^{-1}\left(\frac{1}{n} \sum _ {t=1}^{n} \mkern0mu Y _ {2 t}^{\ast} u _ {1 t}\right) .
$$

Set $S _ {t}=\sum _ {i=1}^{t} u _ {t}$. Theorems 16.4 and 16.5 imply $S _ {\lfloor n r\rfloor} \xrightarrow[d]{ } B(r)$ and $Y _ {2\lfloor n r\rfloor}^{\ast} \xrightarrow[d]{ } B _ {2}^{\ast}(r)$. By the continuous mapping theorem

$$
    \frac{1}{n^{2}} \sum _ {t=1}^{n} Y _ {2 t}^{\ast} Y _ {2 t}^{\ast \prime} \underset{d}{\longrightarrow} \int _ {0}^{1} B _ {2}^{\ast} B _ {2}^{\ast \prime} .
$$

By Theorem 16.7 and the WLLN

$$
    \frac{1}{n} \sum _ {t=1}^{n} Y _ {2 t}^{\ast} u _ {1 t}=\frac{1}{n} \sum _ {t=1}^{n} Y _ {2 t-1}^{\ast} u _ {1 t}+\frac{1}{n} \sum _ {t=1}^{n} u _ {2 t} u _ {1 t}+o _ {p}(1) \underset{d}{\longrightarrow} \int _ {0}^{1} B _ {2}^{\ast} d B _ {1}+\Lambda _ {21}+\Sigma _ {21} .
$$

Together we obtain the stated result.

**Note (printed slip).** In the proof (which treats the intercept case (16.21)), the text prints $S _ t = \sum _ {i=1}^t u _ t$ (summand subscript $t$ for $i$) and writes $S _ {\lfloor nr \rfloor} \xrightarrow{d} B(r)$ and $Y _ {2\lfloor nr \rfloor}^\ast \xrightarrow{d} B _ 2^\ast(r)$ without the $n^{-1/2}$ scaling factors; read $S _ t = \sum _ {i=1}^t u _ i$, $n^{-1/2} S _ {\lfloor nr \rfloor} \xrightarrow{d} B(r)$, and $n^{-1/2} Y _ {2\lfloor nr \rfloor}^\ast \xrightarrow{d} B _ 2^\ast(r)$.

**Note (addendum).** Mathematical completion: Three mathematical points complete the proof across all four trend models and explain why OLS $t$-ratios fail (Stock (1987, Proposition 2), Park and Phillips (1988), Phillips and Durlauf (1986)): (1) *Invertibility of* $\int _ {0}^{1}XX^{\prime}$ *from* $\Omega _ {22} \gt 0$ *and extension to (16.22)*: Strict positive definiteness $\Omega _ {22} \gt 0$ (`Definition 16.3`) means $Y _ {2t}$ is *not* internally cointegrated (if $c^{\prime}Y _ {2t} \sim I(0)$ for $c \ne 0$, $\Omega _ {22}c = 0$ makes $\int _ {0}^{1}XX^{\prime}$ singular and $\beta$ unidentifiable!). When $\Omega _ {22} \gt 0$, for every $c \in ℝ^{m-1} \setminus \lbrace0\rbrace$, $c^{\prime}X(r)$ is a non-degenerate demeaned or detrended scalar Brownian motion of variance $c^{\prime}\Omega _ {22}c \gt 0$, and $\lambda _ {\min}(\int _ {0}^{1}XX^{\prime}) \gt 0$ a.s.: for fixed distinct $r _ {1}, \dots, r _ {m-1} \in (0, 1)$ the square matrix $[X(r _ {1}), \dots, X(r _ {m-1})]$ has a non-degenerate Gaussian law and is a.s. invertible, while a singular $\int _ {0}^{1}XX^{\prime}$ would give some $c \ne 0$ with $c^{\prime}X(r) = 0$ for all $r$ by path continuity (a $\text{fixed-}c$ a.s. statement does not extend to all $c$ by continuity alone). In the trend regression (16.22) (Models 3–4, where $\Delta Y _ {2t} = \gamma _ {2} + u _ {2t}$ may have nonzero drift $\gamma _ {2}$), Frisch–Waugh–Lovell (`Theorem 3.5`) projects $(1, t)^{\prime}$ out of both $Y _ {2t}$ and $u _ {1t}$: $\gamma _ {2}t$ is annihilated identically from $Y _ {2t}^{\ast\ast}$, while $n^{-1}\sum _ {t=1}^{n}Y _ {2t}^{\ast\ast}\widetilde{u} _ {1t}$ ${} = n^{-1}\sum _ {t=1}^{n}Y _ {2t}^{\ast\ast}u _ {1t} - \bigl(n^{-3/2}\sum _ {t=1}^{n}Y _ {2t}^{\ast\ast}d _ {t}^{\prime}\Upsilon _ {n}\bigr)\bigl(\Upsilon _ {n}^{-1}\sum _ {t=1}^{n}d _ {t}d _ {t}^{\prime}\Upsilon _ {n}^{-1}\bigr)^{-1}\bigl(n^{-1/2}\Upsilon _ {n}^{-1}\sum _ {t=1}^{n}d _ {t}u _ {1t}\bigr)$ ${} = n^{-1}\sum _ {t=1}^{n}Y _ {2t}^{\ast\ast}u _ {1t} - 0$ (exact sample orthogonality $\sum Y _ {2t}^{\ast\ast}d _ {t}^{\prime} = 0$!), and expanding $Y _ {2t}^{\ast\ast} = S _ {2,t-1} + u _ {2t} - \widetilde{\Pi} _ {2}d _ {t}$, where $\widetilde{\Pi} _ {2}$ is the least squares coefficient of $S _ {2,t-1} + u _ {2t}$ on $d _ {t}$ (exact, since $Y _ {2t} = Y _ {2,0} + \gamma _ {2}t + S _ {2,t-1} + u _ {2t}$ and $Y _ {2,0} + \gamma _ {2}t$ lies in the span of $d _ {t}$; with the coefficient $\widehat{\Pi} _ {2}$ of $Y _ {2t}$ itself, $n^{-1/2}\widehat{\Pi} _ {2}D _ {n}$ diverges at rate $n^{1/2}$ when $\gamma _ {2} \ne 0$), gives $\frac{1}{n}\sum _ {t=1}^{n}Y _ {2t}^{\ast\ast}u _ {1t} = \frac{1}{n}\sum _ {t=1}^{n}S _ {2,t-1}u _ {1t} + \frac{1}{n}\sum _ {t=1}^{n}u _ {2t}u _ {1t} - \bigl(n^{-1/2}\widetilde{\Pi} _ {2}D _ {n}\bigr)\bigl(n^{-1/2}D _ {n}^{-1}\sum _ {t=1}^{n}d _ {t}u _ {1t}\bigr) \xrightarrow{d} \int _ {0}^{1}B _ {2}^{\ast\ast}\thinspace dB _ {1} + \Lambda _ {21} + \Sigma _ {21}$ jointly with $n^{-2}\sum _ {t=1}^{n}Y _ {2t}^{\ast\ast}Y _ {2t}^{\ast\ast\prime} \xrightarrow{d} \int _ {0}^{1}B _ {2}^{\ast\ast}B _ {2}^{\ast\ast\prime}$ by the $(m \times m)$ off-diagonal block of `Theorem 16.7`! (2) *Endogeneity / serial-correlation decomposition*: Decompose $B _ {1}(r) = \Omega _ {12}\Omega _ {22}^{-1}B _ {2}(r) + B _ {1\cdot 2}(r)$, where $B _ {1\cdot 2}$ has conditional long-run variance $\omega _ {1\cdot 2}^{2} := \Omega _ {11} - \Omega _ {12}\Omega _ {22}^{-1}\Omega _ {21}$ and is *independent* of $B _ {2}$ (hence of $X$). Then $\int _ {0}^{1}X\thinspace dB _ {1} + \Sigma _ {21} + \Lambda _ {21} = \int _ {0}^{1}X\thinspace dB _ {1\cdot 2} + \bigl(\int _ {0}^{1}X\thinspace dB _ {2}^{\prime}\bigr)\Omega _ {22}^{-1}\Omega _ {21} + \Delta _ {21}$ ($\Delta _ {21} := \Sigma _ {21} + \Lambda _ {21} = \sum _ {\ell=0}^{\infty}𝔼[u _ {2,t-\ell}u _ {1t}]$). Conditional on $B _ {2}$, $(\int _ {0}^{1}XX^{\prime})^{-1}\int _ {0}^{1}X\thinspace dB _ {1\cdot 2} \sim \mathrm{N}\bigl(0, \omega _ {1\cdot 2}^{2}(\int _ {0}^{1}XX^{\prime})^{-1}\bigr)$ is zero-mean *mixed normal* (giving standard $\mathrm{N}(0, 1)$ $t$-ratios when scaled by $\widehat{\omega} _ {1\cdot 2}$!), whereas $\Omega _ {21} \ne 0$ (long-run regressor endogeneity) and $\Delta _ {21} \ne 0$ (one-sided cross-correlation) induce finite-sample second-order bias and non-pivotal skewness so classical OLS $t$-statistics fail unless $\Omega _ {21} = 0$ and $\Delta _ {21} = 0$. (3) *FMOLS and DOLS remedies*: Phillips and Hansen (1990, Theorem 4.1) subtract consistent HAC estimators $\widehat{Y} _ {1t}^{+} := Y _ {1t} - \widehat{\Omega} _ {12}\widehat{\Omega} _ {22}^{-1}\Delta Y _ {2t}$ and $\widehat{\Delta} _ {21}^{+} := \widehat{\Delta} _ {21} - \widehat{\Delta} _ {22}\widehat{\Omega} _ {22}^{-1}\widehat{\Omega} _ {21}$ (Fully Modified OLS), while Stock and Watson (1993, Theorem 2.1) augment (16.21)/(16.22) with leads and lags $\sum _ {j=-K}^{K}\psi _ {j}^{\prime}\Delta Y _ {2,t-j}$ (Dynamic OLS) to project $u _ {1t}$ onto $\lbrace u _ {2s}\rbrace$, both restoring $n(\widehat{\beta} _ {\mathrm{eff}} - \beta) \xrightarrow{d} (\int _ {0}^{1}XX^{\prime})^{-1}\int _ {0}^{1}X\thinspace dB _ {1\cdot 2}$ and conventional $\mathrm{N}(0, 1)$ / $\chi^{2}$ inference!

**Note.** Commentary notes that Fully Modified OLS (Phillips and B. E. Hansen, 1990) and Dynamic OLS (Stock and Watson, 1993) remove the endogeneity and serial-correlation bias terms $\Sigma _ {21} + \Lambda _ {21}$. Section 16.19 Cointegrating Regression. Source passage: Ch_16/Ch_16.md, lines 1107-1117; proof lines 1674-1692; manuscript p. 583.

**Note (references).** (1) Park, Joon Y. and Peter C. B. Phillips (1988): “Statistical inference in regressions with integrated processes: Part 1,” *Econometric Theory*, 4, 468-497. · [DOI 10.1017/s0266466600013402](https://doi.org/10.1017/s0266466600013402) (2) Phillips, Peter C. B. and Bruce E. Hansen (1990): “Statistical inference in instrumental variables regression with I(1) processes,” *Review of Economic Studies*, 57, 99-125. · [DOI 10.2307/2297545](https://doi.org/10.2307/2297545) (3) Phillips, Peter C. B. and Steven N. Durlauf (1986): “Multiple time series regression with integrated processes,” *Review of Economic Studies*, 53, 473-495. · [DOI 10.2307/2297602](https://doi.org/10.2307/2297602) (4) Stock, James H. (1987): “Asymptotic properties of least squares estimators of cointegrating vectors,” *Econometrica,* 55, 1035-1056. · [DOI 10.2307/1911260](https://doi.org/10.2307/1911260) (5) Stock, James H. and Mark W. Watson (1993): “A simple estimator of cointegrating vectors in higher order integrated systems,” *Econometrica,* 61, 783-820. · [DOI 10.2307/2951763](https://doi.org/10.2307/2951763)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch16/CointegratingSlopeLimit.lean#L217-L304)

---

### Theorem 16.20

**Depends on:** Theorem 16.4, Definition (16.19 cointegrating regression and Engle-Granger statistic), Definition 16.1, Definition (16.7 demeaned and detrended Brownian motions and Brownian bridge), Definition 16.4

**Regime.** Non-cointegrated vector $I(1)$ series $Y _ t = (Y _ {1t}, Y _ {2t})$ whose differences $(\Delta Y _ {1t}, \Delta Y _ {2t})$ satisfy Theorem 16.4 with full-rank long-run covariance ${\Omega \gt 0}$, and ADF lag order $p \to \infty$ with $p^3 / n \to 0$.

**Delivers.** Phillips-Ouliaris null asymptotic distribution $\mathrm{EG} _ p \xrightarrow{d} (\int _ 0^1 V dV) / [(\int _ 0^1 V^2)^{1/2} (1 + \zeta'\zeta)^{1/2}]$ for the Engle-Granger residual-based cointegration test.

**Statement.**
**Theorem 16.20** Assume that $\left(\Delta Y _ {1 t}, \Delta Y _ {2 t}\right)$ satisfies the conditions of Theorem 16.4 and ${\Omega\gt0}$. If $p \rightarrow \infty$ as $n \rightarrow \infty$ such that $p^{3} / n \rightarrow 0$ then

$$
    \mathrm{EG} _ {p} \underset{d}{\rightarrow} \frac{\left(\int _ {0}^{1} V d V\right)}{\left(\int _ {0}^{1} V^{2}\right)^{1 / 2}\left(1+\zeta^{\prime} \zeta\right)^{1 / 2}}
$$

where, $V(r)=W _ {1}^{\ast}(r)-\zeta^{\prime} W _ {2}^{\ast}(r)$ and $\zeta=\left(\int _ {0}^{1} \mkern0mu W _ {2}^{\ast} \mkern0mu W _ {2}^{\ast \prime}\right)^{-1}\left(\int _ {0}^{1} \mkern0mu W _ {2}^{\ast} \mkern0mu W _ {1}^{\ast}\right), W(r)=$ ( $W _ {1}(r), W _ {2}(r)$ ) is vector standard Brownian motion, and $W^{\ast}(r)$ is demeaned $W(r)$ if (16.21) is estimated or detrended $W(r)$ if (16.22) is estimated.

**Referenced equations:**

$$
    Y _ {1 t}=\mu+\beta^{\prime} Y _ {2 t}+u _ {1 t} \qquad (16.21)
$$

$$
    Y _ {1 t}=\mu+\theta t+\beta^{\prime} Y _ {2 t}+u _ {1 t} \qquad (16.22)
$$

**Proof.** Not proved in source. The book says: "For a proof see Phillips and Ouliaris (1990)."

**Note (addendum).** Mathematical completion (corrected proof and scope for Theorem 16.20). The growing-lag limit is the residual-ADF result of Phillips and Ouliaris (1990, Theorem 4.2) under their stationary vector ARMA and regularity hypotheses. The following argument gives the unaugmented random-walk case and identifies the convergence needed for a growing-lag proof. Write the Brownian limit of the drift-free levels as $B=U W$ with $W$ standard, $B _ 2=U _ {22}W _ 2$, and $B _ 1=\omega _ {1\cdot2}W _ 1+\Omega _ {12}\Omega _ {22}^{-1}B _ 2$, where $\omega _ {1\cdot2}^2=\Omega _ {11}-\Omega _ {12}\Omega _ {22}^{-1}\Omega _ {21}\gt0$. Removing an intercept or intercept and trend commutes with this transformation. Let $W^\ast$ denote the resulting Brownian coordinates, $\zeta=(\int W _ 2^\ast W _ 2^{\ast\prime})^{-1}\int W _ 2^\ast W _ 1^\ast$, and $V=W _ 1^\ast-\zeta'W _ 2^\ast$. The Brownian regressor Gram is nonsingular almost surely, and first-stage least-squares projection gives the limiting residual $\omega _ {1\cdot2}V$. Apply the continuous mapping theorem jointly to the normalized level path and the required empirical moments. In the pure random-walk case ($p=1$), it suffices that the zero-mean increments have a Brownian functional CLT and that their sample second-moment matrix converges in probability to the same positive-definite covariance $\Omega$. I.i.d. increments with finite second moments satisfy these conditions. In the trend fit the exact residual increment is $\Delta\widehat u _ t=(1,-\widehat\beta _ n')\Delta Y _ t-\widehat\theta _ n$. Subtracting deterministic linear drift from the levels preserves the first-stage residuals on full-rank fits. The trend slope of the drift-free fit is $O _ p(n^{-1/2})$ by convergence of the joint normalized first-stage fit, so its contribution to the increment second moment vanishes by Cauchy–Schwarz. In the intercept fit the offset is zero. After whitening and first-stage projection the residual-increment second moment converges jointly with the normalized endpoints and level Gram to $\omega _ {1\cdot2}^2 Q$, where $Q=1+\zeta'\zeta$. The exact finite-sample identity $2\sum _ {t=2}^n\widehat u _ {t-1}\Delta\widehat u _ t=\widehat u _ n^2-\widehat u _ 1^2-\sum _ {t=2}^n(\Delta\widehat u _ t)^2$ gives the normalized score limit $\omega _ {1\cdot2}^2(V(1)^2-V(0)^2-Q)/2$. The Brownian forward-grid score has the same endpoint formula. The grid quadratic variation of $W$ tends to the identity, the fitted affine part has zero quadratic variation, and the finite random coefficient $\zeta$ is fixed across the grid. The normalized Gram tends to $\omega _ {1\cdot2}^2\int V^2\gt0$ almost surely by full Brownian Gram rank. The contribution of the fitted sum of squares to the response second moment vanishes as the sample size grows. The resulting t-ratio converges to $(V(1)^2-V(0)^2-Q)/(2\sqrt{\int V^2}\sqrt Q)$. For a growing lag order, write $N$ for the number of ADF rows, $M$ for the projection off the first-difference lags, and $a,b$ for the lagged level and differenced response. A sufficient joint limit is $(a'Ma/N^2,a'Mb/N,b'Mb/N)\Rightarrow(c^2\int V^2,c^2d(V(1)^2-V(0)^2-Q)/2,c^2d^2Q)$ with $c,d\gt0$, possibly random. Frisch–Waugh–Lovell then gives the same ratio. Establishing these limits requires stochastic control of the lag regression at the fitted slope and a scalar predictor-tail estimate. A scalar projection of a finite vector VAR may be ARMA. Said and Dickey (1984, Section 5, Lemma 5.1) use a positive-power lower lag-growth restriction in their truncation estimate in addition to the upper growth restriction. The $r\gt2$ moment hypothesis and the weighted Wold condition alone fail to imply entrywise mean-square accuracy of the sample lag Gram. For example, center an i.i.d. innovation $U=4^k$ with mass $(63/64)64^{-k}$ at $k\ge0$. It has a finite ${5}/2$ moment and an infinite fourth moment. The squared empirical second-moment error has infinite expectation for every positive sample size, even with this trivial Wold filter. This invalidates the mean-square argument. Under the formal statement's assumptions (the `Theorem 16.4` mixing and moment conditions with $r\gt2$, ${\Omega\gt0}$, a white-noise Wold representation $u _ t=\sum _ {j\ge0}\Theta _ j e _ {t-j}$ with $\Theta _ 0=I$, $\sum _ j (j+1)^2\Vert\Theta _ j\Vert\lt\infty$ and $\sum _ j z^j\Theta _ j$ invertible for $\vert z\vert\le1$, and $p\to\infty$ with $p^3/n\to0$ and no lower growth bound) the joint lag-adjusted moment limit nevertheless holds, and the full growing-lag conclusion follows. The Lean regression uses the rows $t=1,\ldots,n$ with the initial level at $t=0$; with $p-1$ lagged differences it uses the rows $t=p,\ldots,n$, whose lags reach the residual at $t=0$ computed from the first-stage coefficients fitted on $t=1,\ldots,n$, and divides the residual sum of squares by the number of rows. Dropping the first row gives the book's $t=2,\ldots,n$ grid. Since $\widehat u _ 0/\sqrt n=O _ p(1)$ and $\Delta\widehat u _ 1=O _ p(1)$, the resulting changes in the normalized Gram, score, and second moment vanish in probability. Lean verifies the full growing-lag statement for both the intercept and the trend fit (theorem_16_20), and the intercept-only case with identity contemporaneous covariance and zero lagged covariances under the audited mixing assumptions (theorem_16_20_unaugmented_intercept_white). It verifies the growing-lag implication from the joint moments and asymptotic nonsingularity of the lag Gram (theorem_16_20_of_joint_schur_limits), and the finite-moment obstruction used above (engleGranger_gram_diagonal_square_not_integrable).

**Note.** Section 16.19 Cointegrating Regression. Source passage: Ch_16/Ch_16.md, lines 1138-1144; manuscript p. 584.

**Note (references).** (1) Phillips, Peter C. B. and Sam Ouliaris (1990): “Asymptotic properties of residual based tests for cointegration,” *Econometrica*, 58, 165-193. · [DOI 10.2307/2938339](https://doi.org/10.2307/2938339) (2) Said, Said E. and David A. Dickey (1984): “Testing for unit roots in autoregressive-moving average models of unknown order,” *Biometrika*, 71, 599-607. · [DOI 10.1093/biomet/71.3.599](https://doi.org/10.1093/biomet/71.3.599)

**Note (machine verification):** [Lean 4 proof, with an added condition](../../../lean/Hansen_METRICS/Ch16/EngleGrangerFittedSchurLimit.lean#L19-L211). Added: the differences are a moving average of white noise with summable coefficients that can be inverted, and there is no drift when an intercept is fitted. Without such a representation the step with a growing number of lags fails.

---

### Procedure (16.19 Engle-Granger cointegration test)

**Depends on:** Theorem 16.14, Definition (16.18 VECM trend specifications), Definition (16.19 cointegrating regression and Engle-Granger statistic), Theorem 16.20

**Statement.**
Table 16.3: Engle-Granger Cointegration Test Critical Values
| &nbsp; | Intercept | &nbsp; | &nbsp; | Trend | &nbsp; | &nbsp; |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| &nbsp; | $m=2$ | $m=3$ | $m=4$ | $m=2$ | $m=3$ | $m=4$ |
| 0.01\% | -5.07 | -5.44 | -5.81 | -5.52 | -5.82 | -6.12 |
| 0.1\% | -4.54 | -4.93 | -5.28 | -4.96 | -5.28 | -5.60 |
| 1\% | -3.89 | -4.29 | -4.64 | -4.33 | -4.66 | -4.97 |
| 2\% | -3.67 | -4.07 | -4.42 | -3.97 | -4.44 | -4.74 |
| 3\% | -3.53 | -3.93 | -4.28 | -3.86 | -4.30 | -4.61 |
| 4\% | -3.42 | -3.82 | -4.18 | -3.78 | -4.20 | -4.51 |
| 5\% | -3.34 | -3.74 | -4.09 | -3.65 | -4.12 | -4.42 |
| 7\% | -3.20 | -3.61 | -3.96 | -3.50 | -3.98 | -4.29 |
| 10\% | -3.04 | -3.45 | -3.81 | -3.48 | -3.83 | -4.14 |
| 15\% | -2.85 | -3.26 | -3.62 | -3.31 | -3.65 | -3.96 |
| 20\% | -2.70 | -3.11 | -3.47 | -3.16 | -3.50 | -3.81 |
| 30\% | -2.45 | -2.86 | -3.23 | -2.92 | -3.26 | -3.57 |
| 50\% | -2.05 | -2.47 | -2.83 | -2.54 | -2.87 | -3.18 |
| 70\% | -1.65 | -2.08 | -2.45 | -2.16 | -2.49 | -2.80 |
| 90\% | -1.00 | -1.48 | -1.88 | -1.60 | -1.94 | -2.25 |
| 99\% | 0.09 | -0.44 | -0.94 | -0.69 | -1.05 | -1.41 |

Source: Calculated by simulation from one million replications of samples of size $n=10,000$.

The asymptotic critical values ${ }^{17}$ are displayed in Table 16.3. The EG test is one-sided, so rejections occur when the test statistic is less than (more negative than) the critical value. The critical values are a function of the number of variables $m$ and the detrending method.

Let's summarize the Engle-Granger cointegration test: The null hypothesis is that the series are not cointegrated, or equivalently that the equilibrium error is $I(1)$. The alternative hypothesis is cointegration. The regression (16.21) or (16.22) is estimated by least squares to obtain the residual. The ADF test is applied to this residual. This is done by fitting an AR(p) model and testing that the sum of the autoregressive coefficients equal one. Critical values are taken from Table 16.3 according to the trend specification (discussed below) and the number of variables $m$. If the t-statistic is smaller than the appropriate critical value, the null hypothesis of no cointegration is rejected in favor of the hypothesis of cointegrationd. Otherwise, the hypothesis of no cointegration is not rejected.

An important question is which trend model to fit. If the observations are untrended then the intercept regression (16.21) should be fit and the "Intercept" critical values used. If the observations are trended and no constraints are imposed then the trend regression (16.22) should be fit and the "Trend" critical values used. A complication arises in the case of Model 3, which allows the observations to be trended but the trend is excluded from the cointegrating regression. In this cases there are two options. One is to treat the situation as Model 4: estimate regression (16.22) and use the associated critical values. The other option is to estimate (16.21) since the linear trend is not in the cointegrating relationship. In this case the appropriate critical values are from the "Trend" section of the table, but with the row corresponding to $m-1$. This is because one of the unit root processes in regression (16.22) is dominated by a linear trend. For example, if there are $m=3$ variables in the system and (16.21) is estimated, then use the critical values for "Trend" and $m=2$. If there are $m=2$ variables then use the "Case 3" ADF critical values from Table 16.1.

**Referenced equations:**

$$
    Y _ {1 t}=\mu+\beta^{\prime} Y _ {2 t}+u _ {1 t} \qquad (16.21)
$$

$$
    Y _ {1 t}=\mu+\theta t+\beta^{\prime} Y _ {2 t}+u _ {1 t} \qquad (16.22)
$$

**Note (printed slip).** In the Model 3 critical-value rule, the text prints 'with the row corresponding to $m - 1$'; in Table 16.3 the number of variables indexes columns rather than rows, so read 'with the column corresponding to $m - 1$'.

**Note (addendum).** Mathematical completion: Three theoretical properties govern `Procedure (16.19 Engle-Granger cointegration test)`: (1) *Mathematical proof of the* $m - 1$ *critical-value rule under Trend Model 3* (Hansen (1992c) / West (1988)): Suppose $\Delta Y _ {t} = \gamma + u _ {t}$ under $ℍ _ {0} : r = 0$ with nonzero drift $\gamma = (\gamma _ {1}, \gamma _ {2}^{\prime})^{\prime} \ne 0$ ($\gamma _ {2} \ne 0$; if $\gamma _ {2} = 0$ and $\gamma _ {1} \ne 0$, $\widehat{u} _ {1t}$ contains a deterministic trend and $\mathrm{EG} _ {p}$ diverges to ${0}$), and (16.21) is estimated without a time trend. Rotate $Y _ {2t} \in ℝ^{m-1}$ by an orthogonal matrix $𝑸 \in O(m - 1)$ whose last column is $\gamma _ {2}/\Vert\gamma _ {2}\Vert$, so the $(m - 1)$-th rotated regressor satisfies $Z _ {m-1,t} = \Vert\gamma _ {2}\Vert t + O _ {p}(t^{1/2})$ while the first $m - 2$ rotated regressors $(Z _ {1t}, \dots, Z _ {m-2,t})^{\prime}$ have *zero* drift! Under heterogeneous scaling $\mathop{\mathrm{diag}}\nolimits(n^{-1/2}𝑰 _ {m-2}, n^{-1})$, $Z _ {m-1,t}/n \xrightarrow{p} \Vert\gamma _ {2}\Vert r$ acts asymptotically like a deterministic linear trend regressor $r$ (detrending $Y _ {1t}$ and $Z _ {1t}, \dots, Z _ {m-2,t}$ into $W^{\ast\ast}$!), leaving only $(m - 2)$ stochastic $I(1)$ regressors—which is the exact `Theorem 16.20` Trend distribution for $(m - 1)$ total variables (and for $m = 2$, $m - 2 = 0$ stochastic regressors leaves `Theorem 16.14` Case 3)! (2) *Calibration note on Table 16.3*: In the "Trend", $m = 2$ column of Table 16.3, the exact asymptotic $5{\char"25}$ and $10{\char"25}$ quantiles of `Theorem 16.20` are $-3.78$ and $-3.50$ (MacKinnon (1996, 2010); Phillips and Ouliaris (1990, Table IIc)), which appear shifted one row up at $4{\char"25}$ ($-3.78$) and $7{\char"25}$ ($-3.50$) in the printed table. (3) *Limitations relative to Johansen's system test*: Unlike `Definition (16.21 VECM rank likelihood ratio trace statistic)`, $\mathrm{EG} _ {p}$ depends in finite samples (and asymptotically if $\widetilde{\beta} _ {1} = 0$ under $ℍ _ {1}$) on which coordinate is chosen as $Y _ {1t}$, and tests only $r = 0$ vs $r \ge 1$ without identifying $r$ when $m \ge 3$.

**Note.** Provides asymptotic critical values (Table 16.3) and step-by-step implementation and trend-selection rules for the left-tailed Engle-Granger test of $ℍ _ 0: r = 0$. Section 16.19 Cointegrating Regression. Source passage: Ch_16/Ch_16.md, lines 1150-1177; manuscript p. 585-586.

**Note (references).** (1) Hansen, Bruce E. (1992): “Efficient estimation and testing of cointegrating vectors in the presence of deterministic trends,” *Journal of Econometrics*, 53, 87-121. · [DOI 10.1016/0304-4076(92)90081-2](https://doi.org/10.1016/0304-4076%2892%2990081-2) (2) MacKinnon, James G. (1996): “Numerical distribution functions for unit root and cointegration tests,” *Journal of Applied Econometrics*, 11, 601-618. · [DOI 10.1002/(sici)1099-1255(199611)11:6<601::aid-jae417>3.0.co;2-t](https://doi.org/10.1002/%28sici%291099-1255%28199611%2911:6%3C601::aid-jae417%3E3.0.co;2-t) (3) MacKinnon, James G. (2010): “Critical values for cointegration tests,” Queen's Economics Department Working Paper 1227, Queen's University. · No DOI, ISBN or JSTOR identifier found. (4) Phillips, Peter C. B. and Sam Ouliaris (1990): “Asymptotic properties of residual based tests for cointegration,” *Econometrica*, 58, 165-193. · [DOI 10.2307/2938339](https://doi.org/10.2307/2938339) (5) West, Kenneth D. (1988): “Asymptotic normality, when regressors have a unit root,” *Econometrica*, 56, 1397-1417. · [DOI 10.2307/1913104](https://doi.org/10.2307/1913104)

---

### Theorem 16.21

**Depends on:** Definition 16.5, Theorem 11.7

**Regime.** Finite-order $\mathop{\mathrm{VECM}}\nolimits(p)$ $\Delta Y _ t = \alpha\beta' Y _ {t-1} + \Gamma _ 1 \Delta Y _ {t-1} + \dots + \Gamma _ {p-1}\Delta Y _ {t-p+1} + a + e _ t$ (16.23) of cointegrating rank $r$ estimated under auxiliary Gaussianity $e _ t \sim \text{i.i.d. } \mathrm{N}(0, \Sigma)$.

**Delivers.** Johansen reduced-rank Gaussian maximum likelihood estimators $(\widehat{\beta}, \widehat{\alpha}, \widehat{\Gamma} _ 1, \dots, \widehat{\Gamma} _ {p-1}, \widehat{a})$ via canonical correlations / generalized eigenvectors and the concentrated maximized log-likelihood $\ell _ n(r)$.

**Statement.**
**Theorem 16.21** The MLE for the VECM (16.23) under $e \sim \mathrm{\nobreakspace N}(0, \Sigma)$ is given as follows. First, regress $\Delta Y _ {t}$ and $Y _ {t-1}$ on $\Delta Y _ {t-1}, \ldots, \Delta Y _ {t-p+1}$ and an intercept to obtain the residual vectors $\widehat{u} _ {0 t}$ and $\widehat{u} _ {1 t}$, organized in matrices as $\widehat{𝑼} _ {0}$ and $\widehat{𝑼} _ {1}$. The MLE $\widehat{\beta}$ equals the first $r$ generalized eigenvectors of $\frac{1}{n} \widehat{𝑼} _ {1}^{\prime} \widehat{𝑼} _ {0}\left(\frac{1}{n} \widehat{𝑼} _ {0}^{\prime} \widehat{𝑼} _ {0}\right)^{-1} \frac{1}{n} \widehat{𝑼} _ {0}^{\prime} \widehat{𝑼} _ {1}$ with respect to $\frac{1}{n} \widehat{𝑼} _ {1}^{\prime} \widehat{𝑼} _ {1}$ corresponding to the $r$ largest eigenvalues $\widehat{\lambda} _ {j}$. This uses the normalization $\widehat{\beta}^{\prime} \frac{1}{n} \widehat{𝑼} _ {1}^{\prime} \widehat{𝑼} _ {1} \widehat{\beta}=𝑰 _ {r}$. The MLE for the remaining coefficients $\widehat{\alpha}$, $\widehat{\Gamma} _ {1}, \ldots, \widehat{\Gamma} _ {p-1}$, and $\widehat{a}$ are obtained by the least squares regression of $\Delta Y _ {t}$ on $\widehat{\beta}^{\prime} Y _ {t-1}$, $\Delta Y _ {t-1}, \ldots, \Delta Y _ {t-p+1}$, and an intercept. The maximized log-likelhood function is

$$
    \ell _ {n}(r)=\frac{m}{2}(n \log (2 \pi)-1)-\frac{n}{2} \mathop{\mathrm{det}}\nolimits\left(\frac{1}{n} \widehat{𝑼} _ {0}^{\prime} \widehat{𝑼} _ {0}\right)-\frac{n}{2} \sum _ {j=1}^{r} \log \left(1-\widehat{\lambda} _ {j}\right) .
$$

**Referenced equations:**

$$
    \Delta Y _ {t}=\alpha \beta^{\prime} Y _ {t-1}+\Gamma _ {1} \Delta Y _ {t-1}+\cdots+\Gamma _ {p-1} \Delta Y _ {t-p+1}+a+e _ {t} . \qquad (16.23)
$$

**Proof.** Not proved in source. Prior to the statement the book says: "The standard estimation method is maximum likelihood under the auxilary assumption that $e _ t$ is i.i.d. $\mathrm{N}(0, \Sigma)$, described in Theorem 11.7. We repeat this result here for the VECM model."

**Note (printed slip).** The maximized log-likelihood display prints $\ell _ n(r) = \frac{m}{2}(n\log(2\pi) - 1) - \frac{n}{2}\mathop{\mathrm{det}}\nolimits(\frac{1}{n}\widehat{𝑼} _ 0'\widehat{𝑼} _ 0) - \frac{n}{2}\sum _ {j=1}^r \log(1 - \widehat{\lambda} _ j)$, omitting $\log$ before $\mathop{\mathrm{det}}\nolimits$ and misprinting the leading constant; for Gaussian MLE read $-\frac{nm}{2}(\log(2\pi) + 1) - \frac{n}{2}\log\mathop{\mathrm{det}}\nolimits(\frac{1}{n}\widehat{𝑼} _ 0'\widehat{𝑼} _ 0) - \frac{n}{2}\sum _ {j=1}^r \log(1 - \widehat{\lambda} _ j)$ (both constant terms cancel in $\mathop{\mathrm{LR}}\nolimits(r) = 2(\ell _ n(m) - \ell _ n(r)){}$).

**Note (addendum).** Mathematical completion (omitted proof of Johansen reduced-rank MLE and asymptotic mixed normality): Assume $n _ {\mathrm{eff}} \gt mp + 1$ and the sample residual moment matrices $𝑺 _ {ij} := n^{-1}\widehat{𝑼} _ {i}^{\prime}\widehat{𝑼} _ {j} \in ℝ^{m \times m}$ ($i, j \in \lbrace0, 1\rbrace$, where $n$ denotes the effective sample size after $p$ initial lags) satisfy $𝑺 _ {00} \gt 0$, $𝑺 _ {11} \gt 0$ and $𝑺 _ {00} - 𝑺 _ {01}𝑺 _ {11}^{-1}𝑺 _ {10} \gt 0$ (the last is needed: if $\widehat{𝑼} _ {0} = \widehat{𝑼} _ {1}$ has full column rank then $𝑺 _ {00} = 𝑺 _ {11} \gt 0$ but $\widehat{\lambda} _ {1} = 1$ and the likelihood is unbounded for every $r \ge 1$; all three hold with probability ${1}$ when $e _ {t} \stackrel{\text{i.i.d.}}{\sim} \mathrm{N}(0, \Sigma)$ with ${\Sigma \gt 0}$, and w.p.a. 1 for general $I(1)$ VECMs). Proof (Johansen (1988), Johansen (1995, Theorem 6.1), Lütkepohl (2005, Proposition 7.3)): Concentrating out the unconstrained short-run parameters $(\Gamma _ {1}, \dots, \Gamma _ {p-1}, a)$ by ordinary least squares (`Theorem 3.5` applied equation-by-equation to the Gaussian log-likelihood $\ell(\alpha, \beta, \Gamma, a, \Sigma) = -\frac{nm}{2}\log(2\pi) - \frac{n}{2}\log\det(\Sigma) - \frac{1}{2}\sum _ {t}\mathop{\mathrm{tr}}\nolimits(\Sigma^{-1}e _ {t}e _ {t}^{\prime}){}$) reduces maximization to the reduced-rank regression $\widehat{u} _ {0t} = \alpha\beta^{\prime}\widehat{u} _ {1t} + e _ {t}$, which is identical to `Theorem 11.7`! Specifically, for fixed $\beta \in ℝ^{m \times r}$ of full column rank $r$, the Gaussian MLEs of $\alpha$ and $\Sigma$ are $\widehat{\alpha}(\beta) = 𝑺 _ {01}\beta(\beta^{\prime}𝑺 _ {11}\beta)^{-1}$ and $\widehat{\Sigma}(\beta) = 𝑺 _ {00} - 𝑺 _ {01}\beta(\beta^{\prime}𝑺 _ {11}\beta)^{-1}\beta^{\prime}𝑺 _ {10}$, yielding profile log-likelihood $\ell _ {n}(\beta) = -\frac{nm}{2}(\log(2\pi) + 1) - \frac{n}{2}\log\det(\widehat{\Sigma}(\beta))$. By Schur's determinantal complement identity (`Theorem A.1`, Part 5) applied to $\bigl[\substack{𝑺 _ {00}\cr \beta^{\prime}𝑺 _ {10}}\mkern4mu \substack{𝑺 _ {01}\beta\cr \beta^{\prime}𝑺 _ {11}\beta}\bigr]$, $\det(𝑺 _ {00})\det\bigl(\beta^{\prime}𝑺 _ {11}\beta - \beta^{\prime}𝑺 _ {10}𝑺 _ {00}^{-1}𝑺 _ {01}\beta\bigr) = \det(\beta^{\prime}𝑺 _ {11}\beta)\det(\widehat{\Sigma}(\beta))$. Imposing the scale normalization $\beta^{\prime}𝑺 _ {11}\beta = 𝑰 _ {r}$ (`Result (A.15 determinant extrema of quadratic forms)` and `Result (A.15 generalized extrema of quadratic forms)` applied to $𝑺 _ {11}^{-1/2}𝑺 _ {10}𝑺 _ {00}^{-1}𝑺 _ {01}𝑺 _ {11}^{-1/2}$, whose eigenvalues $1 \gt \widehat{\lambda} _ {1} \ge \dots \ge \widehat{\lambda} _ {m} \ge 0$ are the squared sample canonical correlations between $\widehat{u} _ {0t}$ and $\widehat{u} _ {1t}$, strictly ${\lt 1}$ since $\widehat{\Sigma}(𝑰 _ {m}) \gt 0$) minimizes $\det(𝑰 _ {r} - \beta^{\prime}𝑺 _ {10}𝑺 _ {00}^{-1}𝑺 _ {01}\beta) = \prod _ {j=1}^{r}(1 - \mu _ {j}(\beta))$ at the first $r$ generalized eigenvectors $\widehat{\beta} = [\widehat{v} _ {1}, \dots, \widehat{v} _ {r}]$ ($𝑺 _ {10}𝑺 _ {00}^{-1}𝑺 _ {01}\widehat{v} _ {j} = \widehat{\lambda} _ {j}𝑺 _ {11}\widehat{v} _ {j}$), giving $\det(\widehat{\Sigma}(\widehat{\beta})) = \det(𝑺 _ {00})\prod _ {j=1}^{r}(1 - \widehat{\lambda} _ {j})$ and hence $\ell _ {n}(r)$. Under the triangular identification $\beta _ {c} = (𝑰 _ {r}, -𝑩^{\prime})^{\prime}$ ($\widehat{\beta} _ {c} := \widehat{\beta}(𝑪^{\prime}\widehat{\beta})^{-1}$ with $𝑪 = (𝑰 _ {r}, 𝟎)^{\prime}$) and the assumptions of `Theorem 16.18` with MDS innovations (${\Sigma \gt 0}$), Johansen (1995, Theorem 13.3) and Johansen (1995, Theorem 13.5) (Lütkepohl (2005, Proposition 7.4 and Remark 7.2.3.3)) prove $n(\widehat{𝑩} - 𝑩) \xrightarrow{d} \bigl(\int _ {0}^{1}F _ {2}F _ {2}^{\prime}\bigr)^{-1}\int _ {0}^{1}F _ {2}\thinspace dW _ {\alpha\cdot\Sigma}^{\prime}$, which is *zero-mean mixed Gaussian* because the $(m - r)$ common trends $F _ {2}$ are driven by $\alpha _ {\perp}^{\prime}e _ {t}$ while the score error $(\alpha^{\prime}\Sigma^{-1}\alpha)^{-1}\alpha^{\prime}\Sigma^{-1}e _ {t}$ is uncorrelated with $\alpha _ {\perp}^{\prime}e _ {t}$ ($\alpha^{\prime}\Sigma^{-1}\Sigma\alpha _ {\perp} = \alpha^{\prime}\alpha _ {\perp} = 0$!), so Wald and $t$-statistics on $𝑩$ have standard $\chi^{2}$ and $\mathrm{N}(0, 1)$ asymptotic distributions even without Gaussianity of $e _ {t}$!

**Note.** Subsequent commentary summarizes Johansen (1995, Theorems 13.3 and 13.5): under normalization $\beta = (𝑰 _ r, \beta^{\ast'})'$, $\widehat{\beta}$ is super-consistent with a mixed Gaussian limit (permitting standard normal t-inference) and $\sqrt{n}(\widehat{\theta} - \theta) \xrightarrow{d} \mathrm{N}(0, \Sigma \otimes 𝑸^{-1})$ for $\theta = (\alpha, \Gamma)$. Section 16.20 VECM Estimation. Source passage: Ch_16/Ch_16.md, lines 1191-1195; manuscript p. 586.

**Note (references).** (1) Johansen, Soren (1988): “Statistical analysis of cointegrating vectors,” *Journal of Economic Dynamics and Control*, 12, 231-254. · [DOI 10.1016/0165-1889(88)90041-3](https://doi.org/10.1016/0165-1889%2888%2990041-3) (2) Johansen, Soren (1995): *Likelihood-Based Inference in Cointegrated Vector Auto-Regressive Models*, Oxford University Press. · [DOI 10.1093/0198774508.001.0001](https://doi.org/10.1093/0198774508.001.0001) (3) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch16/JohansenLikelihood.lean#L20-L136)

---

[Previous part](part_06.md) · [Next part](part_08.md)
