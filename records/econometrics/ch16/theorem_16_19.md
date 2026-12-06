[Econometrics: records](../README.md) / [`ch16`](README.md)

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
