[Econometrics: records](../README.md) / [`ch16`](../ch16.md) / part 5 of 8

### Definition (16.14 local level model and KPSS statistics)

**Depends on:** none

**Statement.**
The test is derived from what is known as a **local level model**. This is

$$
    \begin{aligned}
    & Y _ {t}=\mu+\theta S _ {t}+e _ {t} \cr
    & S _ {t}=S _ {t-1}+u _ {t}
    \end{aligned}
$$

where $e _ {t}$ is a mean zero stationary process and $u _ {t}$ is i.i.d. $\left(0, \sigma _ {u}^{2}\right)$. When $\sigma _ {u}^{2}=0$ then $Y _ {t}$ is stationary. When $\sigma _ {u}^{2}\gt0$ then $Y _ {t}$ is a unit root process. Thus a test of the null of stationarity against the alternative of a unit root is a test of $ℍ _ {0}: \sigma _ {u}^{2}=0$ against $ℍ _ {1}: \sigma _ {u}^{2}\gt0$. Add the auxillary assumption that ( $e _ {t}, u _ {t}$ ) are i.i.d normal. The Lagrange multiplier test can be shown to reject $ℍ _ {0}$ in favor of $ℍ _ {1}$ for large values of

$$
    \frac{1}{n^{2} \widehat{\sigma}^{2}} \sum _ {i=1}^{n}\left(\sum _ {t=1}^{i} \widehat{e} _ {t}\right)^{2}
$$

where $\widehat{e} _ {t}=Y _ {t}-\bar{Y}$ are the residuals under the null and $\widehat{\sigma}^{2}$ is its sample variance. To generalize to the context of serially correlated $e _ {t}$ KPSS proposed the statistic

$$
    \mathrm{KPSS} _ {1}=\frac{1}{n^{2} \widehat{\omega}^{2}} \sum _ {i=1}^{n}\left(\sum _ {t=1}^{i} \widehat{e} _ {t}\right)^{2}
$$

where

$$
    \widehat{\omega}^{2}=\sum _ {\ell=-M}^{M}\left(1-\frac{\vert\ell\vert}{M+1}\right) \frac{1}{n} \sum _ {t=1}^{n} \widehat{e} _ {t} \widehat{e} _ {t-\ell}
$$

is the Newey-West estimator of the long-run variance $\omega^{2}$ of $Y _ {t}$.

For contexts allowing for a linear time trend the local level model takes the form

$$
    Y _ {t}=\mu+\beta t+\theta S _ {t}+e _ {t}
$$

which has null least squares estimator

$$
    Y _ {t}=\tilde{\mu}+\tilde{\beta} t+\tilde{e} _ {t} .
$$

Notice that $\widetilde{e} _ {t}$ is linearly detrended $Y _ {t}$. The KPSS test for $ℍ _ {0}$ against $ℍ _ {1}$ rejects for large values of

$$
    \mathrm{KPSS} _ {2}=\frac{1}{n^{2} \widetilde{\omega}^{2}} \sum _ {i=1}^{n}\left(\sum _ {t=1}^{i} \widetilde{e} _ {t}\right)^{2}
$$

where $\widetilde{\omega}^{2}$ is defined as $\widehat{\omega}^{2}$ but with the detrended residuals $\widetilde{e} _ {t}$.

**Note (addendum).** Mathematical completion: Two mathematical justifications underpin `Definition (16.14 local level model and KPSS statistics)`: (1) *Exact Gaussian LM score derivation* (Kwiatkowski, Phillips, Schmidt, and Shin (1992, Section 2)): Normalizing $\theta = 1$ with $S _ {0} = 0$ (since only $\theta^{2}\sigma _ {u}^{2}$ is identified) and stacking $Y = X\delta + 𝑪u + e$ where $X$ is $n \times k _ {d}$ ($𝟏 _ {n}$ or $[𝟏 _ {n}, (1, \dots, n)^{\prime}]$) and $𝑪 _ {ti} := \mathbb{1}\lbrace1 \le i \le t\rbrace$ is the $n \times n$ lower-triangular summation matrix, independent Gaussianity $e \sim \mathrm{N}(0, \sigma _ {e}^{2}𝑰 _ {n})$, $u \sim \mathrm{N}(0, \lambda\sigma _ {e}^{2}𝑰 _ {n})$ ($\lambda := \sigma _ {u}^{2}/\sigma _ {e}^{2} \ge 0$) gives $\mathop{\mathrm{var}}\nolimits(Y) = \sigma _ {e}^{2}(𝑰 _ {n} + \lambda 𝑪𝑪^{\prime})$ and log-likelihood $\ell(\delta, \sigma _ {e}^{2}, \lambda) = -\frac{n}{2}\log(2\pi\sigma _ {e}^{2}) - \frac{1}{2}\log\det(𝑰 _ {n} + \lambda 𝑪𝑪^{\prime}) - \frac{1}{2\sigma _ {e}^{2}}(Y - X\delta)^{\prime}(𝑰 _ {n} + \lambda 𝑪𝑪^{\prime})^{-1}(Y - X\delta)$. Using $\frac{\partial}{\partial\lambda}\log\det(𝑰 _ {n} + \lambda 𝑨)\big\vert _ {\lambda=0} = \mathop{\mathrm{tr}}\nolimits(𝑨)$ (`Theorem A.6`) and $\frac{\partial}{\partial\lambda}(𝑰 _ {n} + \lambda 𝑨)^{-1}\big\vert _ {\lambda=0} = -𝑨$ evaluated at the null MLE $(\widehat{\delta}, \widehat{\sigma}^{2}) = ((X^{\prime}X)^{-1}X^{\prime}Y,\thinspace n^{-1}\Vert\widehat{e}\Vert^{2})$ ($\widehat{e} = Y - X\widehat{\delta}$) gives the one-sided score $\frac{\partial\ell}{\partial\lambda}(\widehat{\delta}, \widehat{\sigma}^{2}, 0) = -\frac{1}{2}\mathop{\mathrm{tr}}\nolimits(𝑪𝑪^{\prime}) + \frac{1}{2\widehat{\sigma}^{2}}\widehat{e}^{\prime}𝑪𝑪^{\prime}\widehat{e}$. Because $𝟏 _ {n}$ lies in $\mathop{\mathrm{col}}\nolimits(X)$, orthogonality $\sum _ {t=1}^{n}\widehat{e} _ {t} = 0$ implies the $i$-th backward sum $(𝑪^{\prime}\widehat{e}) _ {i} = \sum _ {t=i}^{n}\widehat{e} _ {t}$ equals $-\sum _ {t=1}^{i-1}\widehat{e} _ {t}$ for $2 \le i \le n$ and $0 = \sum _ {t=1}^{n}\widehat{e} _ {t}$ for $i = 1$, hence $\widehat{e}^{\prime}𝑪𝑪^{\prime}\widehat{e} = \sum _ {j=1}^{n}(\sum _ {t=1}^{j}\widehat{e} _ {t})^{2}$, yielding the exact LM test statistic! (2) *Index bounds and positiveness of* $\widehat{\omega}^{2}$: In the Newey–West sum (`Definition (14.35 HAC and Newey-West covariance matrix estimators)`), for lag $\ell$ the inner sum runs over $\max(1, 1 + \ell) \le t \le \min(n, n + \ell)$, and the Fejér-Bartlett kernel ensures $\widehat{\omega}^{2} = \int _ {-\pi}^{\pi}\frac{1}{2\pi(M+1)}\bigl\vert\frac{\sin((M+1)\lambda/2)}{\sin(\lambda/2)}\bigr\vert^{2}\bigl\vert n^{-1/2}\sum _ {t=1}^{n}\widehat{e} _ {t}e^{-i\lambda t}\bigr\vert^{2}\thinspace d\lambda \ge 0$, with $\widehat{\omega}^{2} \gt 0$ whenever $\widehat{e} \ne 0$ and $M \lt n - 1$.

**Note.** Defines the local level model $Y _ t = \mu + \theta S _ t + e _ t$ (and linear-trend extension $Y _ t = \mu + \beta t + \theta S _ t + e _ t$) with random walk $S _ t = S _ {t-1} + u _ t$, the stationarity null $ℍ _ 0: \sigma _ u^2 = 0$ against $ℍ _ 1: \sigma _ u^2 \gt 0$, the Newey-West long-run variance estimators $\widehat{\omega}^2$ and $\widetilde{\omega}^2$ with lag truncation $M$, and the upper-tailed statistics $\mathrm{KPSS} _ 1$ (demeaned residuals) and $\mathrm{KPSS} _ 2$ (linearly detrended residuals). Section 16.14 KPSS Stationarity Test. Source passage: Ch_16/Ch_16.md, lines 738-785; manuscript p. 570-571.

**Note (references).** (1) Kwiatkowski, Denis, Peter C. B. Phillips, Peter Schmidt, and Yongcheol Shin (1992): “Testing the null hypothesis of stationarity against the alternative of a unit root,” *Journal of Econometrics*, 54, 159-178. · [DOI 10.1016/0304-4076(92)90104-y](https://doi.org/10.1016/0304-4076%2892%2990104-y)

---

### Theorem 16.15

**Depends on:** Assumption 16.1, Definition (16.7 demeaned and detrended Brownian motions and Brownian bridge), Definition (16.14 local level model and KPSS statistics)

**Regime.** Stationary (for $\mathrm{KPSS} _ 1$) or trend-stationary (for $\mathrm{KPSS} _ 2$) series whose demeaned or detrended component satisfies short-memory stationarity with positive long-run variance and consistent Newey-West estimator.

**Delivers.** Null asymptotic distributions $\mathrm{KPSS} _ 1 \xrightarrow{d} \int _ 0^1 V(r)^2 dr$ (integrated squared Brownian bridge) and $\mathrm{KPSS} _ 2 \xrightarrow{d} \int _ 0^1 V _ 2(r)^2 dr$ (integrated squared second-level Brownian bridge).

**Statement.**
**Theorem 16.15** If $Y _ {t}$ follows Assumption 16.1 then

$$
    \mathrm{KPSS} _ {1} \underset{d}{\longrightarrow} \int _ {0}^{1} V^{2}
$$

and

$$
    \mathrm{KPSS} _ {2} \underset{d}{\rightarrow} \int _ {0}^{1} V _ {2}^{2}
$$

where $V(r)=W(r)-r W(1)$ is a Brownian bridge, and $V _ {2}(r)=W(r)-$ $\left(\int _ {0}^{r} X(s) d s\right)^{\prime}\left(\int _ {0}^{1} X X^{\prime}\right)^{\prime} \int _ {0}^{1} X d W$ with $X(s)=(1, s)^{\prime}$.

**Proof.** Not proved in source.

**Note (printed slip).** In the formula for $V _ 2(r)$, the middle matrix factor prints $(\int _ 0^1 X X')'$ with a transpose prime instead of an inverse; read $(\int _ 0^1 X X')^{-1}$.

**Note (addendum).** The statement opens 'If $Y _ t$ follows Assumption 16.1', whereas Assumption 16.1 imposes short-memory stationarity on the first difference $\Delta Y _ t$ (making $Y _ t$ a unit root process under the alternative rather than stationary under the null). Theorem 16.15 gives the null asymptotic distributions under $ℍ _ 0: \sigma _ u^2 = 0$, which require the stationary component $e _ t$ in the local level model for $Y _ t$ (rather than $\Delta Y _ t$) to satisfy the short-memory condition of Assumption 16.1.

**Note (addendum).** Mathematical completion (omitted proof of KPSS null limit distributions): As noted in the addendum, `Theorem 16.15` states the *null* ($ℍ _ {0} : \sigma _ {u}^{2} = 0$) asymptotic distributions, so the short-memory linear-process condition of `Assumption 16.1` (or the $\alpha$-mixing conditions of `Theorem 16.4` and Newey–West consistency `Theorem 14.34`) must hold for the *stationary error* $e _ {t}$ *itself*—not $\Delta Y _ {t}$—in $Y _ {t} = \mu + e _ {t}$ (for $\mathrm{KPSS} _ {1}$) or $Y _ {t} = \mu + \beta t + e _ {t}$ (for $\mathrm{KPSS} _ {2}$), together with strictly positive long-run variance $\omega^{2} := \sum _ {\ell=-\infty}^{\infty}𝔼[e _ {t}e _ {t-\ell}] \gt 0$ and bandwidth rate $M = M _ {n} \to \infty$ with $M _ {n}/n^{1/2} \to 0$ (or $M _ {n}/n^{1/3} \to 0$ under `Theorem 14.34`; see Kwiatkowski, Phillips, Schmidt, and Shin (1992, Theorem 1)). Proof: Define the partial-sum process $S _ {n}^{e}(r) := n^{-1/2}\sum _ {t=1}^{\lfloor nr \rfloor}e _ {t} \xrightarrow{d} \omega W(r)$ in $\ell^{\infty}([0, 1])$ (`Theorem 16.3` or `Theorem 16.4`). (1) $\mathrm{KPSS} _ {1}$ *(intercept)*: Since $\widehat{e} _ {t} = e _ {t} - \bar{e} _ {n}$, its cumulative sum is $n^{-1/2}\sum _ {t=1}^{\lfloor nr \rfloor}\widehat{e} _ {t} = S _ {n}^{e}(r) - \frac{\lfloor nr \rfloor}{n}S _ {n}^{e}(1) \xrightarrow{d} \omega(W(r) - rW(1)) = \omega V(r)$ uniformly on $[0, 1]$ (`Theorem 16.5`, Part 3). By the Riemann-integral CMT, $n^{-2}\sum _ {i=1}^{n}(\sum _ {t=1}^{i}\widehat{e} _ {t})^{2} = \int _ {0}^{1}\bigl(n^{-1/2}\sum _ {t=1}^{\lfloor nr \rfloor}\widehat{e} _ {t}\bigr)^{2}\thinspace dr + O _ {p}(n^{-1}) \xrightarrow{d} \omega^{2}\int _ {0}^{1}V(r)^{2}\thinspace dr$. (2) $\mathrm{KPSS} _ {2}$ *(intercept and linear trend)*: Writing $X _ {t} = (1, t)^{\prime}$ and $D _ {n} = \mathop{\mathrm{diag}}\nolimits(1, n)$, OLS residuals satisfy $\widetilde{e} _ {t} = e _ {t} - X _ {t}^{\prime}(\sum _ {s=1}^{n}X _ {s}X _ {s}^{\prime})^{-1}\sum _ {s=1}^{n}X _ {s}e _ {s}$. Because deterministic $X(s) = (1, s)^{\prime}$ has smooth bounded variation, summation by parts (or `Theorem 16.6`) gives $D _ {n}^{-1}n^{-1/2}\sum _ {s=1}^{n}X _ {s}e _ {s} = X(1)S _ {n}^{e}(1) - \sum _ {s=1}^{n-1}(D _ {n}^{-1}(X _ {s+1} - X _ {s}))S _ {n}^{e}(s/n) \xrightarrow{d} \omega\bigl(X(1)W(1) - \int _ {0}^{1}X^{\prime}(s)W(s)\thinspace ds\bigr) = \omega\int _ {0}^{1}X(s)\thinspace dW(s)$ jointly with $S _ {n}^{e} \xrightarrow{d} \omega W$, while $D _ {n}^{-1}n^{-1}\sum _ {t=1}^{\lfloor nr \rfloor}X _ {t} \to \int _ {0}^{r}X(s)\thinspace ds = (r, r^{2}/2)^{\prime}$ uniformly in $r \in [0, 1]$. Thus $n^{-1/2}\sum _ {t=1}^{\lfloor nr \rfloor}\widetilde{e} _ {t} \xrightarrow{d} \omega\bigl[W(r) - (\int _ {0}^{r}X(s)\thinspace ds)^{\prime}(\int _ {0}^{1}XX^{\prime})^{-1}\int _ {0}^{1}X\thinspace dW\bigr] = \omega V _ {2}(r)$ uniformly on $[0, 1]$, which simplifies via $\bigl[\substack{1\cr 1/2}\mkern4mu \substack{1/2\cr 1/3}\bigr]^{-1} = \bigl[\substack{4\cr -6}\mkern4mu \substack{-6\cr 12}\bigr]$ and $\int _ {0}^{1}s\thinspace dW(s) = W(1) - \int _ {0}^{1}W(s)\thinspace ds$ to the explicit formula $V _ {2}(r) = W(r) + (2r - 3r^{2})W(1) + (-6r + 6r^{2})\int _ {0}^{1}W(s)\thinspace ds$ (Kwiatkowski, Phillips, Schmidt, and Shin (1992, Equation (17))). Combining with $\widehat{\omega}^{2} \xrightarrow{p} \omega^{2} \gt 0$ and $\widetilde{\omega}^{2} \xrightarrow{p} \omega^{2} \gt 0$ (an additional assumption: `Theorem 14.34` gives it only under its stronger conditions, $𝔼\vert e _ t\vert^{r} \lt \infty$ for some $r \gt 8$, $\sum _ {\ell}\alpha(\ell)^{1/2 - 4/r} \lt \infty$ and $M^{3}/n = O(1)$, which neither `Assumption 16.1` nor the conditions of `Theorem 16.4` imply; under them, since $\widehat{\mu} - \mu = O _ {p}(n^{-1/2})$ and $D _ {n}(\widetilde{\theta} - \theta) = O _ {p}(n^{-1/2})$ contribute $O _ {p}(M _ {n}/n) = o _ {p}(1)$ to the Bartlett sum) cancels $\omega^{2}$ by Slutsky! Under the unit-root alternative $ℍ _ {1} : \sigma _ {u}^{2} \gt 0$, $n^{-2}\sum _ {i=1}^{n}(\sum _ {t=1}^{i}\widehat{e} _ {t})^{2} = O _ {p}(n^{2})$ while $\widehat{\omega}^{2} = O _ {p}(M _ {n}n)$, so $\mathrm{KPSS} _ {1}, \mathrm{KPSS} _ {2} = O _ {p}(n/M _ {n}) \xrightarrow{p} +\infty$ whenever $M _ {n}/n \to 0$ (Kwiatkowski, Phillips, Schmidt, and Shin (1992, Theorem 2)).

**Note.** The commentary names $V _ 2(r)$ a Second-level Brownian Bridge. Section 16.14 KPSS Stationarity Test. Source passage: Ch_16/Ch_16.md, lines 787-799; manuscript p. 571.

**Note (references).** (1) Kwiatkowski, Denis, Peter C. B. Phillips, Peter Schmidt, and Yongcheol Shin (1992): “Testing the null hypothesis of stationarity against the alternative of a unit root,” *Journal of Econometrics*, 54, 159-178. · [DOI 10.1016/0304-4076(92)90104-y](https://doi.org/10.1016/0304-4076%2892%2990104-y)

**Note (machine verification):** [Partial Lean 4 proof](../../../lean/Hansen_METRICS/Ch16/KPSSUnderNull.lean#L188-L293). Proved: the limit of the statistic with an intercept. Not proved: the limit of the statistic with a trend, whose proof takes as given that its variance estimator approaches the one with an intercept. Also: [`theorem_16_15_intercept_of_mixing_hac`](../../../lean/Hansen_METRICS/Ch16/KPSSUnderNull.lean#L296-L399), [`theorem_16_15`](../../../lean/Hansen_METRICS/Ch16/KPSSUnderNull.lean#L147-L185)

---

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

---

### Definition (16.16 non-stationary VAR representations)

**Depends on:** Definition 16.3

**Statement.**
Let $Y _ {t}$ be an $m \times 1$ time series. Suppose that $Y _ {t}$ satisfies a VAR(p-1) in first differences, thus $𝑫(\mathrm{L}) \Delta Y _ {t}=$ $e _ {t}$ where $𝑫(z)$ is invertible and $\Sigma=\mathop{\mathrm{var}}\nolimits\left[e _ {t}\right]\gt0$. Then $\Delta Y _ {t}$ has the long-run covariance matrix $\Omega=$ $𝑫(1)^{-1} \Sigma 𝑫(1)^{-1 \prime}\gt0$. In this case $Y _ {t}$ is a vector $I(1)$ process in the sense that each element of $Y _ {t}$ is $I(1)$ and so are all linear combinations of $Y _ {t}$.

The model can be written as a VAR in levels as

$$
    Y _ {t}=𝑨 _ {1} Y _ {t-1}+𝑨 _ {2} Y _ {t-2}+\cdots+𝑨 _ {p} Y _ {t-p}+e _ {t} \qquad (16.14)
$$

where $𝑨 _ {1}+𝑨 _ {2}+\cdots+𝑨 _ {p}=𝑰 _ {m}$. It can also be written in the mixed format

$$
    \Delta Y _ {t}=𝑨 Y _ {t-1}+𝑫 _ {1} \Delta Y _ {t-1}+\cdots+𝑫 _ {p-1} \Delta Y _ {t-p+1}+e _ {t} \qquad (16.15)
$$

where $𝑨=0$. These are equivalent algebraic representations. Let $d=\mathop{\mathrm{vec}}\nolimits\left(\left(𝑫 _ {1}, \ldots, 𝑫 _ {p-1}\right)^{\prime}\right)$.

Let $(\widehat{𝑨}, \widehat{d})$ be the multivariate least squares estimator of (16.15). Set $X _ {t}=\left(\Delta Y _ {t-1}, \ldots, \Delta Y _ {t-p+1}\right)$.

**Note (addendum).** Mathematical completion: Explicitly, writing $𝑫(z) = 𝑰 _ {m} - 𝑫 _ {1}z - \dots - 𝑫 _ {p-1}z^{p-1}$ ($p \ge 1$; for $p = 1$, $𝑫(z) = 𝑰 _ {m}$ and no lagged differences appear in (16.15)), expanding $(1 - z)𝑫(z) - 𝑨z = 𝑰 _ {m} - \sum _ {j=1}^{p}𝑨 _ {j}z^{j}$ matches coefficients via the bijective linear transformation $𝑨 = -(𝑰 _ {m} - \sum _ {j=1}^{p}𝑨 _ {j})$ and $𝑫 _ {j} = -\sum _ {k=j+1}^{p}𝑨 _ {k}$ ($j = 1, \dots, p - 1$), with inverse $𝑨 _ {1} = 𝑰 _ {m} + 𝑨 + 𝑫 _ {1}$, $𝑨 _ {j} = 𝑫 _ {j} - 𝑫 _ {j-1}$ ($2 \le j \le p - 1$), and $𝑨 _ {p} = -𝑫 _ {p-1}$ (Lütkepohl (2005, Section 6.3)). Invertibility of $𝑫(z)$ ($\det 𝑫(z) \ne 0$ for all $\vert z\vert \le 1$) ensures $\det 𝑫(1) \ne 0$, so ${\Sigma \gt 0}$ implies $\Omega = 𝑫(1)^{-1}\Sigma 𝑫(1)^{-1\prime} \gt 0$, making $\Delta Y _ {t}$ full-rank $I(0)$ (`Definition 16.3`) and $c^{\prime}Y _ {t} \sim I(1)$ for every $c \in ℝ^{m} \setminus \lbrace0\rbrace$ (ruling out any cointegration: cointegrating rank $r = 0$). Also note vectorization conventions: with $X _ {t} := (\Delta Y _ {t-1}^{\prime}, \dots, \Delta Y _ {t-p+1}^{\prime})^{\prime} \in ℝ^{m(p-1)}$, writing $𝑫 _ {\bullet} := [𝑫 _ {1}, \dots, 𝑫 _ {p-1}] \in ℝ^{m \times m(p-1)}$ gives $𝑫 _ {\bullet}X _ {t} = (𝑰 _ {m} \otimes X _ {t}^{\prime})\mathop{\mathrm{vec}}\nolimits(𝑫 _ {\bullet}^{\prime})$ (`Theorem A.7`), matching $d = \mathop{\mathrm{vec}}\nolimits((𝑫 _ {1}, \dots, 𝑫 _ {p-1})^{\prime}) = \mathop{\mathrm{vec}}\nolimits(𝑫 _ {\bullet}^{\prime})$ and the Kronecker covariance $𝑽$ in `Theorem 16.16`.

**Note.** Defines an $m \times 1$ vector $I(1)$ process generated by an invertible VAR(p-1) in first differences $𝑫(\mathrm{L})\Delta Y _ t = e _ t$ with full-rank long-run covariance $\Omega = 𝑫(1)^{-1}\Sigma 𝑫(1)^{-1'} \gt 0$, its levels VAR(p) form (16.14) with $𝑨 _ 1 + \dots + 𝑨 _ p = 𝑰 _ m$, and its mixed error-correction-style form $\Delta Y _ t = 𝑨 Y _ {t-1} + 𝑫 _ 1 \Delta Y _ {t-1} + \dots + 𝑫 _ {p-1}\Delta Y _ {t-p+1} + e _ t$ (16.15) with $𝑨 = 0$. Section 16.16 NonStationary VARs. Source passage: Ch_16/Ch_16.md, lines 931-947; manuscript p. 577.

**Note (references).** (1) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)

---

[Previous part](part_04.md) · [Next part](part_06.md)
