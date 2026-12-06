[Econometrics: records](../README.md) / [`ch14`](../ch14.md) / part 9 of 9

### Definition (14.41 static distributed lag and AR-DL models)

**Depends on:** Definition (14.40 linear time series regression model and OLS estimator)

**Statement.**
Let $\left(Y _ {t}, Z _ {t}\right)$ be paired observations with $Y _ {t}$ the dependent variable and $Z _ {t}$ an observed regressor vector which does not include lagged $Y _ {t}$.

The simplest regression model is the static equation

$$
    Y _ {t}=\alpha+Z _ {t}^{\prime} \beta+e _ {t} .
$$

This is (14.54) by setting $X _ {t}=\left(1, Z _ {t}^{\prime}\right)^{\prime}$. Static models are motivated to describe how $Y _ {t}$ and $Z _ {t}$ co-move. Their advantage is their simplicity. The disadvantage is that they are difficult to interpret. The coefficient is the best linear predictor (14.55) but almost certainly is dynamically misspecified. The regression of $Y _ {t}$ on contemporeneous $Z _ {t}$ is difficult to interpret without a causal framework since the two may be simultaneous. If this regression is estimated it is important that the standard errors be calculated using the Newey-West method to account for serial correlation in the error.

A model which allows the regressor to have impact over several periods is called a **distributed lag (DL)** model. It takes the form

$$
    Y _ {t}=\alpha+Z _ {t-1}^{\prime} \beta _ {1}+Z _ {t-2}^{\prime} \beta _ {2}+\cdots+Z _ {t-q}^{\prime} \beta _ {q}+e _ {t} .
$$

It is also possible to include the contemporenous regressor $Z _ {t}$. In this model the leading coefficient $\beta _ {1}$ represents the initial impact of $Z _ {t}$ on $Y _ {t}, \beta _ {2}$ represents the impact in the second period, and so on. The cumulative impact is the sum of the coefficients $\beta _ {1}+\cdots+\beta _ {q}$ which is called the **long-run multiplier**.

The distributed lag model falls in the class (14.54) by setting $X _ {t}=\left(1, Z _ {t-1}^{\prime}, Z _ {t-2}^{\prime}, \ldots, Z _ {t-q}^{\prime}\right)^{\prime}$. While it allows for a lagged impact of $Z _ {t}$ on $Y _ {t}$, the model does not incorporate serial correlation so the error $e _ {t}$ should be expected to be serially correlated. Thus the model is (typically) dynamically misspecified which can make interpretation difficult. It is also necessary to use Newey-West standard errors to account for the serial correlation.

A more complete model combines autoregressive and distributed lags. It takes the form

$$
    Y _ {t}=\alpha _ {0}+\alpha _ {1} Y _ {t-1}+\cdots+\alpha _ {p} Y _ {t-p}+Z _ {t-1}^{\prime} \beta _ {1}+\cdots+Z _ {t-q}^{\prime} \beta _ {q}+e _ {t} .
$$

This is called an **autoregressive distributed lag (AR-DL)** model. It nests both the autoregressive and distributed lag models thereby combining serial correlation and dynamic impact. The AR-DL model falls in the class (14.54) by setting $X _ {t}=\left(1, Y _ {t-1}, \ldots, Y _ {t-p}, Z _ {t-1}^{\prime}, \ldots, Z _ {t-q}^{\prime}\right)^{\prime}$.

If the lag orders $p$ and $q$ are selected sufficiently large the AR-DL model will have an error which is approximately white noise in which case the model can be interpreted as dynamically well-specified and conventional standard error methods can be used.

In an AR-DL specification the long-run multiplier is

$$
    \frac{\beta _ {1}+\cdots+\beta _ {q}}{1-\alpha _ {1}-\cdots-\alpha _ {p}}
$$

which is a nonlinear function of the coefficients.

**Referenced equations:**

$$
    Y _ {t}=X _ {t}^{\prime} \beta+e _ {t} . \qquad (14.54)
$$

$$
    \beta=\left(𝔼\left[X _ {t} X _ {t}^{\prime}\right]\right)^{-1} 𝔼\left[X _ {t} Y _ {t}\right] . \qquad (14.55)
$$

**Note (addendum).** Mathematical completion: In the $\mathop{\text{AR-DL}}\nolimits(p, q)$ model $\alpha(\mathrm{L})Y _ t = \alpha _ 0 + \beta _ 1' Z _ {t-1} + \cdots + \beta _ q' Z _ {t-q} + e _ t$ with $\alpha(z) = 1 - \alpha _ 1 z - \cdots - \alpha _ p z^p$, interpreting the ratio $\theta _ {\mathrm{LR}} := \frac{\beta _ 1 + \cdots + \beta _ q}{1 - \alpha _ 1 - \cdots - \alpha _ p} \in ℝ^{\dim(Z)}$ as a genuine *long-run cumulative dynamic multiplier* requires $\alpha(1) = 1 - \sum _ {j=1}^p \alpha _ j \ne 0$ for algebraic existence AND causal stability ($\alpha(z) \ne 0$ for all $\vert z\vert \le 1$, `Theorem 14.23`, which implies $\alpha(1) \gt 0$ since $\alpha(0) = 1 \gt 0$ and $\alpha(x)$ cannot cross ${0}$ on $[0, 1]$!): under causal stability, inverting $\alpha(\mathrm{L})$ via `Theorem 14.24` yields $Y _ t = \frac{\alpha _ 0}{\alpha(1)} + \sum _ {k=0}^\infty C _ k' Z _ {t-1-k} + \alpha(\mathrm{L})^{-1}e _ t$, where the $\text{period-}k$ dynamic multiplier matrices $C(z) := \alpha(z)^{-1}(\beta _ 1 + \beta _ 2 z + \cdots + \beta _ q z^{q-1}) = \sum _ {k=0}^\infty C _ k z^k$ are absolutely summable and sum to $\sum _ {k=0}^\infty C _ k = C(1) = \frac{\beta _ 1 + \cdots + \beta _ q}{1 - \alpha _ 1 - \cdots - \alpha _ p}$ (equivalently, the shift in steady-state $\bar{Y}$ per permanent unit shift in $\bar{Z}$). Asymptotic standard errors for $\widehat{\theta} _ {\mathrm{LR}}$ follow from the Delta Method (`Theorem 6.8`) using the Jacobian $\nabla _ {(\alpha _ {1:p}', \beta _ {1:q}')}\theta _ {\mathrm{LR}} = \alpha(1)^{-1}(\theta _ {\mathrm{LR}}𝟏 _ p', 𝟏 _ q' \otimes 𝑰 _ {\dim Z})$ evaluated at OLS estimates (beware weak-identification/Fieller distortion if $\widehat{\alpha}(1)$ is near ${0}$).

**Note.** Section 14.41 Static, Distributed Lag, and Autoregressive Distributed Lag Models. Source passage: Ch_14/Ch_14.md, lines 1798-1834; manuscript p. 491.

---

### Definition (14.42 linear and quadratic time trend models and detrending)

**Depends on:** Definition (14.41 static distributed lag and AR-DL models)

**Statement.**
Many economic time series have means which change over time. A useful way to think about this is the components model

$$
    Y _ {t}=T _ {t}+u _ {t}
$$

where $T _ {t}$ is the trend component and $u _ {t}$ is the stochastic component. The latter can be modeled by a linear process or autoregression

$$
    \alpha(\mathrm{L}) u _ {t}=e _ {t} .
$$

The trend component is often modeled as a linear function in the time index

$$
    T _ {t}=\beta _ {0}+\beta _ {1} t
$$

or a quadratic function in time

$$
    T _ {t}=\beta _ {0}+\beta _ {1} t+\beta _ {2} t^{2} .
$$

These models are typically not thought of as being literally true but rather as useful approximations.

When we write down time series models we write the index as $t=1, \ldots, n$. But in practical applications the time index corresponds to a date, e.g. $t=1960,1961, \ldots, 2017$. Furthermore, if the data is at a higher frequency than annual then it is incremented in fractional units. This is not of fundamental importance; it merely changes the meaning of the intercept $\beta _ {0}$ and slope $\beta _ {1}$. Consequently these should not be interpreted outside of how the time index is defined.

One traditional way of dealing with time trends is to "detrend" the data. This means using an estimation method to estimate the trend and subtract it off. The simplest method is least squares linear detrending. Given the linear model

$$
    Y _ {t}=\beta _ {0}+\beta _ {1} t+u _ {t} \qquad (14.57)
$$

the coefficients are estimated by least squares. The detrended series is the residual $\widehat{u} _ {t}$. More intricate methods can be used but they have a similar flavor.

An alternative is to include a time trend in the estimated regression. If we have an autoregression, a distributed lag, or an AL-DL model, we add a time index to obtain a model of the form

$$
    Y _ {t}=\alpha _ {0}+\alpha _ {1} Y _ {t-1}+\cdots+\alpha _ {p} Y _ {t-p}+Z _ {t-1}^{\prime} \beta _ {1}+\cdots+Z _ {t-q}^{\prime} \beta _ {q}+\gamma t+e _ {t} .
$$

Estimation by least squares is equivalent to estimation after linear detrending by the FWL theorem. Inclusion of a linear (and possibly quadratic) time trend in a regression model is typically the easiest method to incorporate time trends.

**Note (addendum).** Mathematical completion: By the Frisch-Waugh-Lovell (`FWL`) projection theorem (`Theorem 3.4`), for any sample size $n \gt p _ {\mathrm{trend}} + k$ where the deterministic trend matrix $𝑻 _ n := [\tau _ 1, \dots, \tau _ n]' \in ℝ^{n \times (p _ {\mathrm{trend}}+1)}$ with $\tau _ t = (1, t, \dots, t^{p _ {\mathrm{trend}}})'$ has full column rank $p _ {\mathrm{trend}} + 1$ (always true for $n \ge p _ {\mathrm{trend}} + 1$ since $[\tau _ 1, \dots, \tau _ {p _ {\mathrm{trend}}+1}]'$ is a nonsingular Vandermonde matrix with $\det = \prod _ {1 \le i \lt j \le p _ {\mathrm{trend}}+1}(j - i) \gt 0$, Horn and Johnson (2012, Section 0.9.11)), regressing $Y _ t$ on $(\tau _ t', W _ t')'$ produces the *exact same* finite-sample slope vector $\widehat{\delta}$ and residuals $\widehat{e} _ t$ as first regressing BOTH $Y _ t$ and every regressor in $W _ t$ on $\tau _ t$ and then regressing $\widetilde{Y} _ t$ on $\widetilde{W} _ t$ (note: detrending ONLY $Y _ t$ without detrending $W _ t$ produces $\widehat{\delta}$ only when $𝑻 _ n'𝑾 _ n = 𝟎$, though if $W _ t$ is zero-mean stationary after removing its intercept, omitting trend from $W _ t$ differs at $O _ p(n^{-1/2})$ only if $W _ t$ is untrended—whereas if $W _ t$ also has a deterministic linear trend, detrending BOTH is mandatory for consistency!).

**Note.** Section 14.42 Time Trends. Source passage: Ch_14/Ch_14.md, lines 1838-1872, 1962-1968; manuscript p. 491-494.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Theorem 14.36

**Depends on:** none

**Regime.** deterministic power sum; exponent r > 0

**Delivers.** asymptotic limit n^{-1-r} sum\_{t=1}^n t^r -> 1/(1 + r) as n -> infty

**Statement.**
**Theorem 14.36** For any $r\gt0$, as $n \rightarrow \infty, n^{-1-r} \sum _ {t=1}^{n} t^{r} \longrightarrow 1 /(1+r)$.

**Proof.**
We need to study the behavior of the sums in the design matrix. For this the following result is useful, which follows by taking the limit of the Riemann sum for the integral $\int _ {0}^{1} x^{r} d x=1 /(1+r)$.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 14.36): Supply a direct, elementary integral-comparison proof with explicit $\text{finite-}n$ error bounds requiring no external Riemann-sum theorem. Fix any real $r \gt 0$ and integer $n \ge 1$. Because $f(x) := x^r$ is continuous and strictly increasing on $[0, \infty)$, for every integer $t \in \lbrace1, \dots, n\rbrace$ we have $(t - 1)^r \le x^r \le t^r$ for all $x \in [t - 1, t]$. Integrating over $[t - 1, t]$ gives $(t - 1)^r \le \int _ {t-1}^t x^r\thinspace dx \le t^r$ for each $t = 1, \dots, n$. Summing the right-hand inequality $\int _ {t-1}^t x^r\thinspace dx \le t^r$ over $t = 1, \dots, n$ yields the lower bound $\frac{n^{1+r}}{1 + r} = \int _ 0^n x^r\thinspace dx = \sum _ {t=1}^n \int _ {t-1}^t x^r\thinspace dx \le \sum _ {t=1}^n t^r$. Summing the left-hand inequality $(t - 1)^r \le \int _ {t-1}^t x^r\thinspace dx$ over $t = 1, \dots, n$ gives $\sum _ {s=0}^{n-1} s^r \le \int _ 0^n x^r\thinspace dx = \frac{n^{1+r}}{1 + r}$; adding $n^r$ to both sides yields the upper bound $\sum _ {t=1}^n t^r \le \frac{n^{1+r}}{1 + r} + n^r$. Dividing this two-sided sandwich by $n^{1+r} \gt 0$ produces the exact finite-sample inequality $\frac{1}{1 + r} \le n^{-1-r}\sum _ {t=1}^n t^r \le \frac{1}{1 + r} + \frac{1}{n}$ for all $n \ge 1$! By the squeeze theorem as $n \to \infty$, $\lim _ {n \to \infty} n^{-1-r}\sum _ {t=1}^n t^r = \frac{1}{1 + r}$ (at rate $O(n^{-1})$; note the same limit $\frac{1}{1 + r}$ also holds for $r = 0$ trivially and for $-1 \lt r \lt 0$ by reversing the monotone integral inequalities on $[t - 1, t]$!).

**Note.** Justified immediately before the theorem box as the Riemann-sum limit of int_0^1 x^r dx = 1/(1+r). Section 14.42 Time Trends. Source passage: Ch_14/Ch_14.md, lines 1887-1887; proof lines 1885-1885; manuscript p. 492.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/LinearTrends.lean#L25-L70)

---

### Result (14.42 consistency and convergence rates of linear trend OLS)

**Depends on:** Definition (14.42 linear and quadratic time trend models and detrending), Result (14.13 convergence of normalized sample mean variance), Theorem 14.15, Theorem 14.36

**Regime.** linear trend model Y_t = beta_0 + beta_1 t + u_t (14.57) with stationary error u_t satisfying the mixing and moment conditions of Theorem 14.15

**Delivers.** joint stochastic boundedness (n^{1/2}(beta_hat_0 - beta_0), n^{3/2}(beta_hat_1 - beta_1))' = O_p(1), establishing n^{1/2}-consistency of beta_hat_0 and n^{3/2}-consistency of beta_hat_1

**Statement.**

$$
    \binom{n^{1 / 2}\left(\widehat{\beta} _ {0}-\beta _ {0}\right)}{n^{3 / 2}\left(\widehat{\beta} _ {1}-\beta _ {1}\right)}=O _ {p}(1) .
$$

This shows that both coefficients are consistent, $\widehat{\beta} _ {0}$ converges at the standard $n^{1 / 2}$ rate, and $\widehat{\beta} _ {1}$ converges at the faster $n^{3 / 2}$ rate.

The consistency of the coefficient estimators (and their rates of convergence) can be used to show that linear detrending (regression of $Y _ {t}$ on an intercept and time trend to obtain a residual $\widehat{u} _ {t}$ ) is consistent for the error $u _ {t}$ in (14.57).

**Referenced equations:**

$$
    Y _ {t}=\beta _ {0}+\beta _ {1} t+u _ {t} \qquad (14.57)
$$

**Proof.**
Let us demonstrate that the least squares estimator of the coefficients in (14.57) is consistent. We can write the estimator as

$$
    \binom{\widehat{\beta} _ {0}-\beta _ {0}}{\widehat{\beta} _ {1}-\beta _ {1}}=\left(\begin{array}{cc}
    n & \sum _ {t=1}^{n} t \cr
    \sum _ {t=1}^{n} t & \sum _ {t=1}^{n} t^{2}
    \end{array}\right)^{-1}\binom{\sum _ {t=1}^{n} u _ {t}}{\sum _ {t=1}^{n} t u _ {t}} .
$$

Theorem 14.36 implies that

$$
    \frac{1}{n^{2}} \sum _ {t=1}^{n} t \rightarrow \frac{1}{2}
$$

and

$$
    \frac{1}{n^{3}} \sum _ {t=1}^{n} t^{2} \rightarrow \frac{1}{3} .
$$

What is interesting about these results is that the sums require normalizations other than $n^{-1}$ !

To handle this in multiple regression it is convenient to define a scaling matrix which normalizes each element in the regression by its convergence rate. Define the matrix

$$
    D _ {n}=\left[\begin{array}{ll}1 & 0 \cr 0 & n\end{array}\right] .
$$

The first diagonal element is the intercept and second for the time trend. Then

$$
    \begin{aligned}
    D _ {n}\binom{\widehat{\beta} _ {0}-\beta _ {0}}{\widehat{\beta} _ {1}-\beta _ {1}} & =D _ {n}\left(\begin{array}{cc}
    n & \sum _ {t=1}^{n} t \cr
    \sum _ {t=1}^{n} t & \sum _ {t=1}^{n} t^{2}
    \end{array}\right)^{-1} D _ {n} D _ {n}^{-1}\binom{\sum _ {t=1}^{n} u _ {t}}{\sum _ {t=1}^{n} t u _ {t}} \cr
    & =\left(D _ {n}^{-1}\left(\begin{array}{cc}
    n & \sum _ {t=1}^{n} t \cr
    \sum _ {t=1}^{n} t & \sum _ {t=1}^{n} t^{2}
    \end{array}\right) D _ {n}^{-1}\right)^{-1}\binom{\sum _ {t=1}^{n} u _ {t}}{\frac{1}{n} \sum _ {t=1}^{n} t u _ {t}} \cr
    & =\left(\begin{array}{cc}
    n & \frac{1}{n} \sum _ {t=1}^{n} t \cr
    \frac{1}{n} \sum _ {t=1}^{n} t & \frac{1}{n^{2}} \sum _ {t=1}^{n} t^{2}
    \end{array}\right)^{-1}\binom{\sum _ {i=1}^{n} u _ {t}}{\frac{1}{n} \sum _ {i=1}^{n} t u _ {t}} .
    \end{aligned}
$$

Multiplying by $n^{1 / 2}$ we obtain

$$
    \binom{n^{1 / 2}\left(\widehat{\beta} _ {0}-\beta _ {0}\right)}{n^{3 / 2}\left(\widehat{\beta} _ {1}-\beta _ {1}\right)}=\left(\begin{array}{cc}
    1 & \frac{1}{n^{2}} \sum _ {t=1}^{n} t \cr
    \frac{1}{n^{2}} \sum _ {t=1}^{n} t & \frac{1}{n^{3}} \sum _ {t=1}^{n} t^{2}
    \end{array}\right)^{-1}\binom{\frac{1}{n^{1 / 2}} \sum _ {t=1}^{n} u _ {t}}{\frac{1}{n^{3 / 2}} \sum _ {t=1}^{n} t u _ {t}} .
$$

The denominator matrix satisfies

$$
    \left(\begin{array}{cc}
    1 & \frac{1}{n^{2}} \sum _ {t=1}^{n} t \cr
    \frac{1}{n^{2}} \sum _ {t=1}^{n} t & \frac{1}{n^{3}} \sum _ {t=1}^{n} t^{2}
    \end{array}\right) \rightarrow\left(\begin{array}{cc}
    1 & \frac{1}{2} \cr
    \frac{1}{2} & \frac{1}{3}
    \end{array}\right)
$$

which is invertible. Setting $X _ {n t}=(t / n, 1)$, the numerator vector can be written as $n^{-1 / 2} \sum _ {t=1}^{n} X _ {n t} u _ {t}$. It has variance

$$
    \begin{aligned}
    \left\Vert\mathop{\mathrm{var}}\nolimits\left[\frac{1}{n^{1 / 2}} \sum _ {t=1}^{n} X _ {n t} u _ {t}\right]\right\Vert & =\left\Vert\frac{1}{n} \sum _ {t=1}^{n} \mkern0mu \sum _ {j=1}^{n} X _ {n t} X _ {n j}^{\prime} 𝔼\left[u _ {t} u _ {j}\right]\right\Vert \cr
    & \leq \sqrt{2} \sum _ {\ell=-\infty}^{\infty}\left\Vert 𝔼\left[u _ {t} u _ {j}\right]\right\Vert\lt\infty
    \end{aligned}
$$

by Theorem 14.15 if $u _ {t}$ satisfies the mixing and moment conditions for the central limit theorem. This means that the numerator vector is $O _ {p}(1)$. (It is also asymptotically normal but we defer this demonstration for now.) We conclude that

**Note (printed slip).** In the third line of the display for $D _ {n}(\widehat{\beta}-\beta)$, the numerator vector prints summation index $i=1$ while the summands are $u _ {t}$ and $t u _ {t}$; read $\sum _ {t=1}^{n} u _ {t}$ and $\frac{1}{n}\sum _ {t=1}^{n} t u _ {t}$.

**Note (printed slip).** In the variance bound for $n^{-1/2}\sum _ {t=1}^{n} X _ {nt} u _ {t}$, the second line prints $\sqrt{2}\sum _ {\ell=-\infty}^{\infty}\Vert 𝔼[u _ {t} u _ {j}]\Vert$ with unbound index $j$ and factor $\sqrt{2}$; since $X _ {n t}=(t/n,1)$ has $\Vert X _ {nt} X _ {nj}^{\prime}\Vert \leq 2$, read $2\sum _ {\ell=-\infty}^{\infty} \vert 𝔼[u _ {t} u _ {t-\ell}]\vert$.

**Note (addendum).** Mathematical completion: Make all hypotheses, minor printed slips, and asymptotic steps completely explicit for Lean 4 formalization (cf. Hamilton (1994, Section 16.1)): (1) *Exact hypotheses on* $u _ t$: In (14.57) $Y _ t = \beta _ 0 + \beta _ 1 t + u _ t$, assume $𝔼[u _ t] = 0$ (needed so $𝔼[\sum _ {t=1}^n X _ {nt}u _ t] = 0$ and the variance bound controls the uncentered $L^2$ norm, identifying $\beta _ 0$!) and covariance stationarity of $(u _ t) _ {t \in ℤ}$ with absolutely summable autocovariances $\sum _ {\ell=-\infty}^\infty \vert\gamma _ u(\ell)\vert \lt \infty$ (which is already implied by the mixing and moment conditions of `Theorem 14.15`: strict stationarity, $𝔼\vert u _ t\vert^r \lt \infty$ for some $r \gt 2$, and $\sum _ {\ell=1}^\infty \alpha _ u(\ell)^{1 - 2/r} \lt \infty$, by Davydov's inequality `Theorem 14.13`(2)—note that absolute summability $\sum _ {\ell \in ℤ} \vert\gamma _ u(\ell)\vert \lt \infty$ alone already suffices for the $O _ p(1)$ variance bound!). (2) *Bookkeeping repairs in lines 1918–1948*: (i) In (14.57)'s display on p. 493 (line 1918), the dummy summation index $i = 1$ in $\sum _ {i=1}^n u _ t$ and $\sum _ {i=1}^n t u _ t$ should read $t = 1$; (ii) in line 1943, to match the column order of $(n^{-1/2}\sum _ {t=1}^n u _ t,\thinspace n^{-3/2}\sum _ {t=1}^n t u _ t)'$, set $X _ {nt} := (1, t/n)' \in ℝ^2$ (the text writes $(t/n, 1)$, swapping the two coordinates); (iii) in line 1948, for $1 \le t, j \le n$, $\Vert X _ {nt}\Vert _ 2 = \sqrt{1 + (t/n)^2} \le \sqrt{2}$, so the Frobenius/spectral norm of the outer product satisfies $\Vert X _ {nt}X _ {nj}'\Vert = \Vert X _ {nt}\Vert _ 2 \Vert X _ {nj}\Vert _ 2 \le \sqrt{2}\cdot\sqrt{2} = 2$ (rather than $\sqrt{2}$!), giving the rigorous bound $\big\Vert\mathop{\mathrm{var}}\nolimits\big[n^{-1/2}\sum _ {t=1}^n X _ {nt}u _ t\big]\big\Vert \le \frac{1}{n}\sum _ {t=1}^n \sum _ {j=1}^n 2\vert\gamma _ u(t - j)\vert \le 2\sum _ {\ell=-\infty}^\infty \vert\gamma _ u(\ell)\vert \lt \infty$, which proves $n^{-1/2}\sum _ {t=1}^n X _ {nt}u _ t = O _ p(1)$ by Chebyshev's inequality! (3) *Invertibility of the limit design matrix and detrending consistency*: By `Theorem 14.36` ($r = 1, 2$),

$$
    𝑴 _ n := \begin{pmatrix} 1 & n^{-2}\sum _ {t=1}^n t \cr n^{-2}\sum _ {t=1}^n t & n^{-3}\sum _ {t=1}^n t^2 \end{pmatrix} \to 𝑴 := \begin{pmatrix} 1 & 1/2 \cr 1/2 & 1/3 \end{pmatrix} ,
$$

which has $\det(𝑴) = \frac{1}{3} - \frac{1}{4} = \frac{1}{12} \gt 0$ and explicit inverse

$$
    𝑴^{-1} = \begin{pmatrix} 4 & -6 \cr -6 & 12 \end{pmatrix}
$$

(for $n \ge 2$, $\det(𝑴 _ n) = \frac{n^2 - 1}{12 n^2} \gt 0$ is also strictly positive in every finite sample!). Hence $\sqrt{n}𝑫 _ n(\widehat{\beta} - \beta) = 𝑴 _ n^{-1}\big(n^{-1/2}\sum _ {t=1}^n X _ {nt}u _ t\big) = O _ p(1)$ (and under `Theorem 14.15` / functional CLT in Chapter 16, converges in distribution to

$$
    \mathrm{N}\big(0, \Omega _ u \begin{pmatrix} 4 & -6 \cr -6 & 12 \end{pmatrix}\big)
$$

), implying $\widehat{\beta} _ 0 - \beta _ 0 = O _ p(n^{-1/2})$, $\widehat{\beta} _ 1 - \beta _ 1 = O _ p(n^{-3/2})$, and uniform residual consistency $\max _ {1 \le t \le n} \vert\widehat{u} _ t - u _ t\vert \le \vert\widehat{\beta} _ 0 - \beta _ 0\vert + n\vert\widehat{\beta} _ 1 - \beta _ 1\vert = O _ p(n^{-1/2}) \xrightarrow{p} 0$!

**Note.** Derived directly in Section 14.42 using diagonal rate-scaling matrix D_n = diag(1, n), Theorem 14.36, and the mixing covariance bound. Section 14.42 Time Trends. Source passage: Ch_14/Ch_14.md, lines 1954-1960; proof lines 1876-1883, 1889-1952; manuscript p. 492-493.

**Note (references).** (1) Hamilton, James D. (1994) *Time Series Analysis*, Princeton University Press. · [DOI 10.1515/9780691218632](https://doi.org/10.1515/9780691218632)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/TrendRegression.lean#L146-L260)

---

### Definition (14.44 Granger causality)

**Depends on:** Definition (14.9 information set and conditional expectation), Definition (14.14 linear projection onto infinite past history), Definition (14.41 static distributed lag and AR-DL models)

**Statement.**
In the AR-DL model (14.60) the unemployment rate has no predictive impact on the inflation rate under the coefficient restriction $\beta _ {1}=\cdots=\beta _ {q}=0$. This restriction is called **Granger non-causality**. When the coefficients are non-zero we say that the unemployment rate "Granger causes" the inflation rate. This definition of causality was developed by Granger (1969) and Sims (1972).

The reason why we call this "Granger causality" rather than "causality" is because this is not a structural definition. An alternative label is "predictive causality".

To be precise, assume that we have two series $\left(Y _ {t}, Z _ {t}\right)$. Consider the projection of $Y _ {t}$ onto the lagged history of both series

$$
    \begin{aligned}
    Y _ {t} & =𝒫 _ {t-1}\left(Y _ {t}\right)+e _ {t} \cr
    & =\alpha _ {0}+\sum _ {j=1}^{\infty} \alpha _ {j} Y _ {t-j}+\sum _ {j=1}^{\infty} \beta _ {j} Z _ {t-j}+e _ {t} .
    \end{aligned}
$$

We say that $Z _ {t}$ does not Granger-cause $Y _ {t}$ if $\beta _ {j}=0$ for all $j$. If $\beta _ {j} \neq 0$ for some $j$ then we say that $Z _ {t}$ Granger-causes $Y _ {t}$.

It is important that the definition includes the projection on the past history of $Y _ {t}$. Granger causality means that $Z _ {t}$ helps to predict $Y _ {t}$ even after the past history of $Y _ {t}$ has been accounted for.

The definition can alternatively be written in terms of conditional expectations rather than projections. We can say that $Z _ {t}$ does not Granger-cause $Y _ {t}$ if

$$
    𝔼\left[Y _ {t} \mid Y _ {t-1}, Y _ {t-2} \ldots ; Z _ {t-1}, Z _ {t-2}, \ldots\right]=𝔼\left[Y _ {t} \mid Y _ {t-1}, Y _ {t-2}, \ldots\right] .
$$

**Referenced equations:**

$$
    \Delta \pi _ {t}=\alpha _ {0}+\alpha _ {1} \Delta \pi _ {t-1}+\cdots+\alpha _ {p} \Delta \pi _ {t-p}+\beta _ {1} U _ {t-1}+\cdots+\beta _ {q} U _ {t-q}+e _ {t} . \qquad (14.60)
$$

**Note (addendum).** Mathematical completion: Distinguish two non-equivalent mathematical formulations of Granger non-causality in Lean 4 (`Causalean`; Granger (1969), Chamberlain (1982), Florens and Mouchart (1982), Lütkepohl (2005, Section 2.3.1)): (1) *Conditional-mean (or distributional) Granger non-causality*: $X$ does not Granger-cause $Y$ in mean relative to $ℱ _ {t-1} = \sigma(Y _ {t-s}, X _ {t-s}, Z _ {t-s} : s \ge 1)$ iff $𝔼[Y _ t \mid ℱ _ {t-1}] = 𝔼[Y _ t \mid \sigma(Y _ {t-s}, Z _ {t-s} : s \ge 1)]$ $ℙ$-a.s. (requiring $𝔼\vert Y _ t\vert \lt \infty$). (2) *Linear-projection Granger non-causality* (tested by (14.61)): under covariance stationarity ($𝔼[Y _ t^2] + 𝔼\Vert X _ t\Vert^2 + 𝔼\Vert Z _ t\Vert^2 \lt \infty$), $X$ fails to linearly Granger-cause $Y$ iff $𝒫[Y _ t \mid 1, Y _ {t-s}, X _ {t-s}, Z _ {t-s} : s \ge 1] = 𝒫[Y _ t \mid 1, Y _ {t-s}, Z _ {t-s} : s \ge 1]$ in $L^2$; when the true linear projection has finite lag order $(p, q, r)$, this is equivalent to $\beta _ 1 = \cdots = \beta _ q = 𝟎$ in (14.61). Note that 1-step-ahead and all-horizon ($h \ge 1$) linear Granger non-causality are equivalent in bivariate $(Y _ t, X _ t)$ systems (`Theorem 15.6` / Lütkepohl (2005, Proposition 2.3)), whereas in trivariate systems $(Y _ t, X _ t, Z _ t)$, $X$ can fail to Granger-cause $Y$ 1-step ahead ($\beta _ 1 = \cdots = \beta _ q = 0$) yet Granger-cause $Y$ at horizon $h = 2$ via an indirect path $X _ {t-1} \to Z _ t \to Y _ {t+1}$!

**Note.** Section 14.44 Granger Causality. Source passage: Ch_14/Ch_14.md, lines 2037-2058; manuscript p. 494-496.

**Note (references).** (1) Chamberlain, Gary (1982): “The general equivalence of Granger and Sims causality,” *Econometrica*, 50, 569-581. · [DOI 10.2307/1912601](https://doi.org/10.2307/1912601) (2) Florens, Jean-Pierre and Michel Mouchart (1982): “A note on noncausality,” *Econometrica*, 50, 583-591. · [DOI 10.2307/1912602](https://doi.org/10.2307/1912602) (3) Granger, Clive W. J. (1969): “Investigating causal relations by econometric models and cross-spectral methods,” *Econometrica*, 37, 424-438. · [DOI 10.2307/1912791](https://doi.org/10.2307/1912791) (4) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1) (5) Sims, Christopher A. (1972): “Money, income and causality,” *American Economic Review*, 62, 540-552. · [JSTOR: 1806097](https://www.jstor.org/stable/1806097)

---

### Procedure (14.44 Wald or F test for Granger causality)

**Depends on:** Definition (14.41 static distributed lag and AR-DL models), Definition (14.44 Granger causality)

**Statement.**
Granger causality can be tested in AR-DL models using a standard Wald or F test. In the context of model (14.60) we report the F statistic for $\beta _ {1}=\cdots=\beta _ {q}=0$. The test rejects the hypothesis (and thus finds evidence of Granger causality) if the statistic is larger than the critical value (if the p-value is small) and fails to reject the hypothesis (and thus finds no evidence of causality) if the statistic is smaller than the critical value.

**Referenced equations:**

$$
    \Delta \pi _ {t}=\alpha _ {0}+\alpha _ {1} \Delta \pi _ {t-1}+\cdots+\alpha _ {p} \Delta \pi _ {t-p}+\beta _ {1} U _ {t-1}+\cdots+\beta _ {q} U _ {t-q}+e _ {t} . \qquad (14.60)
$$

**Note (addendum).** Mathematical completion: Let $d _ X := \dim(X _ t) \ge 1$, so testing $ℍ _ 0 : \beta _ 1 = \cdots = \beta _ q = 𝟎$ imposes $m := q d _ X$ linear restrictions $𝑹\theta = 𝟎$ on the full $\mathop{\text{AR-DL}}\nolimits$ parameter vector $\theta$. Asymptotic validity of $W = n(𝑹\widehat{\theta})'(𝑹\widehat{𝑽}𝑹')^{-1}(𝑹\widehat{\theta}) \xrightarrow{d} \chi _ m^2$ (and $F = W/m \xrightarrow{d} \chi _ m^2/m$) requires: (i) joint strict stationarity and ergodicity of $(Y _ t, X _ t', Z _ t')'$ with nonsingular full regressor second-moment matrix $𝑸 \gt 0$ (which excludes unit-root $I(1)$ regressors—if $X _ t$ is $I(1)$ and cointegrated or non-stationary, standard Wald Granger tests have non-standard limiting distributions unless lag-augmented as in Sims, Stock, and Watson (1990) or Toda and Yamamoto (1995)!), and (ii) either MDS errors $𝔼[e _ t \mid ℱ _ {t-1}] = 0$ with finite fourth moments and $𝑹𝑸^{-1}\Sigma 𝑸^{-1}𝑹' \gt 0$ when using heteroskedasticity-robust $\widehat{𝑽}$ (`Theorem 14.35`, `Theorem 14.33`), OR mixing and $r \gt 8$ moment conditions with $M \to \infty, M^2/n \to 0$ and $𝑹𝑸^{-1}\Omega 𝑸^{-1}𝑹' \gt 0$ when using Newey-West HAC $\widehat{𝑽} _ {\mathrm{nw}}$ (`Theorem 14.34`) under finite-lag projection truncation.

**Note.** Section 14.44 Granger Causality. Source passage: Ch_14/Ch_14.md, lines 2060-2060; manuscript p. 496.

**Note (references).** (1) Sims, C. A., Stock, J. H., and Watson, M. W. (1990), "Inference in Linear Time Series Models with Some Unit Roots", Econometrica 58(1), 113-144. · [DOI 10.2307/2938337](https://doi.org/10.2307/2938337) (2) Toda, Hiro Y. and Taku Yamamoto (1995): “Statistical inference in vector autoregressions with possibly integrated processes,” *Journal of Econometrics*, 66, 225-250. · [DOI 10.1016/0304-4076(94)01616-8](https://doi.org/10.1016/0304-4076%2894%2901616-8)

---

### Procedure (14.45 test for serial correlation in AR-DL models)

**Depends on:** Definition 14.7, Definition (14.41 static distributed lag and AR-DL models)

**Statement.**
Consider the problem of testing for omitted serial correlation in an AR-DL model such as

$$
    Y _ {t}=\alpha _ {0}+\alpha _ {1} Y _ {t-1}+\cdots+\alpha _ {p} Y _ {t-p}+\beta _ {1} Z _ {t-1}+\cdots+\beta _ {q} Z _ {t-q}+u _ {t} . \qquad (14.61)
$$

The null hypothesis is that $u _ {t}$ is serially uncorrelated and the alternative hypothesis is that it is serially correlated. We can model the latter as a mean-zero autoregressive process

$$
    u _ {t}=\theta _ {1} u _ {t-1}+\cdots+\theta _ {r} u _ {t-r}+e _ {t} . \qquad (14.62)
$$

The hypothesis is

$$
    \begin{aligned}
    & ℍ _ {0}: \theta _ {1}=\cdots=\theta _ {r}=0 \cr
    & ℍ _ {1}: \theta _ {j} \neq 0 \text { for some } j \geq 1 .
    \end{aligned}
$$

Thus we can implement a test of $ℍ _ {0}$ against $ℍ _ {1}$ by estimating an AR-DL model with $p+r$ and $q+r$ lags, and testing the exclusion of the final $r$ lags of $Y _ {t}$ and $Z _ {t}$. This test has a conventional asymptotic distribution so is simple to implement.

**Proof.**
The second approach is to combine equations (14.61)-(14.62) into a single model and execute the test as a restriction within this model. One way to make this combination is by using lag operator notation. Write (14.61)-(14.62) as

$$
    \begin{aligned}
    & \alpha(\mathrm{L}) Y _ {t}=\alpha _ {0}+\beta(\mathrm{L}) Z _ {t-1}+u _ {t} \cr
    & \theta(\mathrm{\nobreakspace L}) u _ {t}=e _ {t}
    \end{aligned}
$$

Applying the operator $\theta(\mathrm{L})$ to the first equation we obtain

$$
    \theta(\mathrm{L}) \alpha(\mathrm{L}) Y _ {t}=\theta(\mathrm{L}) \alpha _ {0}+\theta(\mathrm{L}) \beta(\mathrm{L}) Z _ {t-1}+\theta(\mathrm{L}) u _ {t}
$$

or

$$
    \alpha^{\ast}(\mathrm{\nobreakspace L}) Y _ {t}=\alpha _ {0}^{\ast}+\beta^{\ast}(\mathrm{\nobreakspace L}) Z _ {t-1}+e _ {t}
$$

where $\alpha^{\ast}(\mathrm{\nobreakspace L})$ is a $p+r$ order polynomial and $\beta^{\ast}(\mathrm{\nobreakspace L})$ is a $q+r$ order polynomial. The restriction $ℍ _ {0}$ is that these are $p$ and $q$ order polynomials.

**Note (addendum).** Mathematical completion: This auxiliary regression is a heteroskedasticity-robust version of the Breusch (1978) and Godfrey (1978) score / Lagrange-multiplier test (for robust regression-based versions see Wooldridge (1991) and Godfrey (1996)). Under $ℍ _ 0 : 𝔼[e _ t \mid ℱ _ {t-1}] = 0$ (where $ℱ _ {t-1}$ contains $X _ t = (1, Y _ {t-1}, \dots, Y _ {t-p}, Z _ {t-1}', \dots)$ and $e _ {t-1}, \dots$), write the OLS residual as $\widehat{e} _ t = e _ t - X _ t'(\widehat{\beta} - \beta)$. Expanding the auxiliary regression of $Y _ t$ on $(X _ t', \widehat{e} _ {t-1}, \dots, \widehat{e} _ {t-m})'$ (equivalently regressing $\widehat{e} _ t$ on $(X _ t', \widehat{e} _ {t-1}, \dots, \widehat{e} _ {t-m})'$ since $\widehat{e} _ t = Y _ t - X _ t'\widehat{\beta}$ differs only by shifting the $X _ t$-coefficient by $\widehat{\beta}$ without changing $\widehat{\gamma} = (\widehat{\gamma} _ 1, \dots, \widehat{\gamma} _ m)'$ or the residuals!), because $\sqrt{n}(\widehat{\beta} - \beta) = O _ p(1)$ and $(X _ t, e _ {t-1}, \dots, e _ {t-m})$ is stationary and ergodic with finite fourth moments, replacing $\widehat{e} _ {t-j}$ by $e _ {t-j}$ in the regressor matrix is $O _ p(n^{-1/2})$-negligible in the partitioned Gram matrix EXCEPT in the numerator $\frac{1}{\sqrt{n}}\sum _ t \widehat{e} _ {t-j}\widehat{e} _ t = \frac{1}{\sqrt{n}}\sum _ t e _ {t-j}e _ t - \big(\frac{1}{n}\sum _ t e _ {t-j}X _ t'\big)\sqrt{n}(\widehat{\beta} - \beta) + o _ p(1)$, where $𝔼[e _ {t-j}X _ t'] \ne 𝟎$ whenever $X _ t$ includes lagged dependent variables $Y _ {t-1}, \dots, Y _ {t-p}$ ($\mathop{\mathrm{cov}}\nolimits(e _ {t-1}, Y _ {t-1}) = \sigma^2 \ne 0$)! Including $X _ t$ in the auxiliary regression projects out $\frac{1}{n}\sum _ t \widehat{e} _ {t-j}X _ t'$ via FWL (`Theorem 3.4`) and makes the heteroskedasticity-robust Wald statistic for $\gamma _ 1 = \cdots = \gamma _ m = 0$ asymptotically $\chi _ m^2$ under conditional heteroskedasticity (`Theorem 14.35`, `Theorem 14.33`), provided $\mathop{\mathrm{var}}\nolimits _ {\mathrm{asym}}\big(n^{-1/2}\sum _ t (e _ {t,1:m} - \boldsymbol{\Pi}X _ t)e _ t\big) \gt 0$.

**Note.** Derived in Section 14.45 by applying the error lag polynomial theta(L) to the AR-DL equation (14.61) to obtain an AR-DL(p+r, q+r) specification. Section 14.45 Testing for Serial Correlation in Regression Models. Source passage: Ch_14/Ch_14.md, lines 2078-2097, 2123-2123; proof lines 2101-2122; manuscript p. 497.

**Note (references).** (1) Breusch, Trevor S. (1978): “Testing for autocorrelation in dynamic linear models,” *Australian Economic Papers*, 17, 334-355. · [DOI 10.1111/j.1467-8454.1978.tb00635.x](https://doi.org/10.1111/j.1467-8454.1978.tb00635.x) (2) Godfrey, Leslie G. (1978): “Testing for higher order serial correlation in regression equations when the regressors include lagged dependent variables,” *Econometrica*, 46, 1303-1310. · [DOI 10.2307/1913830](https://doi.org/10.2307/1913830) (3) Godfrey, Leslie G. (1996): “Misspecification tests and their uses in econometrics,” *Journal of Statistical Planning and Inference*, 49, 241-260. · [DOI 10.1016/0378-3758(95)00039-9](https://doi.org/10.1016/0378-3758%2895%2900039-9) (4) Wooldridge, Jeffrey M. (1991): “On the application of robust, regression-based diagnostics to models of conditional means and conditional variances,” *Journal of Econometrics*, 47, 5-46. · [DOI 10.1016/0304-4076(91)90076-P](https://doi.org/10.1016/0304-4076%2891%2990076-P)

---

### Procedure (14.46 recursive bootstrap)

**Depends on:** Definition (14.25 AR(p) process and companion matrix), Definition (14.30 least squares estimator of AR(p) model)

**Statement.**
**Recursive Bootstrap**

1. Estimate a complete model such as an AR(p) producing coefficient estimates $\widehat{\alpha}$ and residuals $\widehat{e} _ {t}$.
2. Fix the initial condition $\left(Y _ {-p+1}, Y _ {-p+2}, \ldots, Y _ {0}\right)$.
3. Simulate i.i.d. draws $e _ {t}^{\ast}$ from the empirical distribution of the residuals $\left\lbrace\widehat{e} _ {1}, \ldots, \widehat{e} _ {n}\right\rbrace$.
4. Create the bootstrap series $Y _ {t}^{\ast}$ by the recursive formula

$$
    Y _ {t}^{\ast}=\widehat{\alpha} _ {0}+\widehat{\alpha} _ {1} Y _ {t-1}^{\ast}+\widehat{\alpha} _ {2} Y _ {t-2}^{\ast}+\cdots+\widehat{\alpha} _ {p} Y _ {t-p}^{\ast}+e _ {t}^{\ast} .
$$

This construction creates bootstrap samples $Y _ {t}^{\ast}$ with the stochastic properties of the estimated AR(p) model including the auxiliary assumption that the errors are i.i.d. This method can work well if the true process is an AR(p). One flaw is that it imposes homoskedasticity on the errors $e _ {t}^{\ast}$ which may be different than the properties of the actual $e _ {t}$. Another limitation is that it is inappropriate for AR-DL models unless the conditioning variables are strictly exogenous.

There are alternative versions of this basic method. First, instead of fixing the initial conditions at the sample values a random block can be drawn from the sample. The difference is that this produces an unconditional distribution rather than a conditional one. Second, instead of drawing the errors from the residuals a parametric (typically normal) distribution can be used. This can improve precision when sample sizes are small but otherwise is not recommended.

**Note (addendum).** Mathematical completion: Two mathematical conditions govern first-order asymptotic validity ($\sup _ x \vert ℙ^\ast(\sqrt{n}(\widehat{\alpha}^\ast - \widehat{\alpha}) \le x) - ℙ(\sqrt{n}(\widehat{\alpha} - \alpha) \le x)\vert \xrightarrow{p} 0$) of the recursive $\mathop{\mathrm{AR}}\nolimits(p)$ bootstrap (Bose (1988), Kreiss and Franke (1992), Gonçalves and Kilian (2004, Theorem 2.1)): (1) *Residual recentering*: When the $\mathop{\mathrm{AR}}\nolimits(p)$ regression includes an intercept $\alpha _ 0$, OLS normal equations enforce $\sum _ {t=p+1}^n \widehat{e} _ t = 0$ automatically so $𝔼^\ast[e _ t^\ast] = 0$; if NO intercept is estimated, one MUST recenter $\widetilde{e} _ t := \widehat{e} _ t - \frac{1}{n-p}\sum _ {s=p+1}^n \widehat{e} _ s$ before i.i.d. resampling so $𝔼^\ast[e _ t^\ast] = 0$, and causal stability requires $\widehat{\alpha}$ to have roots strictly outside the unit circle (guaranteed w.p.a. 1 when causal $\alpha$ has roots outside $\vert z\vert \le 1$, `Theorem 14.29`; note recursive bootstrap fails at/near a unit root $\alpha _ 1 = 1$, Basawa, Mallik, McCormick, Reeves, and Taylor (1991)!). (2) *Failure under conditional heteroskedasticity*: Because $e _ t^\ast$ is drawn i.i.d. from the empirical distribution of residuals independently of $X _ t^\ast = (1, Y _ {t-1}^\ast, \dots, Y _ {t-p}^\ast)'$, conditional on the data $𝔼^\ast[X _ t^\ast X _ t^{\ast\prime} e _ t^{\ast2}] = \widehat{\sigma}^2 𝔼^\ast[X _ t^\ast X _ t^{\ast\prime}] \xrightarrow{p} \sigma^2 𝑸$. Under conditional heteroskedasticity (e.g. ARCH/GARCH errors), the true meat matrix is $\Sigma = 𝔼[X _ t X _ t' e _ t^2] \ne \sigma^2𝑸$ (`Theorem 14.30`), so the unstudentized (and homoskedastic-studentized) recursive i.i.d. bootstrap converges to $\mathrm{N}(0, 𝑸^{-1}\sigma^2) \ne \mathrm{N}(0, 𝑸^{-1}\Sigma 𝑸^{-1})$ and is **inconsistent** (Gonçalves and Kilian (2004, Theorem 2.1); replacing i.i.d. resampling with recursive *wild* shocks $e _ t^\ast = \widehat{e} _ t \xi _ t^\ast$ restores consistency!).

**Note.** Section 14.46 Bootstrap for Time Series. Source passage: Ch_14/Ch_14.md, lines 2135-2147; manuscript p. 497-498.

**Note (references).** (1) Basawa, I. V., A. K. Mallik, W. P. McCormick, J. H. Reeves, and R. L. Taylor (1991): “Bootstrapping unstable first-order autoregressive processes,” *The Annals of Statistics*, 19, 1098-1101. · [DOI 10.1214/aos/1176348142](https://doi.org/10.1214/aos/1176348142) (2) Bose, Arup (1988): “Edgeworth correction by bootstrap in autoregressions,” *The Annals of Statistics*, 16, 1709-1722. · [DOI 10.1214/aos/1176351063](https://doi.org/10.1214/aos/1176351063) (3) Gonçalves, Sílvia and Lutz Kilian (2004): “Bootstrapping autoregressions with conditional heteroskedasticity of unknown form,” *Journal of Econometrics*, 123, 89-120. · [DOI 10.1016/j.jeconom.2003.10.030](https://doi.org/10.1016/j.jeconom.2003.10.030) (4) Kreiss, Jens-Peter and Jürgen Franke (1992): “Bootstrapping stationary autoregressive moving-average models,” *Journal of Time Series Analysis*, 13, 297-317. · [DOI 10.1111/j.1467-9892.1992.tb00109.x](https://doi.org/10.1111/j.1467-9892.1992.tb00109.x)

---

### Procedure (14.46 pairwise bootstrap)

**Depends on:** Definition (14.30 least squares estimator of AR(p) model), Definition (14.40 linear time series regression model and OLS estimator)

**Statement.**
**Pairwise Bootstrap**

1. Write the sample as $\left\lbrace Y _ {t}, X _ {t}\right\rbrace$ where $X _ {t}=\left(Y _ {t-1}, \ldots, Y _ {t-p}\right)^{\prime}$ contains the lagged values used in estimation.
2. Apply the traditional nonparametric bootstrap which samples pairs $\left(Y _ {t}^{\ast}, X _ {t}^{\ast}\right)$ i.i.d. from $\left\lbrace Y _ {t}, X _ {t}\right\rbrace$ with replacement to create the bootstrap sample.
3. Create the bootstrap estimates on this bootstrap sample, e.g. regress $Y _ {t}^{\ast}$ on $X _ {t}^{\ast}$.

This construction is essentially the traditional nonparametric bootstrap but applied to the paired sample $\left\lbrace Y _ {t}, X _ {t}\right\rbrace$. It does not mimic the time series correlations across observations. However, it does produce bootstrap statistics with the correct first-order asymptotic distribution under MDS errors. This method may be useful when we are interested in the distribution of nonlinear functions of the coefficient estimates and therefore desire an improvement on the Delta Method approximation.

**Note (addendum).** Mathematical completion: Resampling full tuples $(Y _ i^\ast, X _ i^\ast)$ i.i.d. uniformly from $\lbrace(Y _ t, X _ t) : 1 \le t \le n\rbrace$ makes $(Y _ i^\ast, X _ i^\ast)$ conditionally i.i.d. given the sample with exact bootstrap projection parameter $𝔼^\ast[X _ i^\ast X _ i^{\ast\prime}]^{-1}𝔼^\ast[X _ i^\ast Y _ i^\ast] = \widehat{\beta}$! Setting $\widehat{e} _ i^\ast := Y _ i^\ast - X _ i^{\ast\prime}\widehat{\beta}$ (which equals the resampled OLS residual from the corresponding index $t$), conditional on the data $𝔼^\ast[X _ i^\ast \widehat{e} _ i^\ast] = \frac{1}{n}\sum _ {t=1}^n X _ t \widehat{e} _ t = 0$ and $𝔼^\ast[X _ i^\ast X _ i^{\ast\prime}\widehat{e} _ i^{\ast2}] = \frac{1}{n}\sum _ {t=1}^n X _ t X _ t' \widehat{e} _ t^2 = \widehat{\Sigma}$. Under the MDS + fourth-moment assumptions of `Theorem 14.30` / `Theorem 14.35` ($𝔼[e _ t \mid ℱ _ {t-1}] = 0$, $𝔼\vert Y _ t\vert^4 + 𝔼\Vert X _ t\Vert^4 \lt \infty$, $𝑸 \gt 0$), checking the row-wise i.i.d. multivariate Lindeberg condition conditional on the sample (`Theorem 6.4`) shows $\sqrt{n}(\widehat{\beta}^\ast - \widehat{\beta}) \xrightarrow{d^\ast} \mathrm{N}(0, 𝑸^{-1}\Sigma 𝑸^{-1})$ in probability (Freedman (1984), Gonçalves and Kilian (2004, Theorem 3.1)), so the pairwise bootstrap IS first-order valid under conditional heteroskedasticity (including ARCH/GARCH!), whereas if $e _ t$ is serially correlated ($\Omega \ne \Sigma$), i.i.d. tuple resampling destroys cross-period covariances $\Gamma _ u(\ell)$ (${\ell \ne 0}$) and is inconsistent.

**Note.** Section 14.46 Bootstrap for Time Series. Source passage: Ch_14/Ch_14.md, lines 2149-2155; manuscript p. 498.

**Note (references).** (1) Freedman, David A. (1984): “On bootstrapping two-stage least-squares estimates in stationary linear models,” *The Annals of Statistics*, 12, 827-842. · [DOI 10.1214/aos/1176346705](https://doi.org/10.1214/aos/1176346705) (2) Gonçalves, Sílvia and Lutz Kilian (2004): “Bootstrapping autoregressions with conditional heteroskedasticity of unknown form,” *Journal of Econometrics*, 123, 89-120. · [DOI 10.1016/j.jeconom.2003.10.030](https://doi.org/10.1016/j.jeconom.2003.10.030)

---

### Procedure (14.46 fixed design residual bootstrap)

**Depends on:** Definition (14.30 least squares estimator of AR(p) model), Definition (14.40 linear time series regression model and OLS estimator)

**Statement.**
**Fixed Design Residual Bootstrap**

1. Write the sample as $\left\lbrace Y _ {t}, X _ {t}, \widehat{e} _ {t}\right\rbrace$ where $X _ {t}=\left(Y _ {t-1}, \ldots, Y _ {t-p}\right)^{\prime}$ contains the lagged values used in estimation and $\widehat{e} _ {t}$ are the residuals.
2. Fix the regressors $X _ {t}$ at their sample values.
3. Simulate i.i.d. draws $e _ {t}^{\ast}$ from the empirical distribution of the residuals $\left\lbrace\widehat{e} _ {1}, \ldots, \widehat{e} _ {n}\right\rbrace$.
4. Set $Y _ {t}^{\ast}=X _ {t}^{\prime} \widehat{\beta}+e _ {t}^{\ast}$.

This construction is similar to the pairwise bootstrap but imposes an i.i.d. error. It is therefore only valid when the errors are i.i.d. (and thus excludes heteroskedasticity).

**Note (printed slip).** Step 1 defines $X _ {t}=(Y _ {t-1},\ldots,Y _ {t-p})^{\prime}$ without an intercept while Step 4 writes $Y _ {t}^{\ast}=X _ {t}^{\prime}\widehat{\beta}+e _ {t}^{\ast}$ using $\widehat{\beta}$ for the estimated regression coefficient vector (include ${1}$ in $X _ {t}$ if an intercept was estimated).

**Note (addendum).** Mathematical completion: Holding $X _ 1, \dots, X _ n$ fixed at their realized sample paths (note that in autoregressions $X _ t = (1, Y _ {t-1}, \dots, Y _ {t-p})'$ is NOT updated recursively from $Y _ {t-1}^\ast$, treating dynamic lags as static fixed regressors) and drawing $e _ t^\ast$ i.i.d. from centered residuals $\widetilde{e} _ t = \widehat{e} _ t - \bar{\widehat{e}}$ gives exact conditional mean $𝔼^\ast[\widehat{\beta}^\ast \mid \text{data}] = \widehat{\beta}$ and conditional covariance $\mathop{\mathrm{var}}\nolimits^\ast[\sqrt{n}(\widehat{\beta}^\ast - \widehat{\beta}) \mid \text{data}] = \widehat{𝑸}^{-1}\big(\frac{1}{n}\sum _ {s=1}^n \widetilde{e} _ s^2\big) \xrightarrow{p} 𝑸^{-1}\sigma^2$. Consequently, first-order asymptotic validity holds ONLY when $(X _ t e _ t)$ is a conditionally homoskedastic MDS ($\Sigma = \sigma^2𝑸$, `Theorem 14.31`); under conditional heteroskedasticity ($\Sigma \ne \sigma^2𝑸$, e.g. ARCH/GARCH) or serial correlation in $e _ t$, the fixed-design i.i.d. residual bootstrap converges to the wrong covariance matrix $𝑸^{-1}\sigma^2$ and is inconsistent (Gonçalves and Kilian (2004, Section 3)).

**Note.** Section 14.46 Bootstrap for Time Series. Source passage: Ch_14/Ch_14.md, lines 2157-2164; manuscript p. 498.

**Note (references).** (1) Gonçalves, Sílvia and Lutz Kilian (2004): “Bootstrapping autoregressions with conditional heteroskedasticity of unknown form,” *Journal of Econometrics*, 123, 89-120. · [DOI 10.1016/j.jeconom.2003.10.030](https://doi.org/10.1016/j.jeconom.2003.10.030)

---

### Procedure (14.46 fixed design wild bootstrap)

**Depends on:** Definition (14.30 least squares estimator of AR(p) model), Definition (14.40 linear time series regression model and OLS estimator)

**Statement.**
**Fixed Design Wild Bootstrap**

1. Write the sample as $\left\lbrace Y _ {t}, X _ {t}, \widehat{e} _ {t}\right\rbrace$ where $X _ {t}=\left(Y _ {t-1}, \ldots, Y _ {t-p}\right)^{\prime}$ contains the lagged values used in estimation and $\widehat{e} _ {t}$ are the residuals.
2. Fix the regressors $X _ {t}$ and residuals $\widehat{e} _ {t}$ at their sample values.
3. Simulate i.i.d. auxiliary random variables $\xi _ {t}^{\ast}$ with mean zero and variance one. See Section 10.29 for a discussion of choices.
4. Set $e _ {t}^{\ast}=\xi _ {t}^{\ast} \widehat{e} _ {t}$ and $Y _ {t}^{\ast}=X _ {t}^{\prime} \widehat{\beta}+e _ {t}^{\ast}$.

This construction is similar to the pairwise and fixed design bootstrap combined with the wild bootstrap. This imposes the conditional mean assumption on the error but allows heteroskedasticity.

**Note (printed slip).** Step 1 defines $X _ {t}=(Y _ {t-1},\ldots,Y _ {t-p})^{\prime}$ without an intercept while Step 4 writes $Y _ {t}^{\ast}=X _ {t}^{\prime}\widehat{\beta}+e _ {t}^{\ast}$ using $\widehat{\beta}$ for the estimated regression coefficient vector (include ${1}$ in $X _ {t}$ if an intercept was estimated).

**Note (addendum).** Mathematical completion: Given external i.i.d. multipliers $\xi _ t^\ast$ independent of the data with $𝔼^\ast[\xi _ t^\ast] = 0$, $𝔼^\ast[\xi _ t^{\ast2}] = 1$, and $𝔼^\ast\vert\xi _ t^\ast\vert^{2+\delta} \lt \infty$ (such as Rademacher $ℙ^\ast(\xi _ t^\ast = \pm 1) = 1/2$, Mammen's two-point law, or $\mathrm{N}(0, 1){}$), setting $Y _ t^\ast = X _ t'\widehat{\beta} + \widehat{e} _ t \xi _ t^\ast$ yields $\sqrt{n}(\widehat{\beta}^\ast - \widehat{\beta}) = \widehat{𝑸}^{-1}\big(\frac{1}{\sqrt{n}}\sum _ {t=1}^n X _ t \widehat{e} _ t \xi _ t^\ast\big)$. Conditional on the sample $(Y _ 1, X _ 1), \dots, (Y _ n, X _ n)$, the summands $w _ {nt}^\ast := n^{-1/2}X _ t \widehat{e} _ t \xi _ t^\ast$ are **mutually independent** with $𝔼^\ast[w _ {nt}^\ast] = 0$ and exact conditional covariance $\sum _ {t=1}^n 𝔼^\ast[w _ {nt}^\ast w _ {nt}^{\ast\prime}] = \frac{1}{n}\sum _ {t=1}^n X _ t X _ t'\widehat{e} _ t^2 = \widehat{\Sigma}$! Under `Theorem 14.30` / `Theorem 14.35` ($𝔼[e _ t \mid ℱ _ {t-1}] = 0$, $𝔼\vert Y _ t\vert^4 + 𝔼\Vert X _ t\Vert^4 \lt \infty$, $𝑸 \gt 0$, ${\Sigma \gt 0}$), $\widehat{\Sigma} \xrightarrow{p} \Sigma$ (`Theorem 14.33`) and $\frac{1}{n^2}\sum _ {t=1}^n \Vert X _ t\Vert^4 \widehat{e} _ t^4 = O _ p(n^{-1}) \xrightarrow{p} 0$ (since $\max _ {1 \le t \le n} \Vert X _ t\Vert^2 \widehat{e} _ t^2 / n \xrightarrow{p} 0$ by stationarity and $𝔼[\Vert X _ t\Vert^2 e _ t^2] \lt \infty$), verifying the conditional Lindeberg condition (`Theorem 6.4`) and proving $\sqrt{n}(\widehat{\beta}^\ast - \widehat{\beta}) \xrightarrow{d^\ast} \mathrm{N}(0, 𝑸^{-1}\Sigma 𝑸^{-1})$ in probability (Gonçalves and Kilian (2004, Theorem 3.2))! However, because $\xi _ t^\ast$ are independent across $t$, $𝔼^\ast[w _ {nt}^\ast w _ {ns}^{\ast\prime}] = 𝟎$ for $t \ne s$, so the standard wild bootstrap remains inconsistent if $e _ t$ is serially correlated (requiring a dependent/block wild bootstrap, Shao (2010)).

**Note.** Section 14.46 Bootstrap for Time Series. Source passage: Ch_14/Ch_14.md, lines 2166-2173; manuscript p. 498-499.

**Note (references).** (1) Gonçalves, Sílvia and Lutz Kilian (2004): “Bootstrapping autoregressions with conditional heteroskedasticity of unknown form,” *Journal of Econometrics*, 123, 89-120. · [DOI 10.1016/j.jeconom.2003.10.030](https://doi.org/10.1016/j.jeconom.2003.10.030) (2) Shao, Xiaofeng (2010): “The dependent wild bootstrap,” *Journal of the American Statistical Association*, 105, 218-235. · [DOI 10.1198/jasa.2009.tm08744](https://doi.org/10.1198/jasa.2009.tm08744)

---

### Procedure (14.46 block bootstrap)

**Depends on:** Definition (14.30 least squares estimator of AR(p) model), Definition (14.40 linear time series regression model and OLS estimator)

**Statement.**
**Block Bootstrap**

1. Write the sample as $\left\lbrace Y _ {t}, X _ {t}\right\rbrace$ where $X _ {t}=\left(Y _ {t-1}, \ldots, Y _ {t-p}\right)^{\prime}$ contains the lagged values used in estimation.
2. Divide the sample of paired observations $\left\lbrace Y _ {t}, X _ {t}\right\rbrace$ into $n / m$ blocks of length $m$.
3. Resample complete blocks. For each simulated sample draw $n / m$ blocks.
4. Paste the blocks together to create the bootstrap time series $\left\lbrace Y _ {t}^{\ast}, X _ {t}^{\ast}\right\rbrace$.

This construction allows for arbitrary stationary serial correlation, heteroskedasticity, and model-misspecification. One challenge is that the block bootstrap is sensitive to the block length and the way that the data are partitioned into blocks. The method may also work less well in small samples. Notice that the block bootstrap with $m=1$ is equal to the pairwise bootstrap and the latter is the traditional nonparametric bootstrap. Thus the block bootstrap is a natural generalization of the nonparametric bootstrap.

**Note (addendum).** Mathematical completion: Two critical mathematical refinements are required for Lean 4 / asymptotic validity of the non-overlapping block bootstrap (Carlstein (1986)) or moving-block bootstrap (Künsch (1989); see Hall and Horowitz (1996), Andrews (2002), and Lahiri (2003, Chapter 4)): (1) *Block-length rate conditions*: For $\mathop{\mathrm{var}}\nolimits^\ast[\sqrt{n}\bar{u}^\ast] \xrightarrow{p} \Omega = \sum _ {\ell=-\infty}^\infty \Gamma _ u(\ell)$ and conditional CLT validity under strong mixing (`Theorem 14.32` / `Theorem 14.35`), the block length $b = b _ n$ must diverge with $n$ while growing more slowly than $n$: $b _ n \to \infty$ and $b _ n / n \to 0$ (for fixed $b$ such as $b = 10$, within-block covariances truncate at lag $b - 1$ so the bootstrap variance has non-vanishing asymptotic bias $-\sum _ {\vert\ell\vert \ge b} \Gamma _ u(\ell) - \sum _ {\ell=-(b-1)}^{b-1}\frac{\vert\ell\vert}{b}\Gamma _ u(\ell) \ne 0$; minimizing asymptotic MSE of the bootstrap variance estimator yields $b _ n \asymp n^{1/3}$, matching Bartlett's Newey-West rate!). (2) *Recentering and studentization in regression*: In dynamic models ($X _ t$ containing lags $Y _ {t-1}, \dots, Y _ {t-p}$), one must first form tuples $W _ t := (Y _ t, X _ t')'$ *before* blocking (so lag relationships inside $X _ t$ are NOT broken at block boundaries!), and when forming bootstrap $t$/Wald statistics one must center around the *bootstrap population projection* $\widetilde{\beta} _ n := (𝔼^\ast[X _ t^\ast X _ t^{\ast\prime}])^{-1}𝔼^\ast[X _ t^\ast Y _ t^\ast]$ (which coincides with $\widehat{\beta}$ for non-overlapping blocks partitioning $\lbrace1, \dots, n\rbrace$ when $n = k b$, whereas for moving blocks boundary observations receive lower weight so $𝔼^\ast[X _ t^\ast(Y _ t^\ast - X _ t^{\ast\prime}\widehat{\beta})] = O _ p(b/n) \ne 0$, requiring score recentering!) and studentize using the block-aligned HAC/variance estimator of Götze and Künsch (1996) / Lahiri (2003, Section 4.3).

**Note.** Section 14.46 Bootstrap for Time Series. Source passage: Ch_14/Ch_14.md, lines 2175-2182; manuscript p. 499.

**Note (references).** (1) Andrews, Donald W. K. (2002): “Higher-order improvements of a computationally attractive k-step bootstrap for extremum estimators,” *Econometrica*, 70, 119-162. · [DOI 10.1111/1468-0262.00271](https://doi.org/10.1111/1468-0262.00271) (2) Carlstein, Edward (1986): “The use of subseries values for estimating the variance of a general statistic from a stationary sequence,” *The Annals of Statistics*, 14, 1171-1179. · [DOI 10.1214/aos/1176350057](https://doi.org/10.1214/aos/1176350057) (3) Götze, Friedrich and Hans R. Künsch (1996): “Second-order correctness of the blockwise bootstrap for stationary observations,” *The Annals of Statistics*, 24, 1914-1933. · [DOI 10.1214/aos/1069362303](https://doi.org/10.1214/aos/1069362303) (4) Hall, Peter and Joel L. Horowitz (1996): “Bootstrap critical values for tests based on generalized-method-of-moments estimation,” *Econometrica*, 64, 891-916. · [DOI 10.2307/2171849](https://doi.org/10.2307/2171849) (5) Künsch, Hans R. (1989): “The jackknife and the bootstrap for general stationary observations,” *The Annals of Statistics*, 17, 1217-1241. · [DOI 10.1214/aos/1176347265](https://doi.org/10.1214/aos/1176347265) (6) Lahiri, Soumendra N. (2003): *Resampling Methods for Dependent Data*, Springer. · [DOI 10.1007/978-1-4757-3803-2](https://doi.org/10.1007/978-1-4757-3803-2)

---

[Previous part](part_08.md) · End of [`ch14`](../ch14.md)
