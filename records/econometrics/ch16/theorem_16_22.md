[Econometrics: records](../README.md) / [`ch16`](README.md)

### Theorem 16.22

**Depends on:** Theorem 16.4, Theorem 16.6, Theorem 16.7, Theorem 16.18, Definition (16.18 VECM trend specifications), Theorem 16.21, Definition (16.21 VECM rank likelihood ratio trace statistic), Theorem A.1

**Regime.** Correctly specified finite-lag VECM (16.24) satisfying Theorem 16.18 with MDS innovations $e _ t$, under the null hypothesis $ℍ(r): \mathop{\mathrm{rank}}\nolimits(\Pi) = r$.

**Delivers.** Johansen trace test null limit distribution $\mathop{\mathrm{LR}}\nolimits(r) \xrightarrow{d} \mathop{\mathrm{tr}}\nolimits[(\int _ 0^1 dW X')(\int _ 0^1 X X')^{-1}(\int _ 0^1 X dW')]$ in terms of $(m - r)$-dimensional standard Brownian motion $W(r)$ for Trend Models 1-4.

**Statement.**
**Theorem 16.22** Assume that the finite-lag VECM (16.24) is correctly specified, the conditions of Theorem 16.18 hold, and the errors $e _ {t}$ are a MDS. Under the hypothesis that $\Pi$ has rank $r$

$$
    \mathop{\mathrm{LR}}\nolimits(r) \underset{d}{\rightarrow} \mathop{\mathrm{tr}}\nolimits\left[\left(\int _ {0}^{1} d W X^{\prime}\right)\left(\int _ {0}^{1} X X^{\prime}\right)^{-1}\left(\int _ {0}^{1} X d W^{\prime}\right)\right]
$$

where $W(r)$ is a $m-r$ dimensional standard Brownian motion and $X(r)$ is a stochastic process which is a function of $W(r)$ depending on the trend model.

1. Trend Model 1. $X(r)=W(r)$
2. Trend Model 2. $X(r)=(W(r), 1)$
3. Trend Model 3. $X(r)=\left(W _ {1}^{\ast}(r), r-1 / 2\right)$
4. Trend Model 4. $X(r)=\left(W^{\ast}(r), r-1 / 2\right)$

where $W^{\ast}(r)=W(r)-\int _ {0}^{1} W$ is demeaned $W(r)$, and $W _ {1}^{\ast}(r)$ is the first $m-r-1$ components of $W^{\ast}(r)$.

**Referenced equations:**

$$
    \Delta Y _ {t}=\Pi Y _ {t-1}+\Gamma _ {1} \Delta Y _ {t-1}+\cdots+\Gamma _ {p-1} \Delta Y _ {t-p+1}+a+e _ {t} . \qquad (16.24)
$$

**Proof.**
(sketch). For simplicity abstract from the dynamic and trend coefficients so that the unconstrained model is

$$
    \Delta Y _ {t}=\alpha \beta^{\prime} Y _ {t-1}+e _ {t} .
$$

where $e _ {t}$ is a MDS with covariance matrix $\Sigma$. We examine two cases in detail. First, the case $ℍ(0)$ (which is relatively straightforward) and second the case $ℍ(r)$ (which is algebraically more tedious).

First, take $ℍ(0)$, in which case the process is $\Delta Y _ {t}=e _ {t}$. The statistic is

$$
    \begin{aligned}
    \mathop{\mathrm{LR}}\nolimits(0) & =-n \sum _ {j=1}^{m} \log \left(1-\widehat{\lambda} _ {j}\right) \simeq n \sum _ {j=1}^{m} \widehat{\lambda} _ {j} \cr
    & =\mathop{\mathrm{tr}}\nolimits\left[\left(\frac{1}{n} \sum _ {t=1}^{n} Y _ {t-1} e _ {t}^{\prime}\right)\left(\frac{1}{n} \sum _ {t=1}^{n} e _ {t} e _ {t}^{\prime}\right)^{-1}\left(\frac{1}{n} \sum _ {t=1}^{n} e _ {t} Y _ {t-1}^{\prime}\right)\left(\frac{1}{n^{2}} \sum _ {t=1}^{n} Y _ {t-1} Y _ {t-1}^{\prime}\right)^{-1}\right] \cr
    & \xrightarrow[d]{ } \mathop{\mathrm{tr}}\nolimits\left[\left(\int _ {0}^{1} d B B^{\prime}\right)\left(\int _ {0}^{1} B B^{\prime}\right)^{-1}\left(\int _ {0}^{1} B d B^{\prime}\right)\right] \cr
    & =\mathop{\mathrm{tr}}\nolimits\left[\left(\int _ {0}^{1} d W W^{\prime}\right)\left(\int _ {0}^{1} W W^{\prime}\right)^{-1}\left(\int _ {0}^{1} W d W^{\prime}\right)\right]
    \end{aligned}
$$

where $B(r)$ is a Brownian motion with covariance matrix $\Sigma$, and $W(r)=\Sigma^{-1 / 2} B(r)$ is standard Brownian motion. This is the stated result.

Second, take $ℍ(r)$ for $1\lt r\lt m$. Define $Z _ {t}=\beta^{\prime} Y _ {t}$. The process under $ℍ(r)$ is $\Delta Y _ {t}=\alpha Z _ {t-1}+e _ {t}$. Normalize $\beta$ so that $𝔼\left[Z _ {t} Z _ {t}^{\prime}\right]=𝑰 _ {r}$. The test statistic is invariant to linear transformations of $Y _ {t}$ so we can rescale the data so that $𝔼\left[\Delta Y _ {t} \Delta Y _ {t}^{\prime}\right]=𝑰 _ {m}$. Notice that $\Sigma=𝔼\left[e _ {t} e _ {t}^{\prime}\right]=𝔼\left[\Delta Y _ {t} \Delta Y _ {t}^{\prime}\right]-\alpha 𝔼\left[Z _ {t} Z _ {t}^{\prime}\right] \alpha^{\prime}=𝑰 _ {m}-\alpha \alpha^{\prime}$.

The likelihood ratio statistic is

$$
    \mathop{\mathrm{LR}}\nolimits(r)=-n \sum _ {j=r+1}^{m} \log \left(1-\widehat{\lambda} _ {j}\right) \simeq \sum _ {j=r+1}^{m} \widehat{\rho} _ {j}
$$

where $\widehat{\rho} _ {j}=n \widehat{\lambda} _ {j}$ are the $m-r$ smallest roots of the equation $\mathop{\mathrm{det}}\nolimits(S(\rho))=0$ where

$$
    S(\rho)=\rho \frac{1}{n^{2}} \sum _ {t=1}^{n} Y _ {t-1} Y _ {t-1}^{\prime}-\frac{1}{n} \sum _ {t=1}^{n} Y _ {t-1} \Delta Y _ {t}^{\prime}\left(\frac{1}{n} \sum _ {t=1}^{n} \Delta Y _ {t} \Delta Y _ {t}^{\prime}\right)^{-1} \frac{1}{n} \sum _ {t=1}^{n} \Delta Y _ {t} Y _ {t-1}^{\prime} .
$$

Define a full-rank matrix $H=\left[\beta, \beta _ {\perp}\right]$ where $\beta^{\prime} \beta _ {\perp}=0$. The roots of $\widehat{\rho} _ {j}$ are the same as those of $\mathop{\mathrm{det}}\nolimits\left(S^{\ast}(\rho)\right)=$ 0 where $S^{\ast}(\rho)=H^{\prime} S(\rho) H$, which replaces $Y _ {t-1}$ with $\left(Z _ {t-1}, X _ {t-1}\right)$ where $X _ {t}=\beta _ {\perp}^{\prime} Y _ {t}$. We calculate that

$$
    \begin{aligned}
    S^{\ast}(\rho) & =\rho\left[\begin{array}{cc}
    \frac{1}{n^{2}} \sum _ {t=1}^{n} Z _ {t-1} Z _ {t-1}^{\prime} & \frac{1}{n^{2}} \sum _ {t=1}^{n} Z _ {t-1} X _ {t-1}^{\prime} \cr
    \frac{1}{n^{2}} \sum _ {t=1}^{n} X _ {t-1} Z _ {t-1}^{\prime} & \frac{1}{n^{2}} \sum _ {t=1}^{n} X _ {t-1} X _ {t-1}^{\prime}
    \end{array}\right] \cr
    & -\left[\begin{array}{c}
    \frac{1}{n} \sum _ {t=1}^{n} Z _ {t-1} \Delta Y _ {t}^{\prime} \cr
    \frac{1}{n} \sum _ {t=1}^{n} X _ {t-1} \Delta Y _ {t}^{\prime}
    \end{array}\right]\left(\frac{1}{n} \sum _ {t=1}^{n} \Delta Y _ {t} \Delta Y _ {t}^{\prime}\right)^{-1}\left[\begin{array}{c}
    \frac{1}{n} \sum _ {t=1}^{n} Z _ {t-1} \Delta Y _ {t}^{\prime} \cr
    \frac{1}{n} \sum _ {t=1}^{n} X _ {t-1} \Delta Y _ {t}^{\prime}
    \end{array}\right]^{\prime} .
    \end{aligned}
$$

We now apply the asymptotic theory for non-stationary theory to each component. The process $X _ {t}=$ $\beta _ {\perp}^{\prime} Y _ {t}$ is non-stationary and satisfies the FCLT $n^{-1} X _ {\lfloor n r\rfloor} \xrightarrow[d]{ } X(r) \sim B M\left(\beta _ {\perp}^{\prime} \Omega \beta _ {\perp}\right)$ where $\Omega$ is the long-run covariance matrix of $\Delta Y _ {t}$. The sum of the errors satisfy $n^{-1 / 2} \sum _ {t=1}^{\lfloor n r\rfloor} e _ {t} \xrightarrow[d]{ } B(r) \sim B M(\Sigma)$. The process $X(r)$ is a linear function of $B(r)$.

We find that $\frac{1}{n^{2}} \sum _ {t=1}^{n} X _ {t-1} X _ {t-1}^{\prime} \xrightarrow[d]{ } \int _ {0}^{1} X X^{\prime}, \frac{1}{n^{2}} \sum _ {t=1}^{n} X _ {t-1} e _ {t} \xrightarrow[d]{ } \int _ {0}^{1} X d B^{\prime}, \frac{1}{n} \sum _ {t=1}^{n} Z _ {t-1} Z _ {t-1}^{\prime} \xrightarrow[p]{ } 𝑰 _ {r}, \frac{1}{n} \sum _ {t=1}^{n} \Delta Y _ {t} \Delta Y _ {t}^{\prime} \xrightarrow[p]{ }$ $𝑰 _ {m}, \frac{1}{n} \sum _ {t=1}^{n} Z _ {t-1} \Delta Y _ {t}^{\prime} \xrightarrow[p]{ } \alpha^{\prime}, \frac{1}{n} \sum _ {t=1}^{n} X _ {t-1} Z _ {t-1}^{\prime} \xrightarrow[d]{ } \zeta$ for some random matrix by Theorem 16.7, and $\frac{1}{n} \sum _ {t=1}^{n} X _ {t-1} \Delta Y _ {t}^{\prime} \xrightarrow[d]{ }$ $\zeta^{\prime} \alpha^{\prime}+\int _ {0}^{1} X d B^{\prime}$. Together we find that

$$
    S^{\ast}(\rho) \underset{d}{\rightarrow} \rho\left[\begin{array}{cc}
    0 & \cr
    0 & \int _ {0}^{1} X X^{\prime}
    \end{array}\right]-\left[\begin{array}{cc}
    \alpha^{\prime} \alpha & \alpha^{\prime}\left(\alpha \zeta+\int _ {0}^{1} d B X^{\prime}\right) \cr
    \left(\zeta^{\prime} \alpha^{\prime}+\int _ {0}^{1} X d B^{\prime}\right) \alpha & \left(\zeta^{\prime} \alpha^{\prime}+\int _ {0}^{1} X d B^{\prime}\right)\left(\alpha \zeta+\int _ {0}^{1} d B X^{\prime}\right)
    \end{array}\right] .
$$

Thus $\mathop{\mathrm{det}}\nolimits\left(S^{\ast}(\rho)\right)$ converges in distribution to the determinant of the right-hand-side, which equals (using Theorem A.1.5) $\mathop{\mathrm{det}}\nolimits\left(\alpha^{\prime} \alpha\right)$ multiplied by the determinant of

$$
    \begin{aligned}
    & \rho \int _ {0}^{1} X X^{\prime}-\left(\zeta^{\prime} \alpha^{\prime}+\int _ {0}^{1} X d B^{\prime}\right)\left(𝑰 _ {m}-\alpha\left(\alpha^{\prime} \alpha\right)^{-1} \alpha^{\prime}\right)\left(\alpha \zeta+\int _ {0}^{1} d B X^{\prime}\right) \cr
    & =\rho \int _ {0}^{1} X X^{\prime}-\int _ {0}^{1} X d B^{\prime} M _ {\alpha} \int _ {0}^{1} d B X^{\prime} \cr
    & =\rho \int _ {0}^{1} X X^{\prime}-\int _ {0}^{1} X d W^{\prime} H _ {1}^{\prime} \int _ {0}^{1} H _ {1} d W X^{\prime} \cr
    & =\rho \int _ {0}^{1} X X^{\prime}-\int _ {0}^{1} X d W^{\prime} \int _ {0}^{1} d W X^{\prime} \qquad (16.30)
    \end{aligned}
$$

where $M _ {\alpha}=𝑰 _ {m}-\alpha\left(\alpha^{\prime} \alpha\right)^{-1} \alpha^{\prime}$ and

$$
    M _ {\alpha} B(r) \sim B M\left(M _ {\alpha}\left(𝑰 _ {m}-\alpha \alpha^{\prime}\right) M _ {\alpha}\right)=B M\left(M _ {\alpha}\right)=H _ {1} W(r)
$$

where $M _ {\alpha}=H _ {1} H _ {1}^{\prime}, H _ {1}^{\prime} H _ {1}=𝑰 _ {m-r}$ and $W(r) \sim B M\left(𝑰 _ {m-r}\right)$.

The determinant of (16.30) has $m-r$ roots and their sum equals

$$
    \mathop{\mathrm{tr}}\nolimits\left[\left(\int _ {0}^{1} d W X^{\prime}\right)\left(\int _ {0}^{1} X X^{\prime}\right)^{-1}\left(\int _ {0}^{1} X d W^{\prime}\right)\right]=\mathop{\mathrm{tr}}\nolimits\left[\left(\int _ {0}^{1} d W W^{\prime}\right)\left(\int _ {0}^{1} W W^{\prime}\right)^{-1}\left(\int _ {0}^{1} W d W^{\prime}\right)\right]
$$

because $X(r)$ is a linear rotation of $W(r)$. This is the stated result.

**Note (printed slip).** In the proof sketch, the general-rank derivation prints $\text{'}1 \lt r \lt m$' (omitting $r = 1$; read $1 \leq r \lt m$), writes the FCLT as $n^{-1} X _ {\lfloor nr \rfloor} \xrightarrow{d} X(r)$ instead of $n^{-1/2} X _ {\lfloor nr \rfloor} \xrightarrow{d} X(r)$, and writes $\frac{1}{n^2}\sum _ {t=1}^n X _ {t-1} e _ t \xrightarrow{d} \int _ 0^1 X dB'$ instead of $\frac{1}{n}\sum _ {t=1}^n X _ {t-1} e _ t' \xrightarrow{d} \int _ 0^1 X dB'$.

**Note (addendum).** Mathematical completion: Assume $(e _ {t}, ℱ _ {t})$ is a strictly stationary, ergodic MDS with positive-definite covariance $\Sigma = 𝔼[e _ {t}e _ {t}^{\prime}] \gt 0$ (finite fourth moments $𝔼\Vert e _ {t}\Vert^{4} \lt \infty$ are often assumed in Lütkepohl (2005, Section 8.2), though second moments ${0 \lt \Sigma \lt \infty}$ suffice for the trace test via `Theorem 14.9` and `Theorem 16.12`!). Crucially, **in Trend Model 3 (item 3), the stated formula $X(r) = (W _ {1}^{\ast}(r)^{\prime}, r - 1/2)^{\prime}$ additionally requires nonzero linear drift in levels, $\alpha _ {\perp}^{\prime}a \ne 0$** (Johansen (1995, Theorem 11.1); Lütkepohl (2005, Section 8.2.3)): if $\alpha _ {\perp}^{\prime}a = 0$ (e.g., $a = 0$ or $a = \alpha\mu$) while an unrestricted intercept is estimated as in (16.24), there is no deterministic linear trend to dominate a stochastic random-walk direction, so $X(r) = W^{\ast}(r) \in ℝ^{m-r}$ consists of all $m - r$ demeaned Brownian motions (whose $5{\char"25}$ critical value at $m - r = 1$ is $(-2.86)^{2} \approx 8.18$, strictly larger than Table 16.7's $\chi _ {1}^{2}$ $5{\char"25}$ critical value ${3.85}$!). Let us complete all three steps omitted from the printed proof sketch (Johansen (1991, Theorem 2.1), Johansen (1995, Chapter 11)): (1) *Short-run lags* $\Gamma _ {1}, \dots, \Gamma _ {p-1}$: Let $U _ {2t} := (\Delta Y _ {t-1}^{\prime}, \dots, \Delta Y _ {t-p+1}^{\prime})^{\prime}$ (demeaned if $a$ is unrestricted), which is stationary zero-mean $I(0)$ under `Theorem 16.18` with $𝑸 _ {U} := 𝔼[U _ {2t}U _ {2t}^{\prime}] \gt 0$. Concentrating out $U _ {2t}$ replaces $Z _ {t-1} = \beta^{\prime}Y _ {t-1}$ and $\Delta Y _ {t}$ by their population/sample residuals $\widetilde{Z} _ {t-1}$ and $\widetilde{\Delta Y} _ {t}$ ($\Sigma _ {00} := \mathop{\mathrm{var}}\nolimits(\widetilde{\Delta Y} _ {t} \mid U _ {2t})$, $\Sigma _ {0\beta} := \mathop{\mathrm{cov}}\nolimits(\widetilde{\Delta Y} _ {t}, \widetilde{Z} _ {t-1} \mid U _ {2t}) = \alpha\Sigma _ {\beta\beta}$ since $e _ {t} \perp (Z _ {t-1}, U _ {2t})$!), while for the non-stationary directions $X _ {t-1} = \beta _ {\perp}^{\prime}Y _ {t-1}$, `Theorem 16.12` gives $n^{-3/2}\sum _ {t}X _ {t-1}U _ {2t}^{\prime} \xrightarrow{p} 0$, so concentrating out $U _ {2t}$ alters $n^{-2}\sum X _ {t-1}X _ {t-1}^{\prime}$ by $o _ {p}(1)$ and replaces $n^{-1}\sum X _ {t-1}\Delta Y _ {t}^{\prime}$ by $n^{-1}\sum X _ {t-1}e _ {t}^{\prime} + \bigl(n^{-1}\sum X _ {t-1}\widetilde{Z} _ {t-1}^{\prime}\bigr)\alpha^{\prime} + o _ {p}(1)$, because the sample residuals satisfy $\widetilde{\Delta Y} _ {t} = \alpha\widetilde{Z} _ {t-1} + \widetilde{e} _ {t}$ exactly! (2) *Separation of the* $r$ *stationary eigenvalues from the* $m - r$ *unit-root eigenvalues*: Scaling $\widehat{u} _ {1t}$ in rotated coordinates $(\widetilde{Z} _ {t-1}, X _ {t-1})$ by $\Upsilon _ {n} = \mathop{\mathrm{diag}}\nolimits(𝑰 _ {r}, n^{-1/2}𝑰 _ {m-r})$ shows the *unscaled* eigenvalue equation $\det(\lambda 𝑺 _ {11} - 𝑺 _ {10}𝑺 _ {00}^{-1}𝑺 _ {01}) = 0$ converges to $\det(\lambda\Sigma _ {\beta\beta} - \Sigma _ {\beta\beta}\alpha^{\prime}\Sigma _ {00}^{-1}\alpha\Sigma _ {\beta\beta})\det(\lambda\int _ {0}^{1}XX^{\prime}) = 0$, whose $r$ nonzero roots $\lambda _ {1}, \dots, \lambda _ {r} \in (0, 1)$ (since $\mathop{\mathrm{rank}}\nolimits(\alpha) = r$ and $\Sigma _ {00} - \alpha\Sigma _ {\beta\beta}\alpha^{\prime} = \Sigma \gt 0$) imply $\widehat{\lambda} _ {1}, \dots, \widehat{\lambda} _ {r} \xrightarrow{p} \lambda _ {1}, \dots, \lambda _ {r} \gt 0$ and $\widehat{\lambda} _ {r+1}, \dots, \widehat{\lambda} _ {m} \xrightarrow{p} 0$ by continuity of ordered eigenvalues! Rescaling $\rho = n\lambda$ with $\mathop{\mathrm{diag}}\nolimits(n^{-1/2}𝑰 _ {r}, 𝑰 _ {m-r})$ then isolates the $m - r$ $O _ {p}(1)$ roots $\widehat{\rho} _ {r+1}, \dots, \widehat{\rho} _ {m}$ of (16.30), justifying $-n\log(1 - \widehat{\lambda} _ {j}) = \widehat{\rho} _ {j} + O _ {p}(n^{-1})$ for $j = r + 1, \dots, m$ via $-\log(1 - x) = x + O(x^{2})$! Moreover, in the Schur complement $\Sigma _ {00}^{-1} - \Sigma _ {00}^{-1}\alpha(\alpha^{\prime}\Sigma _ {00}^{-1}\alpha)^{-1}\alpha^{\prime}\Sigma _ {00}^{-1} = \Sigma^{-1} - \Sigma^{-1}\alpha(\alpha^{\prime}\Sigma^{-1}\alpha)^{-1}\alpha^{\prime}\Sigma^{-1} = \alpha _ {\perp}(\alpha _ {\perp}^{\prime}\Sigma\alpha _ {\perp})^{-1}\alpha _ {\perp}^{\prime}$ (Johansen (1995, Lemma 10.1)!), $(\alpha _ {\perp}^{\prime}\Sigma\alpha _ {\perp})^{-1/2}\alpha _ {\perp}^{\prime}B _ {e}(r) =: W(r) \sim \mathrm{BM}(𝑰 _ {m-r})$, while by `Theorem 16.18` $n^{-1/2}\beta _ {\perp}^{\prime}Y _ {\lfloor nr \rfloor}$ (without trend) converges to $\beta _ {\perp}^{\prime}\boldsymbol{\Xi}B _ {e}(r) = \bigl[\alpha _ {\perp}^{\prime}\Gamma^{\ast}(1)\beta _ {\perp}\bigr]^{-1}\alpha _ {\perp}^{\prime}B _ {e}(r) = 𝑪W(r)$ with *nonsingular* $𝑪 := [\alpha _ {\perp}^{\prime}\Gamma^{\ast}(1)\beta _ {\perp}]^{-1}(\alpha _ {\perp}^{\prime}\Sigma\alpha _ {\perp})^{1/2} \in \mathrm{GL} _ {m-r}(ℝ)$, which cancels out of $(\int dW\thinspace X^{\prime})(\int XX^{\prime})^{-1}(\int X\thinspace dW^{\prime})$! (3) *All four Trend Models*: Model 1 keeps $X(r) = W(r) \in ℝ^{m-r}$; Model 2 appends ${1}$ inside the cointegrating space $\widetilde{Y} _ {t-1} = (Y _ {t-1}^{\prime}, 1)^{\prime}$ so the non-cointegrated block $(n^{-1/2}\beta _ {\perp}^{\prime}Y _ {\lfloor nr \rfloor}^{\prime}, 1)^{\prime} \xrightarrow{d} (𝑪W(r)^{\prime}, 1)^{\prime}$, invariant to $\mathop{\mathrm{diag}}\nolimits(𝑪, 1) \in \mathrm{GL} _ {m-r+1}(ℝ)$, giving $X(r) = (W(r)^{\prime}, 1)^{\prime} \in ℝ^{m-r+1}$; Model 3 (when $\alpha _ {\perp}^{\prime}a \ne 0$) concentrates out ${1}$ (demeaning) and rotates $\beta _ {\perp}$ so its last coordinate aligns with the nonzero drift $\beta _ {\perp}^{\prime}\boldsymbol{\Xi}a \ne 0$, scaling by $\mathop{\mathrm{diag}}\nolimits(n^{-1/2}𝑰 _ {m-r-1}, n^{-1})$ to $(W _ {1}^{\ast}(r)^{\prime}, r - 1/2)^{\prime} \in ℝ^{m-r}$; and Model 4 concentrates out ${1}$ (demeaning) while restricting $t$ inside $(Y _ {t-1}^{\prime}, t)^{\prime}$, scaling the $(m - r + 1)$ non-cointegrated directions by $\mathop{\mathrm{diag}}\nolimits(n^{-1/2}𝑰 _ {m-r}, n^{-1})$ (and sweeping any linear drift out of the first $m - r$ coordinates via the $r - 1/2$ coordinate!) to $X(r) = (W^{\ast}(r)^{\prime}, r - 1/2)^{\prime} \in ℝ^{m-r+1}$ unconditionally! The printed LR(0) limit omits the factor $\Sigma^{-1}$ coming from $(n^{-1}\sum _ {t=1}^{n}e _ {t}e _ {t}^{\prime})^{-1}$: read $\mathop{\mathrm{tr}}\nolimits[(\int _ {0}^{1}B\thinspace dB^{\prime})\Sigma^{-1}(\int _ {0}^{1}dB\thinspace B^{\prime})(\int _ {0}^{1}BB^{\prime})^{-1}]$, which equals the stated $W$-form.

**Note.** The book labels its argument in Section 16.22 a proof sketch ('Proof of Theorem 16.22 (sketch)'), abstracting from short-run dynamic lags and deterministic trend terms, and cites Johansen (1995, Chapter 11) for complete details. Section 16.21 Testing for Cointegration in a VECM. Source passage: Ch_16/Ch_16.md, lines 1278-1291; proof lines 1694-1786; manuscript p. 589.

**Note (references).** (1) Johansen, Soren (1991): “Estimation and hypothesis testing of cointegration vectors in the presence of linear trend,” *Econometrica*, 59, 1551-1580. · [DOI 10.2307/2938278](https://doi.org/10.2307/2938278) (2) Johansen, Soren (1995): *Likelihood-Based Inference in Cointegrated Vector Auto-Regressive Models*, Oxford University Press. · [DOI 10.1093/0198774508.001.0001](https://doi.org/10.1093/0198774508.001.0001) (3) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch16/JohansenTheorem.lean#L16-L121)
