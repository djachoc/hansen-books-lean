[Econometrics: records](../README.md) / [`ch16`](../ch16.md) / part 8 of 8

### Definition (16.21 VECM rank likelihood ratio trace statistic)

**Depends on:** Definition 16.5

**Statement.**
Take the model

$$
    \Delta Y _ {t}=\Pi Y _ {t-1}+\Gamma _ {1} \Delta Y _ {t-1}+\cdots+\Gamma _ {p-1} \Delta Y _ {t-p+1}+a+e _ {t} . \qquad (16.24)
$$

The Granger Representation Theorem shows that $Y _ {t}$ is cointegrated with $r$ cointegrating vectors if and only if the rank of $\Pi$ equals $r$. Thus testing for cointegration is equal to testing hypotheses on the rank of $\Pi$. Write the hypothesis that there are $r$ cointegrating vectors as $ℍ(r): \mathop{\mathrm{rank}}\nolimits(\Pi)=r$.

Cointegration is a restriction on the unrestricted model $ℍ(m)$. A test for $r$ cointegrating vectors against an unrestricted alternative is a test of $ℍ(r)$ against $ℍ(m)$. The likelihood ratio statistic for $ℍ(r)$ against $ℍ(m)$ is

$$
    \mathop{\mathrm{LR}}\nolimits(r)=2\left(\ell _ {n}(m)-\ell _ {n}(r)\right)=-n \sum _ {j=1}^{m} \log \left(1-\widehat{\lambda} _ {j}\right)+n \sum _ {j=1}^{r} \log \left(1-\widehat{\lambda} _ {j}\right)=-n \sum _ {j=r+1}^{m} \log \left(1-\widehat{\lambda} _ {j}\right)
$$

where $\widehat{\lambda} _ {j}$ are the eigenvalues from the estimation problem (16.21). The test accepts $ℍ(r)$ for small values of $\mathop{\mathrm{LR}}\nolimits(r)$; the test rejects $ℍ(r)$ for large values of $\mathop{\mathrm{LR}}\nolimits(r)$.

**Referenced equations:**

$$
    \Delta Y _ {t}=\alpha \beta^{\prime} Y _ {t-1}+\Gamma _ {1} \Delta Y _ {t-1}+\cdots+\Gamma _ {p-1} \Delta Y _ {t-p+1}+a+e _ {t} . \qquad (16.23)
$$

**Note (printed slip).** The sentence after the $\mathop{\mathrm{LR}}\nolimits(r)$ display states that $\widehat{\lambda} _ j$ are the eigenvalues 'from the estimation problem (16.21)'; equation (16.21) is the single-equation cointegrating regression, so read 'from the estimation problem in Theorem 16.21 (for the VECM (16.23))'.

**Note (addendum).** Mathematical completion: Two precision points are crucial for Lean-4 formalization of `Definition (16.21 VECM rank likelihood ratio trace statistic)`: (1) *Equivalence of cointegration and* $\mathop{\mathrm{rank}}\nolimits(\Pi) = r$ *requires the non-*$I(2)$ *side condition*: By `Theorem 16.17` and `Theorem 16.18`, $Y _ {t}$ is $I(1)$ and cointegrated with rank $r \in \lbrace1, \dots, m - 1\rbrace$ if and only if $\mathop{\mathrm{rank}}\nolimits(\Pi) = r$ ($\Pi = \alpha\beta^{\prime}$) *together with* the stability condition on $\det 𝑨(z)$ away from $z = 1$ and the full-rank $\text{non-}I(2)$ condition $\det\bigl(\alpha _ {\perp}^{\prime}(𝑰 _ {m} - \sum _ {j=1}^{p-1}\Gamma _ {j})\beta _ {\perp}\bigr) \ne 0$ (at $r = 0$, $\Pi = 0$ with invertible $𝑰 _ {m} - \sum _ {j=1}^{p-1}\Gamma _ {j}z^{j}$; at $r = m$, $\det(\Pi) \ne 0$ makes $Y _ {t}$ stationary $I(0){}$). Notice the hypotheses are nested $ℍ(0) \subset ℍ(1) \subset \dots \subset ℍ(m)$ because $\lbrace\Pi \in ℝ^{m \times m} : \mathop{\mathrm{rank}}\nolimits(\Pi) \le r\rbrace$ is nested! (2) *Trace vs maximum-eigenvalue LR statistics*: Because $0 \le \widehat{\lambda} _ {m} \le \dots \le \widehat{\lambda} _ {1} \lt 1$ w.p.a. 1, $-\log(1 - \widehat{\lambda} _ {j}) \ge 0$ ensures $\mathop{\mathrm{LR}}\nolimits(r) \ge 0$ and $\mathop{\mathrm{LR}}\nolimits(0) \ge \mathop{\mathrm{LR}}\nolimits(1) \ge \dots \ge \mathop{\mathrm{LR}}\nolimits(m - 1) \ge \mathop{\mathrm{LR}}\nolimits(m) = 0$. Alongside the trace statistic $\mathop{\mathrm{LR}}\nolimits(r) = 2(\ell _ {n}(m) - \ell _ {n}(r))$ testing $ℍ(r)$ against $ℍ(m)$, Johansen (1988, 1991) also defines the *maximum-eigenvalue* likelihood ratio statistic $\mathop{\mathrm{LR}}\nolimits _ {\max}(r) := 2(\ell _ {n}(r + 1) - \ell _ {n}(r)) = -n\log(1 - \widehat{\lambda} _ {r+1})$ testing $ℍ(r)$ against $ℍ(r + 1)$ (Lütkepohl (2005, Section 8.2.1)), whose null limit is the *largest eigenvalue* (rather than the trace) of the matrix in `Theorem 16.22`. Because $ℍ(r)$ places $\Pi$ on a lower-dimensional determinantal variety where $m - r$ unit roots appear on the boundary of stationarity, Wilks's $\chi _ {(m-r)^{2}}^{2}$ theorem fails and `Theorem 16.22` governs the limit.

**Note.** Defines the unrestricted $\mathop{\mathrm{VECM}}\nolimits(p)$ (16.24) with $\Pi = \alpha\beta'$, the cointegration rank hypothesis $ℍ(r): \mathop{\mathrm{rank}}\nolimits(\Pi) = r$, and Johansen's likelihood ratio trace statistic $\mathop{\mathrm{LR}}\nolimits(r) = -n\sum _ {j=r+1}^m \log(1 - \widehat{\lambda} _ j)$ testing $ℍ(r)$ against $ℍ(m)$ using the canonical eigenvalues $\widehat{\lambda} _ j$ of Theorem 16.21. Section 16.21 Testing for Cointegration in a VECM. Source passage: Ch_16/Ch_16.md, lines 1239-1253; manuscript p. 588.

**Note (references).** (1) Johansen, Soren (1988): “Statistical analysis of cointegrating vectors,” *Journal of Economic Dynamics and Control*, 12, 231-254. · [DOI 10.1016/0165-1889(88)90041-3](https://doi.org/10.1016/0165-1889%2888%2990041-3) (2) Johansen, Soren (1991): “Estimation and hypothesis testing of cointegration vectors in the presence of linear trend,” *Econometrica*, 59, 1551-1580. · [DOI 10.2307/2938278](https://doi.org/10.2307/2938278) (3) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)

---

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

---

### Procedure (16.21 sequential cointegration rank test)

**Depends on:** Definition (16.18 VECM trend specifications), Definition (16.21 VECM rank likelihood ratio trace statistic), Theorem 16.22

**Statement.**
Table 16.6: VECM Cointegration Rank Critical Values: Trend Model 2
| $m-r$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| 0.01\% | 22.4 | 37.3 | 55.7 | 78.5 | 105 | 135 | 169 | 208 | 250 | 296 | 347 | 402 |
| 0.1\% | 17.6 | 31.5 | 48.8 | 70.1 | 95.7 | 125 | 158 | 196 | 237 | 282 | 332 | 385 |
| 1\% | 12.8 | 25.1 | 41.3 | 61.3 | 85.4 | 113 | 146 | 182 | 222 | 266 | 314 | 366 |
| 2\% | 11.3 | 23.1 | 38.7 | 58.4 | 81.9 | 110 | 141 | 177 | 216 | 260 | 308 | 359 |
| 3\% | 10.4 | 21.9 | 37.2 | 56.5 | 79.8 | 107 | 138 | 174 | 213 | 256 | 304 | 355 |
| 4\% | 9.71 | 21.0 | 36.1 | 55.2 | 78.3 | 105 | 136 | 171 | 210 | 254 | 301 | 352 |
| 5\% | 9.19 | 20.3 | 35.2 | 54.1 | 77.0 | 104 | 135 | 170 | 208 | 251 | 298 | 349 |
| 7\% | 8.42 | 19.2 | 33.8 | 52.5 | 75.0 | 102 | 132 | 167 | 205 | 248 | 295 | 345 |
| 10\% | 7.57 | 18.0 | 32.3 | 50.6 | 72.8 | 99.0 | 129 | 163 | 202 | 244 | 290 | 341 |
| 15\% | 6.60 | 16.6 | 30.4 | 48.3 | 70.1 | 95.9 | 126 | 159 | 197 | 239 | 285 | 335 |
| 20\% | 5.89 | 15.5 | 29.0 | 46.5 | 67.9 | 93.4 | 123 | 156 | 194 | 235 | 281 | 330 |
| 30\% | 4.86 | 13.9 | 26.8 | 43.7 | 64.6 | 89.5 | 119 | 151 | 188 | 229 | 274 | 323 |
| 50\% | 3.45 | 11.4 | 23.4 | 39.4 | 59.4 | 83.4 | 111 | 143 | 179 | 219 | 263 | 312 |
| 70\% | 2.39 | 9.39 | 20.4 | 35.5 | 54.6 | 77.6 | 105 | 136 | 171 | 210 | 253 | 300 |
| 90\% | 1.35 | 6.96 | 16.7 | 30.4 | 48.1 | 69.9 | 95.7 | 125 | 159 | 197 | 239 | 285 |

Source: Calculated by simulation from one million replications of samples of size $n=10,000$.

Table 16.7: VECM Cointegration Rank Critical Values: Trend Model 3
| $m-r$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| 0.01\% | 15.2 | 31.5 | 49.0 | 71.0 | 96.9 | 125 | 159 | 196 | 238 | 283 | 333 | 386 |
| 0.1\% | 10.8 | 25.9 | 42.8 | 63.3 | 87.7 | 116 | 148 | 185 | 225 | 269 | 318 | 370 |
| 1\% | 6.63 | 20.0 | 35.5 | 54.7 | 77.9 | 105 | 136 | 171 | 210 | 253 | 300 | 351 |
| 2\% | 5.42 | 18.1 | 33.2 | 51.9 | 74.5 | 101 | 132 | 166 | 205 | 247 | 294 | 345 |
| 3\% | 4.72 | 17.0 | 31.7 | 50.2 | 72.5 | 98.9 | 128 | 163 | 202 | 244 | 290 | 341 |
| 4\% | 4.23 | 16.2 | 30.7 | 48.9 | 71.0 | 97.1 | 127 | 161 | 199 | 241 | 288 | 338 |
| 5\% | 3.85 | 15.5 | 29.8 | 47.9 | 69.8 | 95.7 | 126 | 160 | 197 | 239 | 285 | 335 |
| 7\% | 3.29 | 14.5 | 28.5 | 46.3 | 67.9 | 93.6 | 123 | 157 | 194 | 236 | 282 | 331 |
| 10\% | 2.71 | 13.4 | 27.1 | 44.5 | 65.8 | 91.1 | 120 | 154 | 191 | 232 | 277 | 327 |
| 15\% | 2.08 | 12.2 | 25.3 | 42.3 | 63.2 | 88.1 | 117 | 150 | 187 | 227 | 272 | 321 |
| 20\% | 1.64 | 11.2 | 24.0 | 40.7 | 61.2 | 85.7 | 114 | 147 | 183 | 224 | 268 | 317 |
| 30\% | 1.07 | 9.75 | 22.0 | 38.0 | 58.0 | 82.0 | 110 | 142 | 178 | 218 | 262 | 310 |
| 50\% | 0.45 | 7.68 | 18.9 | 34.0 | 53.1 | 76.2 | 103 | 134 | 169 | 208 | 251 | 298 |
| 70\% | 0.15 | 5.96 | 16.2 | 30.4 | 48.5 | 70.7 | 96.8 | 127 | 161 | 199 | 241 | 287 |
| 90\% | 0.02 | 4.04 | 12.8 | 25.7 | 42.5 | 63.3 | 88.1 | 117 | 150 | 187 | 227 | 272 |

Source: Calculated by simulation from one million replications of samples of size $n=10,000$.

The asymptotic distribution is a function only of $m-r$ and the trend specification. Asymptotic critical values ${ }^{18}$ are displayed in Tables 16.6-16.8 for $m-r$ up to 12 for Trend Models 2, 3, and 4. These are upper-tailed tests, so the null hypothesis that the cointegrating rank is $r$ is rejected if the test statistic is larger than the appropriate critical value; otherwise the null hypothesis is nor rejected. For example, the hypothesis of no cointegration is the same as $r=0$. The appropriate critical value is then the column corresponding to the number of variables $m$. For example, for Trend Model 2 with $m=4$ variables the 5\% critical value is 54.1. If $\mathrm{LR}(r)\gt54.1$ the hypothesis of no coingration is rejected (implying that the series are cointegrated); otherwise the hypothesis of no cointegration is not rejected.

How are the test statistics $\mathop{\mathrm{LR}}\nolimits(r)$ used in practice? When the cointegrating rank is unknown the statistics can be used to determine $r$. The conventional procedure is a sequential test. Start with $ℍ(0)$ (the null hypothesis of no cointegration) and the associated statistic LR(0) which has $m$ degrees of freedom. If the test rejects (if LR(0) exceeds the row $m$ critical value) this is evidence that there is at least one cointegrating vector, or $r \geq 1$. Next, take $ℍ(1)$ (the null hypothesis of one cointegrating vector) and the associated statistic LR(1) which has $m-1$ degrees of freedom. If this test also rejects (if LR(1) exceeds the row $m-1$ critical value) this is evidence that there is at least two cointegrating vectors, or $r \geq 2$. Continue this sequence of tests until one fails to reject.

For example, when there are two variables $(m=2)$ compare the statistic LR(0) against the $m=2$ critical value. If the test rejects (if the statistic exceeds the critical value) this is evidence that the series are cointegrated. If the test fails to reject the inference is uncertain.

Table 16.8: VECM Cointegration Rank Critical Values: Trend Model 4
| $m-r$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| 0.01\% | 27.4 | 44.4 | 64.6 | 90.0 | 117 | 150 | 186 | 226 | 271 | 319 | 372 | 428 |
| 0.1\% | 22.1 | 38.1 | 57.4 | 81.0 | 108 | 139 | 175 | 214 | 258 | 305 | 356 | 412 |
| 1\% | 16.6 | 31.2 | 49.4 | 71.5 | 97.6 | 128 | 162 | 200 | 242 | 288 | 338 | 392 |
| 2\% | 14.9 | 29.0 | 46.7 | 68.4 | 94.0 | 124 | 157 | 195 | 236 | 282 | 332 | 385 |
| 3\% | 13.9 | 27.6 | 45.1 | 66.4 | 91.8 | 121 | 154 | 192 | 233 | 278 | 328 | 381 |
| 4\% | 13.1 | 26.7 | 43.9 | 65.0 | 90.1 | 119 | 152 | 189 | 230 | 275 | 325 | 378 |
| 5\% | 12.5 | 25.9 | 42.9 | 63.9 | 88.8 | 118 | 151 | 187 | 228 | 273 | 322 | 375 |
| 7\% | 11.7 | 24.7 | 41.4 | 62.1 | 86.7 | 115 | 148 | 184 | 225 | 270 | 318 | 371 |
| 10\% | 10.7 | 23.3 | 39.8 | 60.1 | 84.4 | 113 | 145 | 181 | 221 | 266 | 314 | 366 |
| 15\% | 9.53 | 21.7 | 37.7 | 57.6 | 81.5 | 109 | 141 | 177 | 217 | 261 | 309 | 360 |
| 20\% | 8.70 | 20.5 | 36.2 | 55.7 | 79.2 | 107 | 138 | 174 | 213 | 257 | 304 | 356 |
| 30\% | 7.45 | 18.7 | 33.8 | 52.8 | 75.7 | 103 | 134 | 169 | 207 | 250 | 297 | 348 |
| 50\% | 5.70 | 15.9 | 30.0 | 48.1 | 70.2 | 96.2 | 126 | 160 | 198 | 240 | 286 | 336 |
| 70\% | 4.28 | 13.5 | 26.7 | 43.8 | 65.0 | 90.1 | 119 | 152 | 189 | 231 | 276 | 325 |
| 90\% | 2.79 | 10.5 | 22.4 | 38.2 | 58.0 | 81.8 | 110 | 141 | 177 | 217 | 261 | 309 |

Source: Calculated by simulation from one million replications of samples of size $n=10,000$.

This testing procedure is appealing when $m$ is small (e.g. $m \leq 4$ ) but is less appealing for large $m$. With large $m$ the procedure has several challenges. Sequential testing requires multiple testing for which it is difficult to control Type I error. Simultaneously the test can have low power implying that the procedure is likely to "identify" an inappropriately low value of $r$.

An alternative approach is to use cointegration tests to verify a selected specification. Start with economic modeling to motivate the cointegrating rank $r$. The likelihood ratio $\mathrm{LR}(r)$ can be used to test this assumption against the unrestricted VAR. If the test rejects $ℍ(r)$ this is evidence that the proposed model is incorrect.

In Stata use `vecrank` to calculate the LR tests for cointegrating rank. The output is a table displaying LR(r) for $r=0, \ldots, m-1$ along with the asymptotic 5\% critical values. The p-value can be calculated from Tables 16.6-16.8.

**Note (printed slip).** The sequential testing paragraph twice refers to 'the row $m$ critical value' and 'the row $m - 1$ critical value'; in Tables 16.6-16.8, $m - r$ indexes columns rather than rows, so read 'column $m$' and 'column $m - 1$'.

**Note (addendum).** Mathematical completion: Despite involving up to $m$ sequential tests $\mathop{\mathrm{LR}}\nolimits(0), \mathop{\mathrm{LR}}\nolimits(1), \dots, \mathop{\mathrm{LR}}\nolimits(m - 1)$ at fixed nominal level $\alpha \in (0, 1)$, Johansen's bottom-up estimator $\widehat{r} := \min\lbrace r \in \lbrace0, \dots, m - 1\rbrace : \mathop{\mathrm{LR}}\nolimits(r) \le c _ {m-r, 1-\alpha}\rbrace$ ($\widehat{r} := m$ if all $m$ tests reject) suffers **no asymptotic multiple-testing size inflation** under the true cointegrating rank $r _ {0} \in \lbrace0, \dots, m\rbrace$ (Johansen (1995, Theorem 12.1); Lütkepohl (2005, Section 8.2.1)): (1) If $r _ {0} = 0$, $\lbrace\widehat{r} \gt 0\rbrace = \lbrace\mathop{\mathrm{LR}}\nolimits(0) \gt c _ {m, 1-\alpha}\rbrace$, so $\lim _ {n \to \infty}ℙ(\widehat{r} = 0) = 1 - \alpha$ and $\lim _ {n \to \infty}ℙ(\widehat{r} \gt 0) = \alpha$ directly by `Theorem 16.22`. (2) If $1 \le r _ {0} \le m$, then for every $j \lt r _ {0}$ the $(j + 1)$-th largest canonical correlation converges in probability to a *strictly positive* population canonical correlation $\lambda _ {j+1} \in (0, 1)$ (as shown in `Theorem 16.22`), so $\mathop{\mathrm{LR}}\nolimits(j) = -n\sum _ {i=j+1}^{m}\log(1 - \widehat{\lambda} _ {i}) \ge -n\log(1 - \widehat{\lambda} _ {r _ {0}}) = n\bigl(-\log(1 - \lambda _ {r _ {0}}) + o _ {p}(1)\bigr) \xrightarrow{p} +\infty$ at rate $O _ {p}(n)$! Consequently $\lim _ {n \to \infty}ℙ(\widehat{r} \lt r _ {0}) \le \sum _ {j=0}^{r _ {0}-1}\lim _ {n \to \infty}ℙ(\mathop{\mathrm{LR}}\nolimits(j) \le c _ {m-j, 1-\alpha}) = 0$ (zero asymptotic probability of under-selecting $r _ {0}$!). For $r _ {0} \lt m$, the event $\lbrace\widehat{r} = r _ {0}\rbrace = \bigcap _ {j=0}^{r _ {0}-1}\lbrace\mathop{\mathrm{LR}}\nolimits(j) \gt c _ {m-j, 1-\alpha}\rbrace \cap \lbrace\mathop{\mathrm{LR}}\nolimits(r _ {0}) \le c _ {m-r _ {0}, 1-\alpha}\rbrace$ therefore differs from $\lbrace\mathop{\mathrm{LR}}\nolimits(r _ {0}) \le c _ {m-r _ {0}, 1-\alpha}\rbrace$ by an event of probability $o(1)$, proving $\lim _ {n \to \infty}ℙ(\widehat{r} = r _ {0}) = 1 - \alpha$ and $\lim _ {n \to \infty}ℙ(\widehat{r} \gt r _ {0}) = \alpha$ (while if $r _ {0} = m$, $\lim _ {n \to \infty}ℙ(\widehat{r} = m) = 1$; choosing $\alpha _ {n} \to 0$ with $-n^{-1}\log\alpha _ {n} \to 0$ makes $\widehat{r} \xrightarrow{p} r _ {0}$ fully consistent!). The practical distortion noted in the text for large $m$ is *finite-sample* size distortion (requiring Bartlett or bootstrap corrections when $m p/n$ is non-negligible) and low finite-sample power when $\lambda _ {r _ {0}}$ is close to ${0}$. Also note that if Trend Model 3 is used when $\alpha _ {\perp}^{\prime}a = 0$ may hold, Pantula's (1989) joint $(r, \text{trend})$ intersection principle avoids under-sizing/over-rejecting at $m - r = 1$ (Johansen (1995, Section 12.2)).

**Note.** Provides asymptotic critical values for Johansen's trace test under Trend Models 2, 3, and 4 (Tables 16.6-16.8), the sequential bottom-up rank selection procedure ($r = 0, 1, \dots$ until first non-rejection), the theory-guided specification test alternative, and the Stata `vecrank` command. Section 16.21 Testing for Cointegration in a VECM. Source passage: Ch_16/Ch_16.md, lines 1255-1274, 1295-1314, 1318-1347, 1364-1364; manuscript p. 588-591.

**Note (references).** (1) Johansen, Soren (1995): *Likelihood-Based Inference in Cointegrated Vector Auto-Regressive Models*, Oxford University Press. · [DOI 10.1093/0198774508.001.0001](https://doi.org/10.1093/0198774508.001.0001) (2) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1) (3) Pantula, Sastry G. (1989): “Testing for unit roots in time series data,” *Econometric Theory*, 5, 256-271. · [DOI 10.1017/s0266466600012421](https://doi.org/10.1017/s0266466600012421)

---

[Previous part](part_07.md) · End of [`ch16`](../ch16.md)
