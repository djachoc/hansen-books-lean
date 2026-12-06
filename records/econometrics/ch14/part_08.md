[Econometrics: records](../README.md) / [`ch14`](../ch14.md) / part 8 of 9

### Theorem 14.33

**Depends on:** Definition (14.34 covariance matrix estimators for AR(p)), Theorem 14.30

**Regime.** inherited: Theorem 14.32 as printed (intended: Theorem 14.30, correctly specified AR(p) with MDS errors)

**Delivers.** consistency V_hat ->\_p V of heteroskedasticity-robust covariance matrix estimator (14.48) and asymptotic standard normality of t-ratios (alpha_hat_j - alpha_j)/s(alpha_hat_j) ->\_d N(0,1)

**Statement.**
**Theorem 14.33** Under the assumptions of Theorem 14.32, as $n \rightarrow \infty, \widehat{𝑽} \xrightarrow[p]{ } 𝑽$ and $\left(\widehat{\alpha} _ {j}-\alpha _ {j}\right) / s\left(\widehat{\alpha} _ {j}\right) \xrightarrow[d]{ } \mathrm{N}(0,1)$.

**Referenced equations:**

$$
    \widehat{𝑽}=\widehat{𝑸}^{-1} \widehat{\Sigma} \widehat{𝑸}^{-1} \qquad (14.48)
$$

**Proof.** Not proved in source.

**Note (printed slip).** The statement prints 'Under the assumptions of Theorem 14.32, as $n \rightarrow \infty$, $\widehat{𝑽} \xrightarrow{p} 𝑽$'; read 'Under the assumptions of Theorem 14.30' (correct specification with MDS errors, where $𝑽=𝑸^{-1}\Sigma 𝑸^{-1}$). Under the general dependence assumptions of Theorem 14.32, $\widehat{𝑽}$ in (14.48) is inconsistent for $𝑽=𝑸^{-1}\Omega 𝑸^{-1}$, as stated at the start of Section 14.35.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 14.33): First record TWO essential hypothesis repairs before giving the complete proof: (1) *Source theorem-number slip*: The statement prints "Under the assumptions of Theorem 14.32, ...", which is a misprint for **`Theorem 14.30`** (correctly specified $\mathop{\mathrm{AR}}\nolimits(p)$ with MDS errors $𝔼[e _ t \mid ℱ _ {t-1}] = 0$, strict stationarity, ergodicity, $\sigma^2 \gt 0$, and $𝔼[Y _ t^4] \lt \infty$; under `Theorem 14.32`'s general mixing projection without MDS errors, $\widehat{𝑽}$ converges to $𝑸^{-1}\Sigma 𝑸^{-1} \ne 𝑸^{-1}\Omega 𝑸^{-1}$, so Wald statistics using $\widehat{𝑽}$ do NOT converge to $\chi _ q^2$!). (2) *Implicit positive-definiteness* $\Sigma = 𝔼[X _ t X _ t' e _ t^2] \gt 0$ *(or* $𝑹𝑽𝑹' \gt 0$): Unlike homoskedastic $\Sigma = \sigma^2𝑸 \gt 0$, under conditional heteroskedasticity $\sigma^2 = 𝔼[e _ t^2] \gt 0$ and $𝑸 \gt 0$ do **NOT** automatically imply ${\Sigma \gt 0}$! Explicit counterexample ($p = 1$): let $(\varepsilon _ t) _ {t \in ℤ}$ be a stationary ergodic 3-state Markov chain on $\lbrace-1, 0, 1\rbrace$ that transitions from ${0}$ to ${\pm 1}$ with probability ${1}/2$ each and from ${\pm 1}$ deterministically to ${0}$ (stationary law $(1/4, 1/2, 1/4){}$), and set $Y _ t = e _ t := \varepsilon _ t$ ($\alpha _ 0 = \alpha _ 1 = 0$); then $𝔼[e _ t \mid ℱ _ {t-1}] = 0$, $\sigma^2 = 𝔼[e _ t^2] = 1/2 \gt 0$, $𝑸 = \mathop{\mathrm{diag}}\nolimits(1, 1/2) \gt 0$, and $\vert Y _ t\vert \le 1$, yet $Y _ {t-1}e _ t = \varepsilon _ {t-1}\varepsilon _ t \equiv 0$ identically (whenever $\varepsilon _ {t-1} \ne 0$, $\varepsilon _ t = 0$!), so $\Sigma = \mathop{\mathrm{diag}}\nolimits(1/2, 0)$ is singular and, since $\sum _ t Y _ {t-1}Y _ t \equiv 0$, $\sqrt{n}\thinspace\widehat{\alpha} _ 1 = -\sqrt{n}\thinspace\bar{Y} _ {-1}\bar{Y}/(\overline{Y _ {-1}^2} - \bar{Y} _ {-1}^2) \xrightarrow{p} 0$ has a degenerate limit! Adding ${\Sigma \gt 0}$ (satisfied e.g. whenever $𝔼[e _ t^2 \mid ℱ _ {t-1}] \ge \underline{\sigma}^2 \gt 0$ a.s. or $𝑹𝑸^{-1}\Sigma 𝑸^{-1}𝑹' \gt 0$) makes `Theorem 14.33`(3) exact. *Complete proof*: Under the assumptions of `Theorem 14.30`: (i) For part 1, `Theorem 14.29` gives $\widehat{𝑸} \xrightarrow{p} 𝑸 \gt 0$ and $\widehat{\sigma}^2 \xrightarrow{p} \sigma^2$, so the Continuous Mapping Theorem (`Theorem 6.6`) gives $\widehat{𝑽}^0 = \widehat{𝑸}^{-1}\widehat{\sigma}^2 \xrightarrow{p} 𝑸^{-1}\sigma^2$. (ii) For part 2, write $\widehat{e} _ t = e _ t - d _ n'X _ t$ where $d _ n := \widehat{\alpha} - \alpha \xrightarrow{p} 0$ (`Theorem 14.29`). Expanding $\widehat{e} _ t^2 = e _ t^2 - 2e _ t(X _ t'd _ n) + (X _ t'd _ n)^2$ gives $\widehat{\Sigma} - \frac{1}{n}\sum _ {t=p}^n X _ t X _ t' e _ t^2 = -\frac{2}{n}\sum _ {t=p}^n X _ t X _ t' e _ t (X _ t'd _ n) + \frac{1}{n}\sum _ {t=p}^n X _ t X _ t' (X _ t'd _ n)^2$. Taking the Frobenius norm and applying the triangle and Cauchy-Schwarz inequalities yields $\big\Vert\widehat{\Sigma} - \frac{1}{n}\sum _ {t=p}^n X _ t X _ t' e _ t^2\big\Vert _ F \le 2\Vert d _ n\Vert\big(\frac{1}{n}\sum _ {t=p}^n \Vert X _ t\Vert^3 \vert e _ t\vert\big) + \Vert d _ n\Vert^2 \big(\frac{1}{n}\sum _ {t=p}^n \Vert X _ t\Vert^4\big)$. Since $𝔼[Y _ t^4] \lt \infty$ implies $𝔼\Vert X _ t\Vert^4 \lt \infty$ and $𝔼[e _ t^4] \lt \infty$ (hence $𝔼[\Vert X _ t\Vert^3 \vert e _ t\vert] \le (𝔼\Vert X _ t\Vert^4)^{3/4}(𝔼[e _ t^4])^{1/4} \lt \infty$ by Hölder's inequality `Result (Hölder's Inequality B.31)` and $𝔼\Vert X _ t X _ t' e _ t^2\Vert _ F = 𝔼[\Vert X _ t\Vert^2 e _ t^2] \lt \infty$), the Ergodic Theorem (`Theorem 14.9` via `Theorem 14.5`) gives $\frac{1}{n}\sum _ {t=p}^n X _ t X _ t' e _ t^2 \xrightarrow{p} \Sigma$, $\frac{1}{n}\sum _ {t=p}^n \Vert X _ t\Vert^3 \vert e _ t\vert = O _ p(1)$, and $\frac{1}{n}\sum _ {t=p}^n \Vert X _ t\Vert^4 = O _ p(1)$; since $\Vert d _ n\Vert = o _ p(1)$, $\widehat{\Sigma} \xrightarrow{p} \Sigma$, and `Theorem 6.6` gives $\widehat{𝑽} = \widehat{𝑸}^{-1}\widehat{\Sigma}\widehat{𝑸}^{-1} \xrightarrow{p} 𝑸^{-1}\Sigma 𝑸^{-1} = 𝑽$. (iii) For part 3, let $r : ℝ^{p+1} \to ℝ^q$ be $C^1$ on a neighborhood of $\alpha$ with $r(\alpha) = \theta _ 0$ and full-row-rank Jacobian $𝑹 := \frac{\partial}{\partial \alpha'}r(\alpha) \in ℝ^{q \times (p+1)}$ ($\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le p + 1$), and assume ${\Sigma \gt 0}$ (so $𝑽 = 𝑸^{-1}\Sigma 𝑸^{-1} \gt 0$ and $𝑩 := 𝑹𝑽𝑹' \gt 0$). By `Theorem 14.30` and the Delta Method (`Theorem 6.8`), $Z _ n := \sqrt{n}(r(\widehat{\alpha}) - \theta _ 0) \xrightarrow{d} Z \sim \mathrm{N}(0, 𝑩)$, while continuity of $\alpha \mapsto \frac{\partial}{\partial \alpha'}r(\alpha)$ and part 2 give $\widehat{𝑩} := \widehat{𝑹}\widehat{𝑽}\widehat{𝑹}' \xrightarrow{p} 𝑩 \gt 0$ (invertible w.p.a. 1). By `Theorem 6.7`, $W = Z _ n'\widehat{𝑩}^{-1}Z _ n \xrightarrow{d} Z'𝑩^{-1}Z \sim \chi _ q^2$.

**Note.** Section 14.34 Covariance Matrix Estimation. Source passage: Ch_14/Ch_14.md, lines 1518-1518; manuscript p. 483.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/AutoregressionProjectionLimits.lean#L211-L259). Also: [`theorem_14_33`](../../../lean/Hansen_METRICS/Ch14/RobustAutoregression.lean#L237-L320), [`theorem_14_33_mixing`](../../../lean/Hansen_METRICS/Ch14/RobustAutoregression.lean#L322-L352)

---

### Definition (14.35 HAC and Newey-West covariance matrix estimators)

**Depends on:** Definition (14.13 long-run variance), Definition (14.30 least squares estimator of AR(p) model)

**Statement.**
Under the assumptions of Theorem 14.32 the conventional covariance matrix estimators are inconsistent as they do not capture the serial dependence in the regression scores $X _ {t} e _ {t}$. To consistently estimate the covariance matrix we need an estimator of the long-run variance $\Omega$. The appropriate class of estimators are called **Heteroskedasticity and Autocorrelation Consistent (HAC)** or **Heteroskedasticity and Autocorrelation Robust (HAR)** covariance matrix estimators.

To understand the methods it is helpful to define the vector series $u _ {t}=X _ {t} e _ {t}$ and autocovariance matrices $\Gamma(\ell)=𝔼\left[u _ {t-\ell} u _ {t}^{\prime}\right]$ so that

$$
    \Omega=\sum _ {\ell=-\infty}^{\infty} \Gamma(\ell) .
$$

Since this sum is convergent the autocovariance matrices converge to zero as $\ell \rightarrow \infty$. Therefore $\Omega$ can be approximated by taking a finite sum of autocovariances such as

$$
    \Omega _ {M}=\sum _ {\ell=-M}^{M} \Gamma(\ell) .
$$

The number $M$ is sometimes called the **lag truncation** number. Other authors call it the **bandwidth**. An estimator of $\Gamma(\ell)$ is

$$
    \widehat{\Gamma}(\ell)=\frac{1}{n} \sum _ {1 \leq t-\ell \leq n} \widehat{u} _ {t-\ell} \widehat{u} _ {t}^{\prime}
$$

where $\widehat{u} _ {t}=X _ {t} \widehat{e} _ {t}$. By the ergodic theorem we can show that for any $\ell, \widehat{\Gamma}(\ell) \xrightarrow[p]{ } \Gamma(\ell)$. Thus for any fixed $M$, the estimator

$$
    \widehat{\Omega} _ {M}=\sum _ {\ell=-M}^{M} \widehat{\Gamma}(\ell) \qquad (14.49)
$$

is consistent for $\Omega _ {M}$.

These two deficiencies can be resolved if we amend (14.49) by a weighted sum of autocovariances. Newey and West (1987b) proposed

$$
    \widehat{\Omega} _ {\mathrm{nw}}=\sum _ {\ell=-M}^{M}\left(1-\frac{\vert\ell\vert}{M+1}\right) \widehat{\Gamma}(\ell) . \qquad (14.50)
$$

This is a weighted sum of the autocovariances. Other weight functions can be used; the one in (14.50) is known as the Bartlett kernel ${ }^{7}$. Newey and West (1987b) showed that this estimator has the algebraic property that $\widehat{\Omega} _ {\mathrm{nw}} \geq 0$ (it is positive semi-definite), solving the negative variance problem, and it is also a smooth function of $M$. Thus this estimator solves the two problems described above.

A important practical issue is how to select $M$. One way to think about it is that $M$ impacts the precision of the estimator $\widehat{\Omega} _ {\mathrm{nw}}$ through its bias and variance. Since $\widehat{\Gamma}(\ell)$ is a sample average its variance is $O(1 / n)$ so we expect the variance of $\widehat{\Omega} _ {M}$ to be of order $O(M / n)$. The bias of $\widehat{\Omega} _ {\mathrm{nw}}$ for $\Omega$ is harder to calculate but depends on the rate at which the covariances $\Gamma(\ell)$ decay to zero. Andrews (1991b) found that the $M$ which minimizes the mean squared error of $\widehat{\Omega} _ {\mathrm{nw}}$ satisfies the rate $M=C n^{1 / 3}$ where the constant $C$ depends on the autocovariances. Practical rules to estimate and implement this optimal lag truncation parameter have been proposed by Andrews (1991b) and Newey and West (1994). Andrews' rule for the Newey-West estimator (14.50) can be written as

$$
    M=\left(6 \frac{\rho^{2}}{\left(1-\rho^{2}\right)^{2}}\right)^{1 / 3} n^{1 / 3} \qquad (14.51)
$$

where $\rho$ is a serial correlation parameter. When $u _ {t}$ is scalar, $\rho$ is the first autocorrelation of $u _ {t}$. Andrews suggested using an estimator of $\rho$ to plug into this formula to find $M$. An alternative is to use a default value of $\rho$. For example, if we set $\rho=0.5$ then the Andrews rule is $M=1.4 n^{1 / 3}$, which is a useful benchmark.

**Note (addendum).** Mathematical completion: Three crucial properties of the truncated rectangular estimator $\widehat{\Omega} _ 1$ (14.50) and the Bartlett-kernel Newey-West estimator $\widehat{\Omega} _ {\mathrm{nw}}$ (14.51) must be established for Lean 4 formalization (Newey and West (1987, Theorem 1), Andrews (1991, Theorem 1), Newey and West (1994)): (1) *Note on lower summation index*: In $\mathop{\mathrm{AR}}\nolimits(p)$ estimation residuals $\widehat{e} _ t$ are defined for $t = p, \dots, n$ (or $t = 1, \dots, n$ if $p$ pre-sample lags $Y _ {1-p}, \dots, Y _ 0$ are available, as written in (14.49) $t = 1 + \ell, \dots, n$; in general for residuals on $t = t _ 0, \dots, n$, set $\widehat{u} _ t := X _ t \widehat{e} _ t$ for $t _ 0 \le t \le n$ and $\widehat{u} _ t := 0$ otherwise). (2) *Explicit non-PSD counterexample for truncated* $\widehat{\Omega} _ 1$: Take scalar $p = 0$, $n = 3$, $M = 1$, and zero-sum alternating scores $\widehat{u} _ 1 = 1, \widehat{u} _ 2 = -2, \widehat{u} _ 3 = 1$ (or uncentered $\widehat{u} = (1, -1, 1)'$): for $\widehat{u} = (1, -2, 1)'$ ($\sum _ {t=1}^3 \widehat{u} _ t = 0$!), $\widehat{\Gamma}(0) = \frac{1 + 4 + 1}{3} = 2$ and $\widehat{\Gamma}(1) = \frac{(-2) + (-2)}{3} = -\frac{4}{3}$, giving $\widehat{\Omega} _ 1 = \widehat{\Gamma}(0) + 2\widehat{\Gamma}(1) = 2 - \frac{8}{3} = -\frac{2}{3} \lt 0$, a **strictly negative** variance estimate! (3) *Complete Fejér / moving-block outer-product proof that* $\widehat{\Omega} _ {\mathrm{nw}} \ge 0$ *everywhere* (Newey and West (1987, Theorem 1)): Set $\widehat{u} _ t := 0 \in ℝ^K$ for $t \lt 1$ or $t \gt n$, and for each block index $s \in \lbrace1, \dots, n + M\rbrace$ define the $\text{length-}(M + 1)$ moving block sum $B _ s := \sum _ {j=0}^M \widehat{u} _ {s-j} \in ℝ^K$. Summing the symmetric positive semidefinite outer products $B _ s B _ s' \ge 0$ over $s = 1, \dots, n + M$ and changing variables to $\ell = i - j \in \lbrace-M, \dots, M\rbrace$: for any fixed pair $(t, t - \ell) \in \lbrace1, \dots, n\rbrace^2$ with $\vert\ell\vert \le M$, the product $\widehat{u} _ t \widehat{u} _ {t-\ell}'$ appears in $B _ s B _ s'$ precisely when $s - t \in \lbrace0, \dots, M\rbrace$ AND $s - (t - \ell) \in \lbrace0, \dots, M\rbrace$, i.e., $s \in \lbrace t + \max(0, -\ell), \dots, t + M - \max(0, \ell)\rbrace$, which consists of exactly $(M + 1 - \vert\ell\vert)$ values of $s \in \lbrace1, \dots, n + M\rbrace$! Dividing by $n(M + 1) \gt 0$ yields the exact algebraic identity $\frac{1}{n(M + 1)}\sum _ {s=1}^{n+M} B _ s B _ s' = \frac{1}{n}\sum _ {t=1}^n \widehat{u} _ t \widehat{u} _ t' + \sum _ {\ell=1}^M \big(1 - \frac{\ell}{M + 1}\big)(\widehat{\Gamma}(\ell) + \widehat{\Gamma}(\ell)') = \widehat{\Omega} _ {\mathrm{nw}}$! Hence for every $c \in ℝ^K$, $c'\widehat{\Omega} _ {\mathrm{nw}}c = \frac{1}{n(M+1)}\sum _ {s=1}^{n+M} (c'B _ s)^2 \ge 0$, proving $\widehat{\Omega} _ {\mathrm{nw}}$ is symmetric positive semidefinite for ALL data and ALL integers $M \ge 0$! Finally, because Bartlett's kernel $k _ {\mathrm{BT}}(x) = (1 - \vert x\vert)\mathbb{1} _ {\vert x\vert \le 1}$ has Parzen characteristic exponent $q = 1$ ($\lim _ {x \to 0} \frac{1 - k _ {\mathrm{BT}}(x)}{\vert x\vert} = 1$), its asymptotic bias is $O(M^{-1})$ while its variance is $O(M/n)$; balancing squared bias $M^{-2}$ and variance $M/n$ yields the MSE-optimal bandwidth rate $M \asymp n^{1/3}$ (Andrews (1991, Theorem 1), Newey and West (1994), whereas smooth Parzen / Quadratic Spectral kernels achieve $q = 2$ and $M \asymp n^{1/5}$).

**Note.** Section 14.35 Covariance Matrix Estimation Under General Dependence. Source passage: Ch_14/Ch_14.md, lines 1524-1550, 1558-1564, 1572-1578; manuscript p. 483-485.

**Note (references).** (1) Andrews, Donald W. K. (1991b): “Heteroskedasticity and autocorrelation consistent covariance matrix estimation,” *Econometrica*, 59, 817-858. · [DOI 10.2307/2938229](https://doi.org/10.2307/2938229) (2) Newey, Whitney K. and Kenneth D. West (1987b): “A simple positive semi-definite, heteroskedasticity and autocorrelation consistent covariance matrix,” *Econometrica*, 55, 703-708. · [DOI 10.2307/1913610](https://doi.org/10.2307/1913610) (3) Newey, Whitney K. and Kenneth D. West (1994): “Automatic lag selection in covariance matrix estimation,” *Review of Economic Studies*, 631-654. · [DOI 10.2307/2297912](https://doi.org/10.2307/2297912)

---

### Theorem 14.34

**Depends on:** Definition (14.12 strong mixing and beta-mixing), Definition (14.35 HAC and Newey-West covariance matrix estimators), Theorem 14.32

**Regime.** sum\_{ell=1}^infty alpha(ell)^{1/2-4/r} < infty, lag truncation M -> infty with M^3/n = O(1); inherited: Theorem 14.32

**Delivers.** consistency Omega_hat_nw ->\_p Omega of the Newey-West long-run covariance matrix estimator (14.50)

**Statement.**
**Theorem 14.34** Under the assumptions of Theorem 14.32 plus $\sum _ {\ell=1}^{\infty} \alpha(\ell)^{1 / 2-4 / r}\lt\infty$, if $M \rightarrow \infty$ yet $M^{3} / n=O(1)$, then as $n \rightarrow \infty, \widehat{\Omega} _ {\mathrm{nw}} \xrightarrow[p]{ } \Omega$.

**Referenced equations:**

$$
    \widehat{\Omega} _ {\mathrm{nw}}=\sum _ {\ell=-M}^{M}\left(1-\frac{\vert\ell\vert}{M+1}\right) \widehat{\Gamma}(\ell) . \qquad (14.50)
$$

**Proof.** Not proved in source. The book says: "Sufficient conditions were established by B. E. Hansen (1992)."

**Note (addendum).** Mathematical completion (omitted proof of Theorem 14.34): Note two exact hypothesis points before giving the complete self-contained proof (Newey and West (1987, Theorem 2), Hansen (1992, Theorem 1), Davidson (1994, Theorem 25.3)): (i) The summability condition $\sum _ {\ell=1}^\infty \alpha _ Y(\ell)^{1/2 - 4/r} \lt \infty$ requires $\frac{1}{2} - \frac{4}{r} \gt 0$, i.e., $r \gt 8$ (matching `Theorem 14.13`(3) at $p = 2$ on fourth-order products in $L^{r/4}$ with $r/4 \gt 2$, where $\frac{1}{2} - \frac{1}{r/4} = \frac{1}{2} - \frac{4}{r} \gt 0$). (ii) As in `Theorem 14.32`, when $p \ge 1$ invertibility of $𝑸 = 𝔼[X _ t X _ t'] \gt 0$ requires $\sigma _ {\mathrm{Wold}}^2 \gt 0$ (`Theorem 14.27`), and for $\mathop{\mathrm{AR}}\nolimits(p)$ without pre-sample lags the sample autocovariance sum starts at $t = p + \ell$ (an $O(M p/n) = o(1)$ boundary shift). *Complete proof*: Assume $(Y _ t) _ {t \in ℤ}$ is strictly stationary with $\sigma _ {\mathrm{Wold}}^2 \gt 0$, $𝔼\vert Y _ t\vert^r \lt \infty$ ($r \gt 8$), $\sum _ {\ell=1}^\infty \alpha _ Y(\ell)^{1/2 - 4/r} \lt \infty$, $M = M _ n \to \infty$, and $M^2/n \to 0$ (hence $M/\sqrt{n} \to 0$ and $M/n \to 0$). Since $\alpha _ Y(\ell) \le 1/4 \lt 1$, we have $\alpha _ Y(\ell)^{1 - 4/r} \le \alpha _ Y(\ell)^{1/2 - 4/r}$, so all hypotheses of `Theorem 14.32` hold: $\widehat{𝑸} \xrightarrow{p} 𝑸 \gt 0$, $\sqrt{n}(\widehat{\alpha} - \alpha) = O _ p(1)$, and $u _ t := X _ t e _ t$ is strictly stationary and ergodic (`Theorem 14.8`, `Theorem 14.5`) with $𝔼[u _ t] = 0$, $\Vert u _ 0\Vert _ {r/2} \le \Vert X _ 0\Vert _ r \Vert e _ 0\Vert _ r \lt \infty$ ($r/2 \gt 4$), $\alpha _ u(\ell) \le \alpha _ Y(\ell - p)$ for $\ell \gt p$ (`Theorem 14.12`), and $\sum _ {\ell=-\infty}^\infty \Vert\Gamma(\ell)\Vert _ F \lt \infty$ where $\Gamma(\ell) := 𝔼[u _ t u _ {t-\ell}']$. Set $w _ {\ell M} := 1 - \frac{\ell}{M + 1} \in (0, 1]$ ($0 \le \ell \le M$), define the infeasible true-score estimator $\widetilde{\Omega} _ {\mathrm{nw}} := \widetilde{\Gamma}(0) + \sum _ {\ell=1}^M w _ {\ell M}(\widetilde{\Gamma}(\ell) + \widetilde{\Gamma}(\ell)')$ with $\widetilde{\Gamma}(\ell) := \frac{1}{n}\sum _ {t=p+\ell}^n u _ t u _ {t-\ell}'$, and decompose $\widehat{\Omega} _ {\mathrm{nw}} - \Omega = (𝔼[\widetilde{\Omega} _ {\mathrm{nw}}] - \Omega) + (\widetilde{\Omega} _ {\mathrm{nw}} - 𝔼[\widetilde{\Omega} _ {\mathrm{nw}}]) + (\widehat{\Omega} _ {\mathrm{nw}} - \widetilde{\Omega} _ {\mathrm{nw}})$: (1) *Deterministic kernel bias* $𝔼[\widetilde{\Omega} _ {\mathrm{nw}}] - \Omega \to 0$: For each fixed $\ell \in ℤ$, $\big(1 - \frac{\vert\ell\vert}{M + 1}\big)\frac{n - p - \vert\ell\vert + 1}{n}\mathbb{1} _ {\lbrace\vert\ell\vert \le M\rbrace} \to 1$ as $M \to \infty$ and $M/n \to 0$, with summands dominated by $\Vert\Gamma(\ell)\Vert _ F$ ($\sum _ {\ell \in ℤ} \Vert\Gamma(\ell)\Vert _ F \lt \infty$), so Dominated Convergence gives $\Vert 𝔼[\widetilde{\Omega} _ {\mathrm{nw}}] - \Omega\Vert _ F \to 0$. (2) *Uniform* $L^2$ *fluctuation bound* $\widetilde{\Omega} _ {\mathrm{nw}} - 𝔼[\widetilde{\Omega} _ {\mathrm{nw}}] \xrightarrow{p} 0$: Fix $\ell \in \lbrace0, \dots, M\rbrace$ and indices $a, b \in \lbrace1, \dots, p + 1\rbrace$, and set $Z _ {t,\ell} := u _ {t,a}u _ {t-\ell,b} - \Gamma _ {ab}(\ell)$, which is zero-mean, strictly stationary, and in $L^q$ for $q := r/4 \gt 2$ with $\Vert Z _ {t,\ell}\Vert _ q \le 2\Vert u _ 0\Vert _ {r/2}^2 =: C _ 0 \lt \infty$. Bound $\sum _ {k=0}^\infty \vert 𝔼[Z _ {t,\ell}Z _ {t-k,\ell}]\vert$ uniformly in $\ell$: at $k = 0$, $𝔼[Z _ {t,\ell}^2] \le C _ 0^2$; for $k \ge \ell + 1$, $Z _ {t,\ell} \in ℱ _ {u,t-\ell}^\infty$ and $Z _ {t-k,\ell} \in ℱ _ {u,-\infty}^{t-k}$ are separated by gap $m = k - \ell \ge 1$, so Davydov's inequality `Theorem 14.13`(2) with exponents $(q, q)$ gives $\vert 𝔼[Z _ {t,\ell}Z _ {t-k,\ell}]\vert \le 8C _ 0^2 \alpha _ u(k - \ell)^{1 - 8/r}$, whose sum over $k \ge \ell + 1$ is bounded by $8C _ 0^2 \sum _ {m=1}^\infty \alpha _ u(m)^{1 - 8/r} \le 8C _ 0^2 \sum _ {m=1}^\infty \alpha _ u(m)^{1/2 - 4/r} \lt \infty$ (since $1 - \frac{8}{r} = 2\big(\frac{1}{2} - \frac{4}{r}\big) \gt \frac{1}{2} - \frac{4}{r} \gt 0$ and $\alpha _ u(m) \le 1/4 \lt 1$). For the intermediate range $1 \le k \le \ell$, expand the four-product as $𝔼[Z _ {t,\ell}Z _ {t-k,\ell}] = \mathop{\mathrm{cov}}\nolimits(u _ {t,a}u _ {t-k,a}, u _ {t-\ell,b}u _ {t-\ell-k,b}) + \Gamma _ {aa}(k)\Gamma _ {bb}(k) - \Gamma _ {ab}(\ell)^2$: (a) for $1 \le k \le \ell - 1$, $u _ {t,a}u _ {t-k,a} \in ℱ _ {u,t-k}^\infty$ and $u _ {t-\ell,b}u _ {t-\ell-k,b} \in ℱ _ {u,-\infty}^{t-\ell}$ are separated by $\ell - k \ge 1$, so `Theorem 14.13`(2) bounds their covariance by $8\Vert u _ 0\Vert _ {r/2}^4 \alpha _ u(\ell - k)^{1 - 8/r}$ (and by $2\Vert u _ 0\Vert _ 4^4$ at $k = \ell$); (b) by `Theorem 14.13`(2) on $(u _ {t,a}, u _ {t-k,a})$, $\vert\Gamma _ {aa}(k)\vert \le 8\Vert u _ 0\Vert _ {r/2}^2 \alpha _ u(k)^{1 - 4/r}$, so $\sum _ {k=1}^\ell \vert\Gamma _ {aa}(k)\Gamma _ {bb}(k)\vert \le 64\Vert u _ 0\Vert _ {r/2}^4 \sum _ {k=1}^\infty \alpha _ u(k)^{2 - 8/r} \lt \infty$; (c) $\sum _ {k=1}^\ell \Gamma _ {ab}(\ell)^2 = \ell \Gamma _ {ab}(\ell)^2 \le 64\Vert u _ 0\Vert _ {r/2}^4 \ell \alpha _ u(\ell)^{2 - 8/r} \le 128\Vert u _ 0\Vert _ {r/2}^4 \sum _ {j=1}^\infty \alpha _ u(j)^{1/2 - 4/r} \lt \infty$ because $\alpha _ u(j)^{1/2 - 4/r}$ is non-increasing and summable so $\ell \alpha _ u(\ell)^{1/2 - 4/r} \le 2\sum _ {j=\lfloor \ell/2 \rfloor}^\ell \alpha _ u(j)^{1/2 - 4/r}$. Hence there exists $C _ \ast \lt \infty$ independent of $\ell$ and $n$ such that $𝔼\Vert\widetilde{\Gamma}(\ell) - 𝔼[\widetilde{\Gamma}(\ell)]\Vert _ F^2 \le \frac{C _ \ast}{n}$ for all $0 \le \ell \le M$, and Minkowski's inequality across the ${2}M + 1$ lags yields $\big(𝔼\Vert\widetilde{\Omega} _ {\mathrm{nw}} - 𝔼[\widetilde{\Omega} _ {\mathrm{nw}}]\Vert _ F^2\big)^{1/2} \le \frac{(2M + 1)\sqrt{C _ \ast}}{\sqrt{n}} = O\big(\frac{M}{\sqrt{n}}\big) \to 0$! (3) *Generated-residual error* $\widehat{\Omega} _ {\mathrm{nw}} - \widetilde{\Omega} _ {\mathrm{nw}} \xrightarrow{p} 0$: Substituting $\widehat{u} _ t = u _ t - X _ t X _ t' d _ n$ with $d _ n := \widehat{\alpha} - \alpha = O _ p(n^{-1/2})$ bounds $\Vert\widehat{\Gamma}(\ell) - \widetilde{\Gamma}(\ell)\Vert _ F \le 2\Vert d _ n\Vert\big(\frac{1}{n}\sum _ {t=p}^n \Vert X _ t\Vert^4\big)^{1/2}\big(\frac{1}{n}\sum _ {t=p}^n \Vert X _ t\Vert^2 e _ t^2\big)^{1/2} + \Vert d _ n\Vert^2 \big(\frac{1}{n}\sum _ {t=p}^n \Vert X _ t\Vert^4\big) = O _ p(n^{-1/2})$ uniformly in $0 \le \ell \le M$ (by the Ergodic Theorem `Theorem 14.9` since $𝔼\Vert X _ 0\Vert^4 \lt \infty$ and $𝔼[\Vert X _ 0\Vert^2 e _ 0^2] \le \Vert X _ 0\Vert _ 4^2 \Vert e _ 0\Vert _ 4^2 \lt \infty$); summing over ${2}M + 1$ lags gives $\Vert\widehat{\Omega} _ {\mathrm{nw}} - \widetilde{\Omega} _ {\mathrm{nw}}\Vert _ F = O _ p(M/\sqrt{n}) = o _ p(1)$. Thus $\widehat{\Omega} _ {\mathrm{nw}} \xrightarrow{p} \Omega$, and `Theorem 6.6` concludes $\widehat{𝑽} _ {\mathrm{nw}} = \widehat{𝑸}^{-1}\widehat{\Omega} _ {\mathrm{nw}}\widehat{𝑸}^{-1} \xrightarrow{p} 𝑸^{-1}\Omega 𝑸^{-1} = 𝑽$.

**Note.** Section 14.35 Covariance Matrix Estimation Under General Dependence. Source passage: Ch_14/Ch_14.md, lines 1568-1568; manuscript p. 484.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (1992): “Consistent covariance matrix estimation for depenendent heterogenous processes,” *Econometrica*, 60, 967-972. · [DOI 10.2307/2951575](https://doi.org/10.2307/2951575) (3) Newey, Whitney K. and Kenneth D. West (1987b): “A simple positive semi-definite, heteroskedasticity and autocorrelation consistent covariance matrix,” *Econometrica*, 55, 703-708. · [DOI 10.2307/1913610](https://doi.org/10.2307/1913610)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/NeweyWestHAC.lean#L27-L84)

---

### Procedure (14.36 test for no serial correlation)

**Depends on:** Definition 14.4, Definition (14.25 AR(p) process and companion matrix), Definition (14.30 least squares estimator of AR(p) model), Definition (14.34 covariance matrix estimators for AR(p)), Theorem 14.30, Theorem 14.33

**Statement.**
In some cases it may be of interest to test the hypothesis that the series $Y _ {t}$ is serially uncorrelated against the alternative that it is serially correlated. There have been many proposed tests of this hypothesis. The most appropriate is based on the least squares regression of an AR(p) model. Take the model

$$
    Y _ {t}=\alpha _ {0}+\alpha _ {1} Y _ {t-1}+\alpha _ {2} Y _ {t-2}+\cdots+\alpha _ {p} Y _ {t-p}+e _ {t}
$$

with $e _ {t}$ a MDS. In this model the series $Y _ {t}$ is serially uncorrelated if the slope coefficients are all zero. Thus the hypothesis of interest is

$$
    \begin{aligned}
    & ℍ _ {0}: \alpha _ {1}=\cdots=\alpha _ {p}=0 \cr
    & ℍ _ {1}: \alpha _ {j} \neq 0 \text { for some } j \geq 1 .
    \end{aligned}
$$

The test can be implemented by a Wald or F test. Estimate the AR(p) model by least squares. Form the Wald or F statistic using the variance estimator (14.48). (The Newey-West estimator should not be used as there is no serial correlation under the null hypothesis.) Accept the hypothesis if the test statistic is smaller than a conventional critical value (or if the p-value exceeds the significance level) and reject the hypothesis otherwise.

Implementation of this test requires a choice of autoregressive order $p$. This choice affects the power of the test. A sufficient number of lags should be included so to pick up potential serial correlation patterns but not so many that the power of the test is diluted. A reasonable choice in many applications is to set $p$ to equals $s$, the seasonal periodicity. Thus include four lags for quarterly data or twelve lags for monthly data.

**Referenced equations:**

$$
    \widehat{𝑽}=\widehat{𝑸}^{-1} \widehat{\Sigma} \widehat{𝑸}^{-1} \qquad (14.48)
$$

**Note (addendum).** Mathematical completion: Under strict stationarity, ergodicity, $\mathop{\mathrm{var}}\nolimits[Y _ t] \gt 0$, and $𝔼[Y _ t^4] \lt \infty$, testing $\alpha _ 1 = 0$ in the $\mathop{\mathrm{AR}}\nolimits(1)$ linear projection $Y _ t = \alpha _ 0 + \alpha _ 1 Y _ {t-1} + e _ t$ (or jointly $\alpha _ 1 = \cdots = \alpha _ k = 0$ in an $\mathop{\mathrm{AR}}\nolimits(k)$ linear projection via the $k$-restriction Wald statistic $W = n\widehat{\alpha} _ {1:k}'\widehat{𝑽} _ {1:k}^{-1}\widehat{\alpha} _ {1:k}$) requires distinguishing two null hypotheses in Lean 4: (1) Under the *martingale difference null* $ℍ _ 0^{\mathrm{MDS}} : 𝔼[Y _ t - \mu \mid ℱ _ {t-1}] = 0$ (which permits ARCH/GARCH conditional heteroskedasticity, e.g., asset returns), $Y _ t = \mu + e _ t$ satisfies `Theorem 14.30` and `Theorem 14.33` (assuming $\Sigma = 𝔼[X _ t X _ t' e _ t^2] \gt 0$), so the heteroskedasticity-robust $t$-statistic $t = \widehat{\alpha} _ 1 / s(\widehat{\alpha} _ 1) \xrightarrow{d} \mathrm{N}(0, 1)$ and Wald statistic $W \xrightarrow{d} \chi _ k^2$ (with $F = W/k \xrightarrow{d} \chi _ k^2/k$), whereas homoskedastic Box-Pierce / Ljung-Box statistics $n\sum _ {j=1}^k \widehat{\rho}(j)^2$ over-reject because $\mathop{\mathrm{var}}\nolimits(\sqrt{n}\widehat{\rho}(j)) = \frac{𝔼[(Y _ t - \mu)^2(Y _ {t-j} - \mu)^2]}{\gamma(0)^2} \ne 1$ under ARCH effects (Diebold (1986)). (2) Under the weaker *white-noise uncorrelatedness null* $ℍ _ 0^{\mathrm{WN}} : \gamma(1) = \cdots = \gamma(k) = 0$ without MDS structure (`Example (14.10 serially uncorrelated non-MDS)`), $X _ t e _ t$ can be serially correlated so Newey-West HAC covariance estimation (`Theorem 14.34` under $r \gt 8$) is required.

**Note.** Section 14.36 Testing the Hypothesis of No Serial Correlation. Source passage: Ch_14/Ch_14.md, lines 1582-1599; manuscript p. 485.

**Note (references).** (1) Diebold, Francis X. (1986): “Testing for serial correlation in the presence of ARCH,” *Proceedings of the American Statistical Association, Business and Economic Statistics Section*, 323-328. · No DOI, ISBN or JSTOR identifier found.

---

### Procedure (14.37 test for omitted serial correlation in AR(p))

**Depends on:** Definition 14.7, Definition (14.25 AR(p) process and companion matrix), Definition (14.30 least squares estimator of AR(p) model), Definition (14.34 covariance matrix estimators for AR(p))

**Statement.**
Take the AR(p) model

$$
    Y _ {t}=\alpha _ {0}+\alpha _ {1} Y _ {t-1}+\alpha _ {2} Y _ {t-2}+\cdots+\alpha _ {p} Y _ {t-p}+u _ {t} . \qquad (14.52)
$$

The null hypothesis is that $u _ {t}$ is serially uncorrelated and the alternative hypothesis is that it is serially correlated. We can model the latter as a mean-zero autoregressive process

$$
    u _ {t}=\theta _ {1} u _ {t-1}+\cdots+\theta _ {q} u _ {t-q}+e _ {t} . \qquad (14.53)
$$

The hypothesis is

$$
    \begin{aligned}
    & ℍ _ {0}: \theta _ {1}=\cdots=\theta _ {q}=0 \cr
    & ℍ _ {1}: \theta _ {j} \neq 0 \text { for some } j \geq 1 .
    \end{aligned}
$$

Thus testing the null hypothesis of an AR(p) (14.52) against the alternative that the error is an AR(1) is equivalent to testing an AR(p) against an AR(p+1). The latter test is implemented as a t test on the coefficient on $Y _ {t-p-1}$.

More generally, testing the null hypothesis of an AR(p) (14.52) against the alternative that the error is an AR(q) is equivalent to testing that $Y _ {t}$ is an AR(p) against the alternative that $Y _ {t}$ is an AR(p+q). The latter test is implemented as a Wald (or F) test on the coefficients on $Y _ {t-p-1}, \ldots, Y _ {t-p-q}$. If the statistic is smaller than the critical values (or the p-value is larger than the significance level) then we reject the hypothesis that the AR(p) is correctly specified in favor of the alternative that there is omitted serial correlation. Otherwise we accept the hypothesis that the AR(p) model is correctly specified.

**Proof.**
An easier solution is to re-write (14.52)-(14.53) as a higher-order autoregression so that we can use a standard test statistic. To illustrate how this works take the case $q=1$. Take (14.52) and lag the equation once:

$$
    Y _ {t-1}=\alpha _ {0}+\alpha _ {1} Y _ {t-2}+\alpha _ {2} Y _ {t-3}+\cdots+\alpha _ {p} Y _ {t-p-1}+u _ {t-1} .
$$

Multiply this by $\theta _ {1}$ and subtract from (14.52) to find

$$
    \begin{aligned}
    Y _ {t}-\theta _ {1} Y _ {t-1} & =\alpha _ {0}+\alpha _ {1} Y _ {t-1}+\alpha _ {2} Y _ {t-2}+\cdots+\alpha _ {p} Y _ {t-p}+u _ {t} \cr
    & -\theta _ {1} \alpha _ {0}-\theta _ {1} \alpha _ {1} Y _ {t-2}-\theta _ {1} \alpha _ {2} Y _ {t-3}-\cdots-\theta _ {1} \alpha _ {p} Y _ {t-p-1}-\theta _ {1} u _ {t-1}
    \end{aligned}
$$

or

$$
    Y _ {t}=\alpha _ {0}\left(1-\theta _ {1}\right)+\left(\alpha _ {1}+\theta _ {1}\right) Y _ {t-1}+\left(\alpha _ {2}-\theta _ {1} \alpha _ {1}\right) Y _ {t-2}+\cdots-\theta _ {1} \alpha _ {p} Y _ {t-p-1}+e _ {t} .
$$

This is an AR(p+1). It simplifies to an AR(p) when $\theta _ {1}=0$. Thus $ℍ _ {0}$ is equivalent to the restriction that the coefficient on $Y _ {t-p-1}$ is zero.

Another way of deriving the test is as follows. Write (14.52) and (14.53) using lag operator notation $\alpha(\mathrm{L}) Y _ {t}=\alpha _ {0}+u _ {t}$ with $\theta(\mathrm{L}) u _ {t}=e _ {t}$. Applying the operator $\theta(\mathrm{L})$ to the first equation we obtain $\theta(\mathrm{L}) \alpha(\mathrm{L}) Y _ {t}=$ $\alpha _ {0}^{\ast}+e _ {t}$ where $\alpha _ {0}^{\ast}=\theta(1) \alpha _ {0}$. The product $\theta(\mathrm{L}) \alpha(\mathrm{L})$ is a polynomial of order $p+q$ so $Y _ {t}$ is an AR(p+q).

**Note (printed slip).** The decision rule prints 'If the statistic is smaller than the critical values (or the p-value is larger than the significance level) then we reject the hypothesis ... Otherwise we accept'; reverse 'reject' and 'accept' (reject the null hypothesis of correct AR(p) specification when the Wald or F statistic exceeds the critical value, or equivalently when the p-value is smaller than the significance level).

**Note (addendum).** Mathematical completion: Augmenting the $\mathop{\mathrm{AR}}\nolimits(p)$ model to an $\mathop{\mathrm{AR}}\nolimits(p + m)$ regression $Y _ t = \alpha _ 0 + \sum _ {j=1}^{p+m} \alpha _ j Y _ {t-j} + u _ t$ and computing the heteroskedasticity-robust Wald statistic $W$ (or $F = W/m$) for $ℍ _ 0 : \alpha _ {p+1} = \cdots = \alpha _ {p+m} = 0$ has an exact asymptotic $\chi _ m^2$ null distribution by `Theorem 14.30` and `Theorem 14.33` whenever $(Y _ t)$ is a causal stationary ergodic $\mathop{\mathrm{AR}}\nolimits(p)$ process with MDS innovations $𝔼[e _ t \mid ℱ _ {t-1}] = 0$, $𝔼[Y _ t^4] \lt \infty$, and $𝔼[X _ {t,p+m}X _ {t,p+m}' e _ t^2] \gt 0$ (where $X _ {t,p+m} := (1, Y _ {t-1}, \dots, Y _ {t-p-m})'$). Crucially, as proved by Durbin (1970), Breusch (1978), and Godfrey (1978), one CANNOT validly test serial correlation in $\mathop{\mathrm{AR}}\nolimits(p)$ residuals $\widehat{e} _ t$ by regressing $\widehat{e} _ t$ on $(\widehat{e} _ {t-1}, \dots, \widehat{e} _ {t-m})$ alone without also including the $\mathop{\mathrm{AR}}\nolimits(p)$ regressors $(1, Y _ {t-1}, \dots, Y _ {t-p})$, because $\widehat{e} _ t = e _ t - X _ t'(\widehat{\alpha} - \alpha)$ contains estimation error $\sqrt{n}(\widehat{\alpha} - \alpha)$ that is correlated with lagged residuals $\widehat{e} _ {t-j}$ ($X _ {t-j}$ is not orthogonal to $Y _ {t-1}, \dots, Y _ {t-p}$!), shrinking the asymptotic variance of $n^{-1/2}\sum _ t \widehat{e} _ t \widehat{e} _ {t-1}$ strictly below $\sigma^4$ (e.g., to $\sigma^4(1 - \alpha _ 1^2)$ in homoskedastic $\mathop{\mathrm{AR}}\nolimits(1){}$); lag augmentation (or the auxiliary regression in `Procedure (14.45 test for serial correlation in AR-DL models)`) automatically accounts for $\widehat{\alpha}$'s projection effect.

**Note.** Equivalence of the AR(p) model with AR(q) errors (14.52)-(14.53) to an AR(p+q) model with zero restrictions on the last q lags is derived in Section 14.37 both by lagging and subtracting (for q=1) and by multiplying lag polynomials. Section 14.37 Testing for Omitted Serial Correlation. Source passage: Ch_14/Ch_14.md, lines 1605-1624, 1651-1653; proof lines 1628-1649, 1655-1655; manuscript p. 485-487.

**Note (references).** (1) Breusch, Trevor S. (1978): “Testing for autocorrelation in dynamic linear models,” *Australian Economic Papers*, 17, 334-355. · [DOI 10.1111/j.1467-8454.1978.tb00635.x](https://doi.org/10.1111/j.1467-8454.1978.tb00635.x) (2) Durbin, James (1970): “Testing for serial correlation in least-squares regression when some of the regressors are lagged dependent variables,” *Econometrica*, 38, 410-421. · [DOI 10.2307/1909547](https://doi.org/10.2307/1909547) (3) Godfrey, Leslie G. (1978): “Testing for higher order serial correlation in regression equations when the regressors include lagged dependent variables,” *Econometrica*, 46, 1303-1310. · [DOI 10.2307/1913830](https://doi.org/10.2307/1913830)

---

### Definition (14.38 AIC for autoregressive order selection)

**Depends on:** Definition (14.30 least squares estimator of AR(p) model)

**Statement.**
A good choice is to minimize the Akaike information criterion (AIC)

$$
    \mathop{\mathrm{AIC}}\nolimits(p)=n \log \widehat{\sigma}^{2}(p)+2 p
$$

where $\widehat{\sigma}^{2}(p)$ is the estimated residual variance from an AR(p). The AIC is a penalized version of the Gaussian log-likelihood function for the estimated regression model. It is an estimator of the divergence between the fitted model and the true conditional density (see Section 28.4). By selecting the model with the smallest value of the AIC you select the model with the smallest estimated divergence - the highest estimated fit between the estimated and true densities.

The AIC is also a monotonic transformation of an estimator of the one-step-ahead forecast mean squared error. Thus selecting the model with the smallest value of the AIC you are selecting the model with the smallest estimated forecast error.

One possible hiccup in computing the AIC criterion for multiple models is that the sample size available for estimation changes as $p$ changes. (If you increase $p$, you need more initial conditions.) This renders AIC comparisons inappropriate. The same sample - the same number of observations - should be used for estimation of all models. This is because AIC is a penalized likelihood, and if the samples are different then the likelihoods are not the same. The appropriate remedy is to fix a upper value $\bar{p}$, and then reserve the first $\bar{p}$ as initial conditions. Then estimate the models AR(1), AR(2), ..., AR($\bar{p}$) on this (unified) sample.

The AIC of an estimated regression model can be displayed in Stata by using the `estimates stats` command.

**Note (addendum).** Mathematical completion: Two precision points are essential when comparing $\mathop{\mathrm{AIC}}\nolimits(p) = n\log\widehat{\sigma}^2(p) + 2(p + 1)$ across candidate orders $p \in \lbrace0, 1, \dots, \bar{p}\rbrace$: (1) *Common estimation sample*: All candidate models $p \in \lbrace0, \dots, \bar{p}\rbrace$ MUST be estimated on the identical post-initial sample $t = \bar{p} + 1, \dots, n$ (effective sample size $N = n - \bar{p}$, with $\widehat{\sigma}^2(p) = N^{-1}\sum _ {t=\bar{p}+1}^n \widehat{e} _ {t,p}^2 \gt 0$); if each $\mathop{\mathrm{AR}}\nolimits(p)$ dropped only $p$ initial observations, $n\log\widehat{\sigma}^2(p)$ would compare likelihoods across different sample sizes and data points! On a common sample, nested OLS projection guarantees $\widehat{\sigma}^2(p + 1) \le \widehat{\sigma}^2(p)$. (2) *Asymptotic selection vs prediction optimality*: If the true data-generating process is a finite-order causal $\mathop{\mathrm{AR}}\nolimits(p _ 0)$ ($0 \le p _ 0 \lt \bar{p}$), $\mathop{\mathrm{AIC}}\nolimits$ is **not** model-selection consistent: because $N\log(\widehat{\sigma}^2(p _ 0)/\widehat{\sigma}^2(p)) \xrightarrow{d} \chi _ {p - p _ 0}^2$ for $p \gt p _ 0$, $\lim _ {n \to \infty} ℙ(\mathop{\mathrm{AIC}}\nolimits(p _ 0 + 1) \lt \mathop{\mathrm{AIC}}\nolimits(p _ 0)) = ℙ(\chi _ 1^2 \gt 2) \approx 0.1573 \gt 0$ (Shibata (1976)), so $\widehat{p} _ {\mathrm{AIC}}$ asymptotically never underfits ($ℙ(\widehat{p} _ {\mathrm{AIC}} \lt p _ 0) \to 0$) but overfits with positive probability, whereas Shibata (1980) proved $\mathop{\mathrm{AIC}}\nolimits$ is asymptotically mean-square forecast efficient when the true process is a genuinely infinite-order $\mathop{\mathrm{AR}}\nolimits(\infty)$ (by contrast, Schwarz's $\mathop{\mathrm{BIC}}\nolimits(p) = N\log\widehat{\sigma}^2(p) + (\log N)(p + 1)$ satisfies $ℙ(\widehat{p} _ {\mathrm{BIC}} = p _ 0) \to 1$ for finite $p _ 0$, Hannan and Quinn (1979)).

**Note.** Section 14.38 Model Selection. Source passage: Ch_14/Ch_14.md, lines 1663-1675; manuscript p. 487.

**Note (references).** (1) Hannan, Edward J. and Barry G. Quinn (1979): “The determination of the order of an autoregression,” *Journal of the Royal Statistical Society: Series B*, 41, 190-195. · [DOI 10.1111/j.2517-6161.1979.tb01072.x](https://doi.org/10.1111/j.2517-6161.1979.tb01072.x) (2) Shibata, Ritei (1976): “Selection of the order of an autoregressive model by Akaike’s information criterion,” *Biometrika*, 63, 117-126. · [DOI 10.1093/biomet/63.1.117](https://doi.org/10.1093/biomet/63.1.117) (3) Shibata, Ritei (1980): “Asymptotically efficient selection of the order of the model for estimating parameters of a linear process,” *The Annals of Statistics*, 8, 147-164. · [DOI 10.1214/aos/1176344897](https://doi.org/10.1214/aos/1176344897)

---

### Definition (14.40 linear time series regression model and OLS estimator)

**Depends on:** none

**Statement.**
Let ( $Y _ {t}, X _ {t}$ ) be paired observations with $Y _ {t}$ the dependent variable and $X _ {t}$ a vector of regressors including an intercept. The regressors can contain lagged $Y _ {t}$ so this framework includes the autoregressive model as a special case. A linear regression model takes the form

$$
    Y _ {t}=X _ {t}^{\prime} \beta+e _ {t} . \qquad (14.54)
$$

The coefficient vector is defined by projection and therefore equals

$$
    \beta=\left(𝔼\left[X _ {t} X _ {t}^{\prime}\right]\right)^{-1} 𝔼\left[X _ {t} Y _ {t}\right] . \qquad (14.55)
$$

The error $e _ {t}$ is defined by (14.54) and thus its properties are determined by that relationship. Implicitly the model assumes that the variables have finite second moments and $𝔼\left[X _ {t} X _ {t}^{\prime}\right]\gt0$, otherwise the model is not uniquely defined and a regressor could be eliminated. By the property of projection the error is uncorrelated with the regressors $𝔼\left[X _ {t} e _ {t}\right]=0$.

The least squares estimator of $\beta$ is

$$
    \widehat{\beta}=\left(\sum _ {t=1}^{n} X _ {t} X _ {t}^{\prime}\right)^{-1}\left(\sum _ {t=1}^{n} X _ {t} Y _ {t}\right) .
$$

**Note (addendum).** Mathematical completion: For paired observations $(Y _ t, X _ t) \in ℝ \times ℝ^k$ on $(\Omega, ℱ, ℙ)$, well-posedness of the population linear projection vector $\beta = (𝔼[X _ t X _ t'])^{-1}𝔼[X _ t Y _ t]$ in (14.55) requires covariance stationarity of $(Y _ t, X _ t')'$ (specifically $𝔼[Y _ t^2] \lt \infty$, $𝔼\Vert X _ t\Vert^2 \lt \infty$, and time-invariance of $𝑸 := 𝔼[X _ t X _ t']$ and $𝔼[X _ t Y _ t]$) together with positive definiteness $𝑸 \gt 0$. By finite-dimensional Hilbert-space projection, $e _ t = Y _ t - X _ t'\beta$ satisfies contemporaneous orthogonality $𝔼[X _ t e _ t] = 0$ and $𝔼[e _ t^2] = 𝔼[Y _ t^2] - \beta'𝑸\beta \lt \infty$, while in finite samples $\widehat{\beta}$ exists uniquely on $\lbrace\det(\sum _ {t=1}^n X _ t X _ t') \gt 0\rbrace$; note that unless $𝔼[e _ t \mid X _ 1, \dots, X _ n] = 0$ (strict exogeneity), $\widehat{\beta}$ is generally biased in finite samples even when consistent (`Theorem 14.35`).

**Note.** Section 14.40 Time Series Regression Models. Source passage: Ch_14/Ch_14.md, lines 1748-1766; manuscript p. 489-490.

---

### Theorem 14.35

**Depends on:** Definition 14.2, Definition 14.4, Definition (14.7 ergodicity), Definition (14.9 information set and conditional expectation), Definition (14.12 strong mixing and beta-mixing), Definition (14.13 long-run variance), Definition (14.40 linear time series regression model and OLS estimator), Theorem 14.9, Theorem 14.11, Theorem 14.15, Theorem 14.32

**Regime.** strictly stationary and ergodic (Y_t, X_t) with finite second moments and Q = E[X_t X_t'] > 0; plus either (a) MDS error E[e_t &#124; F\_{t-1}] = 0 with (e\_{t-1}, X_t) adapted to F\_{t-1} and finite fourth moments, or (b) E&#124;Y_t&#124;^r < infty, E&#124;&#124;X_t&#124;&#124;^r < infty (r > 4), and sum\_{ell=1}^infty alpha(ell)^{1-4/r} < infty

**Delivers.** uniqueness of beta, consistency beta_hat ->\_p beta, and asymptotic normality sqrt(n)(beta_hat - beta) ->\_d N(0, Q^{-1} Omega Q^{-1}) under both MDS and mixing regimes

**Statement.**
**Theorem 14.35** If ( $Y _ {t}, X _ {t}$ ) is strictly stationary, ergodic, with finite second moments, and $𝑸=𝔼\left[X _ {t} X _ {t}^{\prime}\right]\gt0$, then $\beta$ in (14.55) is uniquely defined and the least squares estimator is consistent, $\widehat{\beta} \xrightarrow[p]{ } \beta$.
If in addition, $𝔼\left[e _ {t} \mid ℱ _ {t-1}\right]=0$, where $ℱ _ {t-1}$ is an information set to which ( $e _ {t-1}, X _ {t}$ ) is adapted, $𝔼\left\vert Y _ {t}\right\vert^{4}\lt\infty$, and $𝔼\left\Vert X _ {t}\right\Vert^{4}\lt\infty$, then

$$
    \sqrt{n}(\widehat{\beta}-\beta) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑸^{-1} \Omega 𝑸^{-1}\right) \qquad (14.56)
$$

as $n \rightarrow \infty$, where $\Omega=𝔼\left[X _ {t} X _ {t}^{\prime} \mkern0mu e _ {t}^{2}\right]$.
Alternatively, if for some $r\gt4, 𝔼\left\vert Y _ {t}\right\vert^{r}\lt\infty, 𝔼\left\Vert X _ {t}\right\Vert^{r}\lt\infty$, and the mixing coefficients for $\left(Y _ {t}, X _ {t}\right)$ satisfy $\sum _ {\ell=1}^{\infty} \alpha(\ell)^{1-4 / r}\lt\infty$, then (14.56) holds with

$$
    \Omega=\sum _ {\ell=-\infty}^{\infty} 𝔼\left[X _ {t-\ell} X _ {t}^{\prime} e _ {t} e _ {t-\ell}\right] .
$$

**Referenced equations:**

$$
    Y _ {t}=X _ {t}^{\prime} \beta+e _ {t} . \qquad (14.54)
$$

$$
    \beta=\left(𝔼\left[X _ {t} X _ {t}^{\prime}\right]\right)^{-1} 𝔼\left[X _ {t} Y _ {t}\right] . \qquad (14.55)
$$

**Proof.**
Under the assumption that the joint series $\left(Y _ {t}, X _ {t}\right)$ is strictly stationary and ergodic the estimator is consistent. Under the mixing and moment conditions of Theorem 14.32 the estimator is asymptotically normal with a general covariance matrix

However, under the stronger assumption that the error is a MDS the asymptotic covariance matrix simplifies. It is worthwhile investigating this condition further. The necessary condition is $𝔼\left[e _ {t} \mid ℱ _ {t-1}\right]=$ 0 where $ℱ _ {t-1}$ is an information set to which $\left(e _ {t-1}, X _ {t}\right)$ is adapted. This notation may appear somewhat odd but recall in the autoregessive context that $X _ {t}=\left(1, Y _ {t-1}, \ldots, Y _ {t-p}\right)$ contains variables dated time $t-1$ and previously, thus $X _ {t}$ in this context is a "time $t-1$ " variable. The reason why we need $\left(e _ {t-1}, X _ {t}\right)$ to be adapted to $ℱ _ {t-1}$ is that for the regression function $X _ {t}^{\prime} \beta$ to be the conditional mean of $Y _ {t}$ given $ℱ _ {t-1}, X _ {t}$ must be part of the information set $ℱ _ {t-1}$. Under this assumption

$$
    𝔼\left[X _ {t} e _ {t} \mid ℱ _ {t-1}\right]=X _ {t} 𝔼\left[e _ {t} \mid ℱ _ {t-1}\right]=0
$$

so $\left(X _ {t} e _ {t}, ℱ _ {t}\right)$ is a MDS. This means we can apply the MDS CLT to obtain the asymptotic distribution.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 14.35): Supply the complete three-part proof and record one transpose-indexing identity in the mixing long-run variance formula: (1) *Uniqueness of* $\beta$ *and consistency* $\widehat{\beta} \xrightarrow{p} \beta$: Assume $(Y _ t, X _ t')' _ {t \in ℤ}$ is strictly stationary and ergodic in $ℝ^{1+k}$ with $𝔼[Y _ t^2] \lt \infty$, $𝔼\Vert X _ t\Vert^2 \lt \infty$, and $𝑸 = 𝔼[X _ t X _ t'] \gt 0$. Then $𝑸$ is invertible and Cauchy-Schwarz gives $𝔼\Vert X _ t Y _ t\Vert \le (𝔼\Vert X _ t\Vert^2)^{1/2}(𝔼[Y _ t^2])^{1/2} \lt \infty$, so $\beta = 𝑸^{-1}𝔼[X _ t Y _ t]$ is uniquely defined and $e _ t := Y _ t - X _ t'\beta \in L^2$ satisfies $𝔼[X _ t e _ t] = 𝔼[X _ t Y _ t] - 𝑸\beta = 0$. By `Theorem 14.5`, $X _ t X _ t'$ and $X _ t e _ t$ are strictly stationary and ergodic with $𝔼\Vert X _ t X _ t'\Vert _ F = 𝔼\Vert X _ t\Vert^2 \lt \infty$ and $𝔼\Vert X _ t e _ t\Vert \le (𝔼\Vert X _ t\Vert^2)^{1/2}(𝔼[e _ t^2])^{1/2} \lt \infty$. By the Ergodic Theorem (`Theorem 14.9`), $\widehat{𝑸} := \frac{1}{n}\sum _ {t=1}^n X _ t X _ t' \xrightarrow{p} 𝑸 \gt 0$ (invertible w.p.a. 1) and $\frac{1}{n}\sum _ {t=1}^n X _ t e _ t \xrightarrow{p} 0$, so `Theorem 6.6` gives $\widehat{\beta} - \beta = \widehat{𝑸}^{-1}\big(\frac{1}{n}\sum _ {t=1}^n X _ t e _ t\big) \xrightarrow{p} 𝑸^{-1}0 = 0$. (2) *MDS asymptotic normality*: Assume additionally a filtration $(ℱ _ t) _ {t \in ℤ}$ ($ℱ _ {t-1} \subseteq ℱ _ t$) such that $(e _ {t-1}, X _ t)$ is $ℱ _ {t-1}$-measurable (hence $e _ t$ is $ℱ _ t$-measurable), $𝔼[e _ t \mid ℱ _ {t-1}] = 0$ $ℙ$-a.s., $𝔼\vert Y _ t\vert^4 \lt \infty$, and $𝔼\Vert X _ t\Vert^4 \lt \infty$. Setting $u _ t := X _ t e _ t$, Minkowski's inequality gives $\Vert e _ t\Vert _ 4 \le \Vert Y _ t\Vert _ 4 + \Vert\beta\Vert\thinspace\Vert X _ t\Vert _ 4 \lt \infty$ and Cauchy-Schwarz gives $𝔼\Vert u _ t\Vert^2 = 𝔼[\Vert X _ t\Vert^2 e _ t^2] \le (𝔼\Vert X _ t\Vert^4)^{1/2}(𝔼[e _ t^4])^{1/2} \lt \infty$, so $\Omega = 𝔼[X _ t X _ t' e _ t^2]$ is finite and symmetric positive semidefinite. Because $X _ t$ is $ℱ _ {t-1}$-measurable, $𝔼[u _ t \mid ℱ _ {t-1}] = X _ t𝔼[e _ t \mid ℱ _ {t-1}] = 0$ $ℙ$-a.s., and by `Theorem 14.5`, $(u _ t) _ {t \in ℤ}$ is strictly stationary and ergodic. Applying the multivariate MDS CLT (`Theorem 14.11`) yields $n^{-1/2}\sum _ {t=1}^n X _ t e _ t \xrightarrow{d} \mathrm{N}(0, \Omega)$, and Slutsky's theorem / `Theorem 6.7` with $\widehat{𝑸}^{-1} \xrightarrow{p} 𝑸^{-1}$ gives $\sqrt{n}(\widehat{\beta} - \beta) \xrightarrow{d} \mathrm{N}(0, 𝑸^{-1}\Omega 𝑸^{-1})$. (3) *Strong-mixing asymptotic normality*: Alternatively, assume $𝔼\vert Y _ t\vert^r \lt \infty$, $𝔼\Vert X _ t\Vert^r \lt \infty$ for some $r \gt 4$, and the joint mixing coefficients $\alpha _ {Y,X}(\ell)$ of $(Y _ t, X _ t')'$ satisfy $\sum _ {\ell=1}^\infty \alpha _ {Y,X}(\ell)^{1 - 4/r} \lt \infty$ (note this already implies ergodicity of $(Y _ t, X _ t')'$ by `Theorem 14.8`). Since $u _ t = X _ t(Y _ t - X _ t'\beta)$ is a contemporaneous ($k = 0$) measurable function of $(Y _ t, X _ t)$, `Theorem 14.2` and `Theorem 14.12` give strict stationarity and $\alpha _ u(\ell) \le \alpha _ {Y,X}(\ell)$ for all ${\ell \ge 1}$. For $s := r/2 \gt 2$, Cauchy-Schwarz and Minkowski give $\Vert u _ t\Vert _ s \le \Vert X _ t\Vert _ r (\Vert Y _ t\Vert _ r + \Vert\beta\Vert\thinspace\Vert X _ t\Vert _ r) \lt \infty$ and $\sum _ {\ell=1}^\infty \alpha _ u(\ell)^{1 - 2/s} = \sum _ {\ell=1}^\infty \alpha _ u(\ell)^{1 - 4/r} \lt \infty$. Applying `Theorem 14.15` to $(u _ t) _ {t \in ℤ}$ yields absolute summability and $n^{-1/2}\sum _ {t=1}^n u _ t \xrightarrow{d} \mathrm{N}(0, \Omega)$ with $\Omega = \sum _ {\ell=-\infty}^\infty 𝔼[u _ t u _ {t-\ell}'] = \sum _ {\ell=-\infty}^\infty 𝔼[X _ t X _ {t-\ell}' e _ t e _ {t-\ell}]$; note that the printed summand $𝔼[X _ {t-\ell}X _ t' e _ t e _ {t-\ell}]$ equals $\Gamma _ u(\ell)' = \Gamma _ u(-\ell)$ by stationarity, so summing from $\ell = -\infty$ to $+\infty$ reindexes $m = -\ell$ to give the exact same symmetric matrix $\Omega$, and pre-multiplying by $\widehat{𝑸}^{-1} \xrightarrow{p} 𝑸^{-1}$ concludes (14.56).

**Note.** Outlined immediately before the theorem box via the Ergodic Theorem, the conditioning theorem and MDS CLT (Theorem 14.11) for the MDS case, and the mixing central limit theory of Theorem 14.32. Section 14.40 Time Series Regression Models. Source passage: Ch_14/Ch_14.md, lines 1780-1792; proof lines 1768-1776; manuscript p. 490.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/TimeSeriesRegression.lean#L23-L235)

---

[Previous part](part_07.md) · [Next part](part_09.md)
