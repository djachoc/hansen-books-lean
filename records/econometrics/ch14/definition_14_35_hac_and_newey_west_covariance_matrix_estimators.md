[Econometrics: records](../README.md) / [`ch14`](README.md)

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
