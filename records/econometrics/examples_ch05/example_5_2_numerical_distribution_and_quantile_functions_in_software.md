[Econometrics: records](../README.md) / [`examples_ch05`](README.md)

### Example (5.2 numerical distribution and quantile functions in software)

**Depends on:** none

**Statement.**
The normal distribution and its relatives (the chi-square, student t, F, non-central chi-square, and F) are frequently used for inference to calculate critical values and p-values. This involves evaluating the normal $\mathop{\mathrm{cdf}}\nolimits \Phi(x)$ and its inverse. Since the $\mathop{\mathrm{cdf}}\nolimits \Phi(x)$ is not available in closed form, statistical textbooks have traditionally provided tables for this purpose. Such tables are not used currently as these calculations are embedded in modern statistical software. For convenience, we list the appropriate commands in MATLAB, R, and Stata to compute the cumulative distribution function of commonly used statistical distributions.

**Numerical Cumulative Distribution Functions**
To calculate $ℙ[Z \leq x]$ for given $x$

| &nbsp; | MATLAB | R | Stata |
| :--- | :--- | :--- | :--- |
| N $(0,1)$ | `normcdf(x)` | `pnorm(x)` | `normal(x)` |
| $\chi _ {r}^{2}$ | `chi2cdf(x,r)` | `pchisq(x,r)` | `chi2(r,x)` |
| $t _ {r}$ | `tcdf(x,r)` | `pt(x,r)` | `1-ttail(r,x)` |
| $F _ {r, k}$ | `fcdf(x,r,k)` | `pf(x,r,k)` | `F(r,k,x)` |
| $\chi _ {r}^{2}(d)$ | `ncx2cdf(x,r,d)` | `pchisq(x,r,d)` | `nchi2(r,d,x)` |
| $F _ {r, k}(d)$ | `ncfcdf(x,r,k,d)` | `pf(x,r,k,d)` | `1-nFtail(r,k,d,x)` |


Here we list the appropriate commands to compute the inverse probabilities (quantiles) of the same distributions.

**Numerical Quantile Functions**
To calculate $x$ which solves $p=ℙ[Z \leq x]$ for given $p$

| &nbsp; | MATLAB | R | Stata |
| :--- | :--- | :--- | :--- |
| N $(0,1)$ | `norminv(p)` | `qnorm(p)` | `invnormal(p)` |
| $\chi _ {r}^{2}$ | `chi2inv(p,r)` | `qchisq(p,r)` | `invchi2(r,p)` |
| $t _ {r}$ | `tinv(p,r)` | `qt(p,r)` | `invttail(r,1-p)` |
| $F _ {r, k}$ | `finv(p,r,k)` | `qf(p,r,k)` | `invF(r,k,p)` |
| $\chi _ {r}^{2}(d)$ | `ncx2inv(p,r,d)` | `qchisq(p,r,d)` | `invnchi2(r,d,p)` |
| $F _ {r, k}(d)$ | `ncfinv(p,r,k,d)` | `qf(p,r,k,d)` | `invnFtail(r,k,d,1-p)` |

**Note (addendum).** Mathematical completion: Domain and parameter conventions across MATLAB, R, and Stata: degrees of freedom require real $r \gt 0$ and $k \gt 0$, and in all three environments the noncentrality parameter $d \ge 0$ in $\chi _ {r}^{2}(d)$ and $F _ {r,k}(d)$ follows the sum-of-squared-means convention $d = \mu'\Sigma^{-1}\mu$ of item 6 of `Theorem 5.3` (rather than $\frac{1}{2}\mu'\Sigma^{-1}\mu$ used in part of the older literature). For the quantile functions solving $p = ℙ[Z \le x]$, strict interiority $p \in (0, 1)$ is required for a unique finite quantile $x$ (on $ℝ$ for $\mathrm{N}(0, 1)$ and $t _ {r}$, and on $(0, \infty)$ for $\chi _ {r}^{2}$, $F _ {r,k}$, $\chi _ {r}^{2}(d)$, and $F _ {r,k}(d){}$); note also in IEEE-754 floating-point arithmetic that for extreme upper-tail probabilities $p \approx 1$ (or large $x$), Stata's `1-ttail(r,x)` and `invttail(r,1-p)` can lose precision from subtracting near ${1}$, where R's `pt(x, r, lower.tail = FALSE)` / `qt(alpha, r, lower.tail = FALSE)` or working directly with upper-tail probabilities avoids catastrophic cancellation.

**Note.** The two reference tables of Section 5.2: MATLAB, R and Stata commands for the distribution function and for the quantile function of the normal, chi-square, student t, F, non-central chi-square and non-central F distributions. Section 5.2 The Normal Distribution. Source passage: Ch_05/Ch_05.md, lines 52-79; manuscript p. 140.
