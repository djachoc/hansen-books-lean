[Probability and Statistics: records](../README.md) / [`examples_ch05`](README.md)

### Example (5.5 numerical distribution and quantile functions in software)

**Depends on:** none

**Statement.**
Traditionally, statistical and econometrics textbooks would include extensive tables of normal (and other) quantiles. This is unnecessary today since these calculations are embedded in statistical software. For convenience, we list the appropriate commands in MATLAB, R, and Stata to compute the cumulative distribution function of commonly used statistical distributions.

Numerical Cumulative Distribution Function

To calculate $ℙ[Z \leq x]$ for given $x$

| &nbsp; | MATLAB | R | Stata |
| :--- | :--- | :--- | :--- |
| $\mathrm{N}(0,1)$ | `normcdf(x)` | `pnorm(x)` | `normal(x)` |
| $\chi _ {r}^{2}$ | `chi2cdf(x,r)` | `pchisq(x,r)` | `chi2(r,x)` |
| $t _ {r}$ | `tcdf(x,r)` | `pt(x,r)` | `1-ttail(r,x)` |
| $F _ {r, k}$ | `fcdf(x,r,k)` | `pf(x,r,k)` | `F(r,k,x)` |
| $\chi _ {r}^{2}(d)$ | `ncx2cdf(x,r,d)` | `pchisq(x,r,d)` | `nchi2(r,d,x)` |
| $F _ {r, k}(d)$ | `ncfcdf(x,r,k,d)` | `pf(x,r,k,d)` | `1-nFtail(r,k,d,x)` |

Here we list the appropriate commands to compute the inverse probabilities (quantiles) of the same distributions.

Numerical Quantile Function

To calculate $x$ which solves $p=ℙ[Z \leq x]$ for given $p$

| &nbsp; | MATLAB | R | Stata |
| :--- | :--- | :--- | :--- |
| $\mathrm{N}(0,1)$ | `norminv(p)` | `qnorm(p)` | `invnormal(p)` |
| $\chi _ {r}^{2}$ | `chi2inv(p,r)` | `qchisq(p,r)` | `invchi2(r,p)` |
| $t _ {r}$ | `tinv(p,r)` | `qt(p,r)` | `invttail(r,1-p)` |
| $F _ {r, k}$ | `finv(p,r,k)` | `qf(p,r,k)` | `invF(r,k,p)` |
| $\chi _ {r}^{2}(d)$ | `ncx2inv(p,r,d)` | `qchisq(p,r,d)` | `invnchi2(r,d,p)` |
| $F _ {r, k}(d)$ | `ncfinv(p,r,k,d)` | `qf(p,r,k,d)` | `invnFtail(r,k,d,1-p)` |

**Note (addendum).** Mathematical completion: Valid parameter domains for the six distributions are degrees of freedom $r \gt 0$, $k \gt 0$ and noncentrality parameter $d \ge 0$. Because each of these six laws has a strictly positive continuous Lebesgue density on its open support ($ℝ$ for $\mathrm{N}(0, 1)$ and $t _ {r}$, and $(0, \infty)$ for $\chi _ {r}^{2}$, $F _ {r,k}$, $\chi _ {r}^{2}(d)$, and $F _ {r,k}(d){}$), its CDF $F$ is continuous and strictly increasing on that open support with range $(0, 1)$, so $p = ℙ(Z \le x)$ has a unique finite quantile solution $x = F^{-1}(p)$ specifically for $p \in (0, 1)$.

**Note.** The two reference tables of Section 5.5: MATLAB, R and Stata commands for the distribution function and for the quantile function of the normal, chi-square, student t, F, non-central chi-square and non-central F distributions. The companion volume prints the same tables in its Section 5.2. Section 5.5 Normal Quantiles. Source passage: Ch_05/Ch_05.md, lines 103-131; manuscript p. 115.
