[Probability and Statistics: records](../README.md) / [`examples_ch17`](README.md)

### Example (Section 17.13 Computation)

**Depends on:** Definition (17.3 kernel density estimator), Definition (17.9 sample reference bandwidth rules), Procedure (17.10 Sheather-Jones bandwidth)

**Statement.**
In Stata, the kernel density estimator (17.2) can be computed and displayed using the `kdensity` command. By default it uses the Epanechnikov kernel and selects the bandwidth using the reference rule (17.17). One deficiency of the Stata `kdensity` command is that incorrectly implements the reference rule for kernels with non-unit variances. (This includes all kernel options in Stata other than the Epanechnikov and Gaussian). Consequently the `kdensity` command should only be used with either the Epanechnikov or Gaussian kernel.

R has several commands for density estimation, including the built-in command `density`. By default the latter uses the Gaussian kernel and the reference rule (17.17). The latter can be explicitly specified using the option `nrd0`. Other kernels and bandwidth selection methods are available, including (17.16) as the option `nrd` and the Sheather-Jones method as the option `SJ`.

MATLAB has the built-in function `kdensity`. By default it uses the Gaussian kernel and the reference rule (17.16).

**Referenced equations:**

$$
    \widehat{f}(x)=\frac{1}{n h} \sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) . \qquad (17.2)
$$

$$
    h _ {r}=0.9 \widetilde{\sigma} n^{-1 / 5} . \qquad (17.17)
$$

$$
    h _ {r}=\widetilde{\sigma} 1.06 n^{-1 / 5} . \qquad (17.16)
$$

**Note (printed slip).** The MATLAB paragraph prints kdensity for the built-in kernel density function ksdensity.

**Note (addendum).** Mathematical completion: By `Definition 17.2` and `Result (17.3 rescaling kernels and observations)`, if a software package parameterizes a symmetric kernel $K _ 0$ with non-unit variance $\sigma _ 0^2 = \int _ {-\infty}^\infty u^2 K _ 0(u)\thinspace du \ne 1$ (for instance, kernels supported on $[-1, 1]$ with $\sigma _ 0^2 = 1/3$ for Rectangular, $\sigma _ 0^2 = 1/5$ for standard $[-1, 1]$ Epanechnikov `epan2`, $\sigma _ 0^2 = 1/6$ for Triangular, or $\sigma _ 0^2 = 1/7$ for Biweight, whereas Stata's default `epanechnikov` is defined on $[-\sqrt{5}, \sqrt{5}]$ with $\sigma _ 0^2 = 1$), its normalized counterpart is $K(u) = \sigma _ 0 K _ 0(\sigma _ 0 u)$ with $R _ K = \sigma _ 0 R _ {K _ 0}$, and the equivalent bandwidth on $K _ 0$'s scale must divide by $\sigma _ 0$: $h _ 0(K _ 0) = \left(\frac{R _ {K _ 0}}{\sigma _ 0^4 R(f'')}\right)^{1/5}n^{-1/5} = \sigma _ 0^{-1} h _ 0(K)$ (for example, multiplying by $\sqrt{7} \approx 2.646$ for $[-1, 1]$ Biweight). Applying the unit-variance reference bandwidth $0.9\widetilde{\sigma} n^{-1/5}$ directly to $K _ 0$ without multiplying by $\sigma _ 0^{-1}$ (unlike R's `density`, which rescales all kernels to unit variance $\sigma _ 0^2 = 1$, and MATLAB's `ksdensity`) mis-scales the effective smoothing window by a factor of $\sigma _ 0$, severely under-smoothing whenever $\sigma _ 0 \lt 1$.

**Note.** Section 17.13 Computation. Source passage: Ch_17/Ch_17.md, lines 545-549; manuscript p. 351.
