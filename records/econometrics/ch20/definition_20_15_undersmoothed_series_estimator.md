[Econometrics: records](../README.md) / [`ch20`](README.md)

### Definition (20.15 undersmoothed series estimator)

**Depends on:** Definition (20.1 series least squares estimator), Definition (20.8 best uniform approximation error)

**Statement.**
Because $n \delta _ {K}^{\ast 2} \rightarrow 0$ means that $K$ is larger than optimal we say that $\widehat{m} _ {K}(x)$ is **undersmoothed** relative to the optimal series estimator.

**Note (addendum).** Mathematical completion: Existence of a sequence $K = K _ {n} \to \infty$ simultaneously satisfying `Assumption 20.1` ($\frac{\zeta _ {K}^{2}\log K}{n} \to 0$) and `Theorem 20.10`'s undersmoothing condition $n\delta _ {K}^{\ast2} \to 0$ imposes a minimum smoothness requirement on $m$: when $\delta _ {K}^{\ast} = O(K^{-\alpha})$ (`Theorem 20.1`), $nK^{-2\alpha} \to 0$ requires $K \gg n^{1/(2\alpha)}$, whereas $\frac{\zeta _ {K}^{2}\log K}{n} \to 0$ (`Theorem 20.3`) requires $K \ll (n/\log n)^{1/2}$ for polynomials (compatible if and only if ${\alpha \gt 1}$) and $K \ll n/\log n$ for quasi-uniform splines (compatible if and only if $\alpha \gt 1/2$, or ${\alpha \gt 0}$ under B-spline $L^{\infty}$-projection stability where undersmoothing requires only $K \gg n^{1/(2\alpha + 1)}$). At the MSE-optimal balance $K \asymp n^{1/(2\alpha + 1)}$ where $\frac{n}{K}K^{-2\alpha} \asymp 1$, the standardized bias $\sqrt{n}(m _ {K}(x) - m(x))/V _ {K}^{1/2}(x)$ converges to a non-zero finite constant rather than ${0}$, shifting the asymptotic normal distribution off-center unless one undersmooths or applies bias correction.

**Note.** Defines $\widehat{m} _ K(x)$ to be undersmoothed relative to the ISE-optimal series estimator when $K$ grows faster than optimal so that $n \delta _ K^{\ast2} \rightarrow 0$. Section 20.15 Undersmoothing. Source passage: Ch_20/Ch_20.md, lines 593-593; manuscript p. 724.
