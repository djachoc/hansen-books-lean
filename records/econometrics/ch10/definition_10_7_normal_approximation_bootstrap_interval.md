[Econometrics: records](../README.md) / [`ch10`](README.md)

### Definition (10.7 normal-approximation bootstrap interval)

**Depends on:** Definition (10.7 bootstrap standard error)

**Statement.**
Standard errors are conventionally reported to convey the precision of the estimator. They are also commonly used to construct confidence intervals. Bootstrap standard errors can be used for this purpose. The **normal-approximation bootstrap confidence interval** is

$$
    C^{\mathrm{nb}}=\left[\widehat{\theta}-z _ {1-\alpha / 2} s _ {\widehat{\theta}}^{\text {boot }}, \quad \widehat{\theta}+z _ {1-\alpha / 2} s _ {\widehat{\theta}}^{\text {boot }}\right]
$$

where $z _ {1-\alpha / 2}$ is the $1-\alpha / 2$ quantile of the N $(0,1)$ distribution. This interval $C^{\mathrm{nb}}$ is identical in format to an asymptotic confidence interval, but with the bootstrap standard error replacing the asymptotic standard error. $C^{\text {nb }}$ is the default confidence interval reported by Stata when the bootstrap has been used to calculate standard errors. However, the normal-approximation interval is in general a poor choice for confidence interval construction as it relies on the normal approximation to the t-ratio which can be inaccurate in finite samples. There are other methods - such as the bias-corrected percentile method to be discussed in Section 10.17 - which are just as simple to compute but have better performance. In general, bootstrap standard errors should be used as estimates of precision rather than as tools to construct confidence intervals.

**Note (addendum).** Mathematical completion: First-order asymptotic coverage $ℙ(\theta \in C^{\mathrm{nb}}) \to 1 - \alpha$ requires simultaneously: (i) asymptotic normality $a _ n(\widehat{\theta} - \theta) \xrightarrow{d} \mathrm{N}(0, V _ \theta)$ with $V _ \theta \gt 0$ (`Theorem 6.3` / `Theorem 6.8`), (ii) consistency of the scaled bootstrap variance $a _ n^2 \widehat{V} _ {\widehat{\theta}}^{\mathrm{boot}} \xrightarrow{p^\ast} V _ \theta$ as $n, B \to \infty$ (requiring conditional uniform square integrability as in `Theorem 10.9`, or variance trimming as in `Theorem 10.12`), and (iii) $z _ {1-\alpha/2} = \Phi^{-1}(1 - \alpha/2)$ for $\alpha \in (0, 1)$; unlike percentile-based intervals, $C^{\mathrm{nb}}$ is always symmetric around $\widehat{\theta}$ and has $O(n^{-1/2})$ one-sided and $O(n^{-1})$ two-sided coverage errors with no bootstrap asymptotic refinement (Hall (1992, Section 3.5)).

**Note.** Section 10.7 Bootstrap Variance and Standard Errors. Source passage: Ch_10/Ch_10.md, lines 339-345; manuscript p. 265-266.

**Note (references).** (1) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7)
