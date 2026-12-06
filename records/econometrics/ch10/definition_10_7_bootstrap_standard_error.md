[Econometrics: records](../README.md) / [`ch10`](README.md)

### Definition (10.7 bootstrap standard error)

**Depends on:** Definition (10.7 bootstrap estimator of variance)

**Statement.**
For a scalar estimator $\widehat{\theta}$ the **bootstrap standard error** is the square root of the bootstrap estimator of variance:

$$
    s _ {\widehat{\theta}}^{\text {boot }}=\sqrt{\widehat{𝑽} _ {\widehat{\theta}}^{\text {boot }}} .
$$

This is a very simple statistic to calculate and is the most common use of the bootstrap in applied econometric practice. A caveat (discussed in more detail in Section 10.15) is that in many cases it is better to use a trimmed estimator.

**Note (addendum).** Mathematical completion: Because $x \mapsto \sqrt{x}$ is strictly concave on $(0, \infty)$, Jensen's inequality (`Result (Jensen's Inequality B.27)`) implies that even when $\widehat{V} _ {\widehat{\theta}}^{\mathrm{boot}}$ is conditionally unbiased for $V _ n^\ast = \mathop{\mathrm{var}}\nolimits^\ast(\widehat{\theta}^\ast \mid 𝒳 _ n) \gt 0$ across the $B \ge 2$ simulation draws, $s^{\mathrm{boot}}(\widehat{\theta}) = (\widehat{V} _ {\widehat{\theta}}^{\mathrm{boot}})^{1/2}$ satisfies $𝔼^\ast[s^{\mathrm{boot}}(\widehat{\theta}) \mid 𝒳 _ n] \le (V _ n^\ast)^{1/2}$ with conditional simulation standard deviation $(V _ n^\ast)^{1/2} \sqrt{(\kappa _ 4^\ast/\sigma^{\ast4} + 2)/(4B)} + O(B^{-1})$ by a second-order Taylor expansion around $V _ n^\ast$ (Efron and Tibshirani (1993, Section 6.4)).

**Note.** Section 10.7 Bootstrap Variance and Standard Errors. Source passage: Ch_10/Ch_10.md, lines 331-337; manuscript p. 265.

**Note (references).** (1) Efron, Bradley and Robert J. Tibshirani (1993): *An Introduction to the Bootstrap*, Chapman-Hall. · [DOI 10.1007/978-1-4899-4541-9](https://doi.org/10.1007/978-1-4899-4541-9)
