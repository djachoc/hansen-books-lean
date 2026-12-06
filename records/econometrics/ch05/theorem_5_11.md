[Econometrics: records](../README.md) / [`ch05`](README.md)

### Theorem 5.11

**Depends on:** Definition (5.5 normal regression model), Theorem 5.7, Definition (5.10 confidence interval and coverage probability)

**Regime.** Independent observations in the normal regression model, conditional on the design with invertible regressor cross-product. Inherited: Definition (5.5 normal regression model). Positive residual degrees of freedom.

**Delivers.** Exact equal-tail confidence interval for the error variance.

**Statement.**
**Theorem 5.11** In the normal regression model (5.12) has coverage probability $ℙ\left[\sigma^{2} \in \widehat{C}\right]=1-\alpha$.

**Proof.**
We can also construct a confidence interval for the regression error variance $\sigma^{2}$ using the sampling distribution of $s^{2}$ from Theorem 5.7. This states that in the normal regression model

$$
    \frac{(n-k) s^{2}}{\sigma^{2}} \sim \chi _ {n-k}^{2} . \qquad (5.11)
$$

Let $F(u)$ denote the $\chi _ {n-k}^{2}$ distribution function and for some $\alpha$ set $c _ {1}=F^{-1}(\alpha / 2)$ and $c _ {2}=F^{-1}(1-\alpha / 2)$ (the $\alpha / 2$ and $1-\alpha / 2$ quantiles of the $\chi _ {n-k}^{2}$ distribution). Equation (5.11) implies that

$$
    ℙ\left[c _ {1} \leq \frac{(n-k) s^{2}}{\sigma^{2}} \leq c _ {2}\right]=F\left(c _ {2}\right)-F\left(c _ {1}\right)=1-\alpha .
$$

Rewriting the inequalities we find

$$
    ℙ\left[\frac{(n-k) s^{2}}{c _ {2}} \leq \sigma^{2} \leq \frac{(n-k) s^{2}}{c _ {1}}\right]=1-\alpha .
$$

This shows that an exact $1-\alpha$ confidence interval for $\sigma^{2}$ is

$$
    \widehat{C}=\left[\frac{(n-k) s^{2}}{c _ {2}}, \quad \frac{(n-k) s^{2}}{c _ {1}}\right] . \qquad (5.12)
$$

**Note (addendum).** Mathematical completion: Requires $\alpha \in (0, 1)$, $n \gt k \ge 1$, $\sigma^{2} \gt 0$, mutually independent observations in `Definition (5.5 normal regression model)`, and $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$ (for $n \le k$, $s^{2}$ is undefined; for $\sigma^{2} = 0$, $s^{2} = 0$ a.s. so $\widehat{C} = [0, 0]$ has coverage $1 \ne 1 - \alpha$). By `Theorem 5.7`, $Q := (n - k)s^{2}/\sigma^{2} \sim \chi _ {n-k}^{2}$ both conditionally on $𝑿$ and unconditionally, with continuous strictly positive density on $(0, \infty)$; thus its CDF $F : (0, \infty) \to (0, 1)$ is a strictly increasing $C^{\infty}$ bijection, ensuring $0 \lt c _ {1} = F^{-1}(\alpha/2) \lt c _ {2} = F^{-1}(1 - \alpha/2) \lt \infty$, $ℙ(Q = c _ {1}) = 0$, and $ℙ(s^{2} \gt 0) = 1$. On the $\text{probability-}{1}$ event $\lbrace s^{2} \gt 0\rbrace$ with $\sigma^{2}, c _ {1}, c _ {2} \gt 0$, reciprocating $c _ {1} \le (n - k)s^{2}/\sigma^{2} \le c _ {2}$ reverses the inequalities to $(n - k)s^{2}/c _ {2} \le \sigma^{2} \le (n - k)s^{2}/c _ {1}$, yielding $ℙ[\sigma^{2} \in \widehat{C} \mid 𝑿] = ℙ[\sigma^{2} \in \widehat{C}] = F(c _ {2}) - F(c _ {1}) = 1 - \alpha$ both conditionally on $𝑿$ and unconditionally.

**Note.** Section 5.11 inverts the chi-square pivot using its two quantiles before the box. Section 5.11 Confidence Intervals for Error Variance. Source passage: Ch_05/Ch_05.md, lines 522-522; proof lines 498-520; manuscript p. 149.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch05/ExactInferenceAndCRLB.lean#L1654-L1724)
