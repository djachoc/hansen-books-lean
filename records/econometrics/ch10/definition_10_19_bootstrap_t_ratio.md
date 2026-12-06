[Econometrics: records](../README.md) / [`ch10`](README.md)

### Definition (10.19 bootstrap t-ratio)

**Depends on:** Definition (10.1 bootstrap)

**Statement.**
In many cases we can obtain improvement in accuracy by bootstrapping a studentized statistic such as a t-ratio. Let $\widehat{\theta}$ be an estimator of a scalar parameter $\theta$ and $s(\widehat{\theta})$ a standard error. The sample t-ratio is

$$
    T=\frac{\widehat{\theta}-\theta}{s(\widehat{\theta})} .
$$

The bootstrap t-ratio is

$$
    T^{\ast}=\frac{\widehat{\theta}^{\ast}-\widehat{\theta}}{s\left(\widehat{\theta}^{\ast}\right)}
$$

where $s\left(\widehat{\theta}^{\ast}\right)$ is the standard error calculated on the bootstrap sample. Notice that the bootstrap t-ratio is centered at the parameter estimator $\widehat{\theta}$. This is because $\widehat{\theta}$ is the "true value" in the bootstrap universe.

**Note (addendum).** Mathematical completion: Well-posedness of $T^\ast = (\widehat{\theta}^\ast - \widehat{\theta})/s(\widehat{\theta}^\ast)$ on $(\Omega \times \Omega^\ast, ℱ \otimes ℱ^\ast)$ requires $s(\widehat{\theta}^\ast) \gt 0$ on the bootstrap draw; because finite-sample resamples include degenerate atoms such as $Y _ 1^\ast = \dots = Y _ n^\ast = Y _ 1$ (with conditional mass $\ge n^{-(n-1)} \gt 0$) on which $s(\widehat{\theta}^\ast) = 0$, in Lean 4 one defines $T^\ast = (\widehat{\theta}^\ast - \widehat{\theta})/s(\widehat{\theta}^\ast)$ on $\lbrace s(\widehat{\theta}^\ast) \gt 0\rbrace$ and $T^\ast = 0$ on $\lbrace s(\widehat{\theta}^\ast) \le 0\rbrace$ (under `Result (10.19 bootstrap t-ratio normal limit)`, $ℙ^\ast(s(\widehat{\theta}^\ast) \gt 0) \xrightarrow{p} 1$, so the convention on $\lbrace s(\widehat{\theta}^\ast) = 0\rbrace$ is asymptotically negligible). Notice that $T^\ast$ MUST be centered at the full-sample estimate $\widehat{\theta}$—the true parameter of the bootstrap population $F _ n$—and studentized by the **recomputed** bootstrap standard error $s(\widehat{\theta}^\ast)$ rather than $s(\widehat{\theta})$ (`Exercise 10.6`).

**Note.** Section 10.19 Percentile-t Interval. Source passage: Ch_10/Ch_10.md, lines 1021-1033; manuscript p. 283.
