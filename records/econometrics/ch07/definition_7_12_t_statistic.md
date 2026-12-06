[Econometrics: records](../README.md) / [`ch07`](README.md)

### Definition (7.12 t-statistic)

**Depends on:** Definition (7.11 asymptotic standard error), Definition (7.10 plug-in parameter transformation)

**Statement.**
Let $\theta=r(\beta): ℝ^{k} \rightarrow ℝ$ be a parameter of interest, $\widehat{\theta}$ its estimator, and $s(\widehat{\theta})$ its asymptotic standard error. Consider the statistic

$$
    T(\theta)=\frac{\widehat{\theta}-\theta}{s(\widehat{\theta})} . \qquad (7.33)
$$

Different writers call (7.33) a **t-statistic**, a **t-ratio**, a **z-statistic**, or a **studentized statistic**, sometimes using the different labels to distinguish between finite-sample and asymptotic inference. As the statistics themselves are always (7.33) we won't make this distinction, and will simply refer to $T(\theta)$ as a t-statistic or a t-ratio. We also often suppress the parameter dependence, writing it as $T$. The t-statistic is a function of the estimator, its standard error, and the parameter.

**Note (addendum).** Mathematical completion: Even when $V _ {\theta} \gt 0$ (`Assumption 7.4`), at finite $n$ the denominator $s(\widehat{\theta}) = n^{-1/2}\sqrt{\widehat{V} _ {\theta}}$ can vanish with positive probability (e.g., if $n \le k$, or under discrete data when $\widehat{𝒆} = 0$ or $\widehat{𝑹} = 0$). Adopting `Mathlib`'s total division convention $x/0 = 0$ outside $G _ {n} := \lbrace\det\widehat{𝑸} _ {XX} \gt 0,\thinspace \widehat{\beta} \in U,\thinspace s(\widehat{\theta}) \gt 0\rbrace$ makes $T(\theta)$ a globally Borel-measurable real random variable for all $n \ge 1$, while $ℙ(G _ {n}) \to 1$ under `Assumptions 7.2`, `7.3`, and `7.4`.

**Note.** Section 7.12 t-statistic. Source passage: Ch_07/Ch_07.md, lines 881-887; manuscript p. 179.
