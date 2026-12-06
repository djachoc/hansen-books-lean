[Probability and Statistics: records](../README.md) / [`examples_ch06`](README.md)

### Example (6.9 nonnegative mean)

**Depends on:** Theorem 6.1, Result (6.9 bias under nonlinear transformations)

**Statement.**
As an example suppose that we know that $\mu=𝔼[X] \geq 0$. A reasonable estimator for $\mu$ would be

$$
    \begin{aligned}
    \widehat{\mu} & = \begin{cases}\bar{X} _ {n} & \text { if } \bar{X} _ {n} \geq 0 \cr
    0 & \text { otherwise }\end{cases} \cr
    & =h\left(\bar{X} _ {n}\right)
    \end{aligned}
$$

where $h(u)=u \mathbb{1}\lbrace u\gt0\rbrace$. Since $h(u)$ is convex we can deduce that $\widehat{\mu}$ is biased upwards: $𝔼[\widehat{\mu}] \geq \mu$.

This last example shows that "reasonable" and "unbiased" are not necessarily the same thing. While unbiasedness seems like a useful property for an estimator, it is only one of many desirable properties. In many cases it may be okay for an estimator to possess some bias if it has other good compensating properties.

**Note (addendum).** Mathematical completion: Assume $n \ge 1$ and $𝔼\vert X\vert \lt \infty$. Notice $h(u) = u\mathbb{1}\lbrace u \gt 0\rbrace = u\mathbb{1}\lbrace u \ge 0\rbrace = \max(u, 0)$ (the two cutoff conventions agree at $u = 0$), which satisfies $\vert h(\bar{X} _ {n})\vert \le \vert\bar{X} _ {n}\vert \in L^{1}(ℙ)$ and is convex on $ℝ$ as the pointwise maximum of the two affine functions $u \mapsto u$ and $u \mapsto 0$: for all $u, v \in ℝ$ and $\lambda \in [0, 1]$, $\max(\lambda u + (1 - \lambda)v, 0) \le \lambda\max(u, 0) + (1 - \lambda)\max(v, 0)$. Furthermore, writing $\max(u, 0) = u + \max(-u, 0)$ yields the exact finite-sample bias formula $\mathop{\mathrm{bias}}\nolimits[\widehat{\mu}] = 𝔼[\max(-\bar{X} _ {n}, 0)] + (𝔼[\bar{X} _ {n}] - \mu) = 𝔼[(-\bar{X} _ {n})\mathbb{1}\lbrace\bar{X} _ {n} \lt 0\rbrace] \ge 0$, which is strictly positive if and only if $ℙ(\bar{X} _ {n} \lt 0) \gt 0$; meanwhile, whenever ${\mu \ge 0}$ and $𝔼[X^{2}] \lt \infty$, $\vert\max(\bar{X} _ {n}, 0) - \mu\vert \le \vert\bar{X} _ {n} - \mu\vert$ holds pointwise (strictly on $\lbrace\bar{X} _ {n} \lt 0\rbrace$), so $\mathop{\mathrm{mse}}\nolimits[\widehat{\mu}] \lt \mathop{\mathrm{mse}}\nolimits[\bar{X} _ {n}]$ whenever $ℙ(\bar{X} _ {n} \lt 0) \gt 0$.

**Note.** Section 6.9 Estimation Bias. Source passage: Ch_06/Ch_06.md, lines 339-351; manuscript p. 136-137.
