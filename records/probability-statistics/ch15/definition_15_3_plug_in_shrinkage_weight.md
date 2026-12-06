[Probability and Statistics: records](../README.md) / [`ch15`](README.md)

### Definition (15.3 plug-in shrinkage weight)

**Depends on:** Assumption (15.1 initial estimator), Definition (15.3 fixed-weight shrinkage estimator)

**Statement.**
Let’s consider a feasible version of the shrinkage estimator. A plug-in estimator for $\lambda$ is $\widehat{\lambda}=\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}$. This is biased for $\lambda$ as it has expectation $\lambda+K$. An unbiased estimator is $\widehat{\lambda}=\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}-K$. If this is plugged into the formula for the optimal weight we obtain

$$
    \widehat{w}=\frac{K}{K+\widehat{\lambda}}=\frac{K}{\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}} . \qquad (15.4)
$$

**Note (addendum).** Mathematical completion: (1) Assuming $K \ge 1$, $𝔼\Vert\widehat{\theta}\Vert^{2} \lt \infty$, $𝔼[\widehat{\theta}] = \theta$, and $\mathop{\mathrm{var}}\nolimits[\widehat{\theta}] = 𝑽 \gt 0$ (normality is not required), the asserted expectation $𝔼[\widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta}] = \lambda + K$ follows by writing $\widehat{\theta} = \theta + (\widehat{\theta} - \theta)$ with $𝔼[\widehat{\theta} - \theta] = 0$: expanding gives $𝔼[\widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta}] = \theta^{\prime}𝑽^{-1}\theta + \mathop{\mathrm{tr}}\nolimits(𝑽^{-1}𝔼[(\widehat{\theta} - \theta)(\widehat{\theta} - \theta)^{\prime}]) = \lambda + \mathop{\mathrm{tr}}\nolimits(𝑰 _ {K}) = \lambda + K$ (`Result (15.2 weighted bias-variance decomposition)` at $\theta = 0$). (2) Consecutive sentences reuse the symbol $\widehat{\lambda}$ first for the biased statistic $\widehat{\lambda} _ {\mathrm{plug}} := \widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta}$ and then for the unbiased statistic $\widehat{\lambda} _ {\mathrm{unb}} := \widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta} - K$ (companion `hansen_2022_econometrics :: Definition (28.19 Stein-Rule estimator)`); equation (15.4) substitutes $\widehat{\lambda} _ {\mathrm{unb}}$, requires $\widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta} \gt 0$ (which holds almost surely when $\widehat{\theta}$ has a density on $ℝ^{K}$), and yields $\widehat{w} \gt 1$ whenever $\widehat{\lambda} _ {\mathrm{unb}} \lt 0 \iff \widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta} \lt K$.

**Note.** Section 15.3 defines λ = θ′V⁻¹θ immediately after (15.3). The optimal weight used in the substitution appears in part 2 of Theorem 15.2. Section 15.3 Shrinkage. Source passage: Ch_15/Ch_15.md, lines 106-110; manuscript p. 307.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
