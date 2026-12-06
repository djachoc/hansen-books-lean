[Probability and Statistics: records](../README.md) / [`examples_ch11`](README.md)

### Example (11.4 variance)

**Depends on:** Result (11.4 smooth function inference)

**Statement.**
**Example**: Variance. The variance of $X$ is $\sigma^{2}=𝔼\left[X^{2}\right]-(𝔼[X])^{2}$. We can set $g(X)=\left(X, X^{2}\right)^{\prime}$ and $h\left(\mu _ {1}, \mu _ {2}\right)=$ $\mu _ {2}-\mu _ {1}^{2}$. The plug-in-estimator of $\sigma^{2}$ equals

$$
    \widehat{\sigma}^{2}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i}^{2}-\left(\frac{1}{n} \sum _ {i=1}^{n} X _ {i}\right)^{2} .
$$

We calculate

$$
    𝑯(u)=\binom{\frac{\partial}{\partial u _ {1}}\left(u _ {2}-u _ {1}^{2}\right)}{\frac{\partial}{\partial u _ {2}}\left(u _ {2}-u _ {1}^{2}\right)}=\binom{-2 u _ {1}}{1} .
$$

Evaluated at the true values this is

$$
    𝑯=\binom{-2 𝔼[X]}{1} .
$$

Notice that

$$
    𝑽 _ {\theta}=\left(\begin{array}{cc}
    \mathop{\mathrm{var}}\nolimits[X] & \mathop{\mathrm{cov}}\nolimits\left(X, X^{2}\right) \cr
    \mathop{\mathrm{cov}}\nolimits\left(X, X^{2}\right) & \mathop{\mathrm{var}}\nolimits\left[X^{2}\right]
    \end{array}\right) .
$$

The asymptotic variance of $\widehat{\sigma}^{2}$ is therefore

$$
    V _ {\sigma^{2}}=𝑯^{\prime} 𝑽 _ {\theta} 𝑯=\mathop{\mathrm{var}}\nolimits\left[X^{2}\right]-4 \mathop{\mathrm{cov}}\nolimits\left(X, X^{2}\right) 𝔼[X]+4 \mathop{\mathrm{var}}\nolimits[X] (𝔼[X])^{2}
$$

which simplifies to

$$
    V _ {\sigma^{2}}=\mathop{\mathrm{var}}\nolimits\left[(X-𝔼[X])^{2}\right] .
$$

There are two ways to make this simplification. One is to expand out the second expression and verify that the two are the same. But it is hard to go the reverse direction to see the simplification. The second way is to appeal to invariance. The variance $\sigma^{2}$ is invariant to the mean $𝔼[X]$. So is the sample variance $\widehat{\sigma}^{2}$. Consequently the variance of the sample variance must be invariant to the mean $𝔼[X]$ and without loss of generality can be set to zero, which produces the simplified expression (if we are careful to recenter $X$ at $X-𝔼[X]$ ).

The estimator of the variance is

$$
    \widehat{V} _ {\sigma^{2}}=\frac{1}{n} \sum _ {i=1}^{n}\left(\left(X _ {i}-\bar{X} _ {n}\right)^{2}-\widehat{\sigma}^{2}\right)^{2} .
$$

The standard error is $s\left(\widehat{\sigma}^{2}\right)=\sqrt{n^{-1} \widehat{V} _ {\sigma^{2}}}$.

Take, for example, the variance of the wage distribution. The point estimate is $\widehat{\sigma}^{2}=834$. The estimate of the variance of $\left(X-\bar{X} _ {n}\right)^{2}$ is $\widehat{V} _ {\sigma^{2}}=3011^{2}$. The standard error for $\widehat{\sigma}^{2}$ is

$$
    s\left(\widehat{\sigma}^{2}\right)=\sqrt{\frac{\widehat{V} _ {\sigma^{2}}}{n}}=\frac{3011}{\sqrt{529}}=131 .
$$

**Note (addendum).** Mathematical completion: Applying `Result (11.4 smooth function inference)` to $g(X) = (X, X^{2})^{\prime}$ requires i.i.d. $X _ {1}, \dots, X _ {n}$ with $𝔼[X^{4}] \lt \infty$ (cf. van der Vaart (1998, Example 3.2); note also that the unbiased estimator $s^{2} = \frac{n}{n-1}\widehat{\sigma}^{2}$ of Theorem 6.9 satisfies $\sqrt{n}(s^{2} - \widehat{\sigma}^{2}) = \frac{1}{\sqrt{n}}s^{2} \xrightarrow{p} 0$, so $s^{2}$ has the identical normal limit). For the omitted algebraic simplification with $\mu = 𝔼[X]$, shifting by the constant $\mu^{2}$ leaves variance unchanged, giving directly $\mathop{\mathrm{var}}\nolimits[(X - \mu)^{2}] = \mathop{\mathrm{var}}\nolimits[X^{2} - 2\mu X + \mu^{2}] = \mathop{\mathrm{var}}\nolimits[X^{2} - 2\mu X] = \mathop{\mathrm{var}}\nolimits[X^{2}] - 4\mu\mathop{\mathrm{cov}}\nolimits(X, X^{2}) + 4\mu^{2}\mathop{\mathrm{var}}\nolimits[X] = V _ {\sigma^{2}} = \mu _ {4} - \sigma^{4}$; equivalently, setting $\widetilde{X} _ {i} := X _ {i} - \mu$ gives $X _ {i} - \bar{X} _ {n} = \widetilde{X} _ {i} - \bar{\widetilde{X}} _ {n}$ identically for every sample, so $\widehat{\sigma}^{2}$ has the exact same finite-sample law under $X$ as under $\widetilde{X}$ (where $𝔼[\widetilde{X}] = 0$). Finally, to prove consistency $\widehat{V} _ {\sigma^{2}} \xrightarrow{p} V _ {\sigma^{2}}$, note $\widehat{V} _ {\sigma^{2}} = \frac{1}{n}\sum _ {i=1}^{n}((X _ {i} - \bar{X} _ {n})^{2} - \widehat{\sigma}^{2})^{2} = \frac{1}{n}\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})^{4} - (\widehat{\sigma}^{2})^{2} \ge 0$; substituting $X _ {i} - \bar{X} _ {n} = \widetilde{X} _ {i} - \bar{\widetilde{X}} _ {n}$ yields $\frac{1}{n}\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})^{4} = \sum _ {k=0}^{4}\binom{4}{k}(-\bar{\widetilde{X}} _ {n})^{4-k}(\frac{1}{n}\sum _ {i=1}^{n}\widetilde{X} _ {i}^{k}) \xrightarrow{p} 𝔼[\widetilde{X}^{4}] = \mu _ {4}$ by Theorem 7.4 and Theorem 7.7 since $\bar{\widetilde{X}} _ {n} \xrightarrow{p} 0$ and $𝔼\vert\widetilde{X}\vert^{4} \le 8(𝔼[X^{4}] + \mu^{4}) \lt \infty$.

**Note.** Section 11.4 Smooth Functions. Source passage: Ch_11/Ch_11.md, lines 257-310; manuscript p. 229.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
