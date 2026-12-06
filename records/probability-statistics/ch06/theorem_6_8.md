[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Theorem 6.8

**Depends on:** Result (6.13 decomposition of the sample variance), Result (6.13 unbiased variance estimator with known mean), Theorem 6.3, Theorem 6.1

**Regime.** i.i.d. observations with finite second moment.

**Delivers.** Expectation and downward bias of the plug-in sample variance.

**Statement.**
**Theorem 6.8** If $𝔼\left[X^{2}\right]\lt\infty$ then $𝔼\left[\widehat{\sigma}^{2}\right]=\left(1-\frac{1}{n}\right) \sigma^{2}$.

**Proof.**
We can see immediately that $\widehat{\sigma}^{2}$ is biased towards zero.
Furthermore we can calculate the exact bias. Since $𝔼\left[\widetilde{\sigma}^{2}\right]=\sigma^{2}$ and $𝔼\left[\left(\bar{X} _ {n}-\mu\right)^{2}\right]=\sigma^{2} / n$ we find the following.

$$
    𝔼\left[\widehat{\sigma}^{2}\right]=\sigma^{2}-\frac{\sigma^{2}}{n}=\left(1-\frac{1}{n}\right) \sigma^{2}\lt\sigma^{2} .
$$

**Note (addendum).** Mathematical completion: Holds for every $n \ge 1$ and any pairwise uncorrelated observations $X _ {1}, \dots, X _ {n}$ with common mean $\mu$ and common finite variance $\sigma^{2} \lt \infty$ (at $n = 1$, $\widehat{\sigma}^{2} = 0$ identically and $(1 - \frac{1}{1})\sigma^{2} = 0$; this is the $k = 1$ intercept case of $𝔼[\widehat{\sigma}^{2} \mid 𝑿] = (1 - \frac{k}{n})\sigma^{2}$ in `hansen_2022_econometrics :: Result (4.11 bias of the residual variance estimator)`). Note that the strict inequality $(1 - \frac{1}{n})\sigma^{2} \lt \sigma^{2}$ printed at the end of the proof holds if and only if $\sigma^{2} \gt 0$: when $\sigma^{2} = 0$ ($X = \mu$ a.s.), $\widehat{\sigma}^{2} = 0$ a.s. and $𝔼[\widehat{\sigma}^{2}] = 0 = \sigma^{2}$ is unbiased. Notice also the finite-sample bias-variance tradeoff (Theorem 6.5): under $X _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(\mu, \sigma^{2})$ ($n \ge 2$, Theorem 6.12), $\mathop{\mathrm{mse}}\nolimits[\widehat{\sigma}^{2}] = \frac{2(n - 1)}{n^{2}}\sigma^{4} + \frac{1}{n^{2}}\sigma^{4} = \frac{2n - 1}{n^{2}}\sigma^{4} \lt \frac{2}{n - 1}\sigma^{4} = \mathop{\mathrm{mse}}\nolimits[s^{2}]$, and among all scale multiples $c\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})^{2}$ the unique MSE minimizer is $c = \frac{1}{n + 1}$ with MSE $\frac{2}{n + 1}\sigma^{4}$.

**Note.** Immediately before the theorem, the book takes expectations in the decomposition. The variance decomposition used in this calculation is tied to Exercise 6.8, which is UNVERIFIED as a posed exercise. Section 6.13 Estimation of Variance. Source passage: Ch_06/Ch_06.md, lines 496-496; proof lines 489-494; manuscript p. 139.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/SampleVarianceAndVector.lean#L150-L171). Also: [`theorem_6_8_uncorrelated`](../../../lean/Hansen_PSE/Ch06/SampleVarianceAndVector.lean#L636-L666)
