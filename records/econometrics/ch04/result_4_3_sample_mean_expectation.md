[Econometrics: records](../README.md) / [`ch04`](README.md)

### Result (4.3 sample mean expectation)

**Depends on:** Definition (4.3 intercept-only regression)

**Regime.** Common finite mean of the observations in the intercept-only regression.

**Delivers.** Unbiasedness of the sample mean.

**Statement.**
This shows that the expected value of the least squares estimator (the sample mean) equals the projection coefficient (the population expectation).

**Proof.**
We now calculate the expectation and variance of the estimator $\bar{Y}$. Since the sample mean is a linear function of the observations its expectation is simple to calculate

$$
    𝔼[\bar{Y}]=𝔼\left[\frac{1}{n} \sum _ {i=1}^{n} Y _ {i}\right]=\frac{1}{n} \sum _ {i=1}^{n} 𝔼\left[Y _ {i}\right]=\mu .
$$

**Note (addendum).** Mathematical completion: Exact `Mathlib` / `StatLean` hypotheses require $n \ge 1$ and $Y _ {1}, \dots, Y _ {n} \in L^{1}(ℙ)$ ($𝔼\vert Y _ {i}\vert \lt \infty$) with common mean $𝔼[Y _ {i}] = \mu$ (`hansen_2022_probabilitystatistics :: Theorem 6.1`). Mutual independence (`Assumption 4.1`) is not needed for unbiasedness: by the triangle inequality $𝔼\vert\bar{Y}\vert \le n^{-1}\sum _ {i=1}^{n}𝔼\vert Y _ {i}\vert \lt \infty$, so $\bar{Y} \in L^{1}(ℙ)$ and finite-sum linearity of expectation gives $𝔼[\bar{Y}] = n^{-1}\sum _ {i=1}^{n}𝔼[Y _ {i}] = \mu$ under arbitrary dependence across $i$. Dropping $𝔼\vert Y _ {i}\vert \lt \infty$ falsifies the statement: if $Y _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Cauchy}(0, 1)$, then $\bar{Y} \sim \mathrm{Cauchy}(0, 1)$ and neither $\mu$ nor $𝔼[\bar{Y}]$ exists.

**Note.** The preceding display takes expectations term by term. Section 4.3 Sample Mean. Source passage: Ch_04/Ch_04.md, lines 44-44; proof lines 38-42; manuscript p. 99.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L308-L317)
