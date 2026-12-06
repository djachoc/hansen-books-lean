[Econometrics: records](../README.md) / [`ch04`](README.md)

### Definition (4.11 bias-corrected error variance estimator)

**Depends on:** Definition (4.11 moment estimator of error variance)

**Statement.**
Since the bias takes a scale form a classic method to obtain an unbiased estimator is by rescaling. Define

$$
    s^{2}=\frac{1}{n-k} \sum _ {i=1}^{n} \widehat{e} _ {i}^{2} . \qquad (4.31)
$$

Consequently, $s^{2}$ is known as the **bias-corrected estimator** for $\sigma^{2}$ and in empirical practice $s^{2}$ is the most widely used estimator for $\sigma^{2}$.

**Note (addendum).** Mathematical completion: Well-posedness of $s^{2} = (n - k)^{-1}\sum _ {i=1}^{n}\widehat{e} _ {i}^{2} \ge 0$ requires **strict** degrees-of-freedom positivity $n \gt k \ge 1$ as well as $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ (`hansen_2022_probabilitystatistics :: Definition (6.13 bias-corrected variance estimator)`): when $n = k$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, $𝑴 = 𝟎$ forces $\widehat{𝒆} = 𝟎$ identically so $s^{2} = 0/0$ is undefined, and no unbiased estimator $g(𝒀, 𝑿)$ of $\sigma^{2}$ exists because $𝔼[𝒀 \mid 𝑿] = 𝑿\beta$ spans all of $ℝ^{n}$ as $\beta$ varies over $ℝ^{n}$ (testing point-mass errors $\sigma^{2} = 0$ forces $g(𝑿\beta, 𝑿) = 0$ for all $\beta \in ℝ^{n}$, i.e. $g(𝒚, 𝑿) \equiv 0$).

**Note.** Section 4.11 Estimation of Error Variance. Source passage: Ch_04/Ch_04.md, lines 699-703, 706-706; manuscript p. 110.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
