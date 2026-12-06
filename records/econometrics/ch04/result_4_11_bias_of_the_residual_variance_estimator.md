[Econometrics: records](../README.md) / [`ch04`](README.md)

### Result (4.11 bias of the residual variance estimator)

**Depends on:** Definition (4.11 moment estimator of error variance), Result (4.10 conditional moments of residuals), Assumption 4.1, Assumption 4.2, Assumption 4.3, Result (4.6 conditional error covariance matrix), Theorem 3.6

**Regime.** i.i.d. linear regression with finite second moments; the scale form of the bias assumes conditional homoskedasticity; inherited: Assumptions 4.1–4.3

**Delivers.** conditional expectation of the residual mean square and its downward bias under homoskedasticity

**Statement.**
Adding the assumption of conditional homoskedasticity $𝔼\left[e^{2} \mid X\right]=\sigma^{2}$ so that $𝑫=𝑰 _ {n} \sigma^{2}$, then (4.30) simplifies to

$$
    𝔼\left[\widehat{\sigma}^{2} \mid 𝑿\right]=\frac{1}{n} \mathop{\mathrm{tr}}\nolimits\left(𝑴 \sigma^{2}\right)=\sigma^{2}\left(\frac{n-k}{n}\right)
$$

the final equality by (3.22). This calculation shows that $\widehat{\sigma}^{2}$ is biased towards zero. The order of the bias depends on $k / n$, the ratio of the number of estimated coefficients to the sample size.

**Referenced equations:**

$$
    \mathop{\mathrm{tr}}\nolimits 𝑴=n-k . \qquad (3.22)
$$

$$
    \widehat{\sigma}^{2}=n^{-1} \widehat{𝒆}^{\prime} \widehat{𝒆}=n^{-1} 𝒆^{\prime} 𝑴 𝑴 𝒆=n^{-1} 𝒆^{\prime} 𝑴 𝒆 \qquad (3.28)
$$

$$
    \mathop{\mathrm{var}}\nolimits\left[\widehat{e} _ {i} \mid 𝑿\right]=𝔼\left[\widehat{e} _ {i}^{2} \mid 𝑿\right]=\left(1-h _ {i i}\right) \sigma^{2} . \qquad (4.27)
$$

**Proof.**
In the linear regression model we can calculate the expectation of $\widehat{\sigma}^{2}$. From (3.28) and the properties of the trace operator observe that

$$
    \widehat{\sigma}^{2}=\frac{1}{n} 𝒆^{\prime} 𝑴 𝒆=\frac{1}{n} \mathop{\mathrm{tr}}\nolimits\left(𝒆^{\prime} 𝑴 𝒆\right)=\frac{1}{n} \mathop{\mathrm{tr}}\nolimits\left(𝑴 𝒆 𝒆^{\prime}\right) .
$$

Then

$$
    \begin{aligned}
    𝔼\left[\widehat{\sigma}^{2} \mid 𝑿\right] & =\frac{1}{n} \mathop{\mathrm{tr}}\nolimits\left(𝔼\left[𝑴 𝒆 𝒆^{\prime} \mid 𝑿\right]\right) \cr
    & =\frac{1}{n} \mathop{\mathrm{tr}}\nolimits\left(𝑴 𝔼\left[𝒆 𝒆^{\prime} \mid 𝑿\right]\right) \cr
    & =\frac{1}{n} \mathop{\mathrm{tr}}\nolimits(𝑴 𝑫)  \qquad (4.30)\cr
    & =\frac{1}{n} \sum _ {i=1}^{n}\left(1-h _ {i i}\right) \sigma _ {i}^{2} .
    \end{aligned}
$$

The final equality holds because the trace is the sum of the diagonal elements of $𝑴 𝑫$, and because $𝑫$ is diagonal the diagonal elements of $𝑴 𝑫$ are the product of the diagonal elements of $𝑴$ and $𝑫$ which are $1-h _ {i i}$ and $\sigma _ {i}^{2}$, respectively.

Another way to see this is to use (4.27). Note that

$$
    𝔼\left[\widehat{\sigma}^{2} \mid 𝑿\right]=\frac{1}{n} \sum _ {i=1}^{n} 𝔼\left[\widehat{e} _ {i}^{2} \mid 𝑿\right]=\frac{1}{n} \sum _ {i=1}^{n}\left(1-h _ {i i}\right) \sigma^{2}=\left(\frac{n-k}{n}\right) \sigma^{2}
$$

the last equality using Theorem 3.6.

**Note (addendum).** Mathematical completion: Assume $n \ge k \ge 1$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ on the conditioning event, together with `Assumption 4.1` and `Assumption 4.2` for (4.30) (note (4.30) only uses $𝔼[𝒆 \mid 𝑿] = 𝟎$ and $\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] = 𝑫$), plus `Assumption 4.3` for $𝔼[\widehat{\sigma}^{2} \mid 𝑿] = \frac{n-k}{n}\sigma^{2}$ (compare the $k = 1$ sample-variance case in `hansen_2022_probabilitystatistics :: Theorem 6.8`). Strict downward bias $\frac{n-k}{n}\sigma^{2} \lt \sigma^{2}$ holds if and only if $\sigma^{2} \gt 0$ and $k \ge 1$ (if $\sigma^{2} = 0$, $\widehat{\sigma}^{2} = 0$ a.s. is unbiased). Under heteroskedasticity (`Assumption 4.2` without `Assumption 4.3`), if $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$, taking unconditional expectations of (4.30) gives $𝔼[\widehat{\sigma}^{2}] = \sigma^{2} - n^{-1}\sum _ {i=1}^{n}𝔼[h _ {ii}\sigma^{2}(X _ {i})] = \frac{n-k}{n}\sigma^{2} - n^{-1}\sum _ {i=1}^{n}\mathop{\mathrm{cov}}\nolimits(h _ {ii}, \sigma^{2}(X _ {i}))$, so leverage–heteroskedasticity covariance shifts the bias away from $-\frac{k}{n}\sigma^{2}$.

**Note.** Section 4.11 evaluates a trace and gives a second derivation from the individual residual variances. Section 4.11 Estimation of Error Variance. Source passage: Ch_04/Ch_04.md, lines 683-689; proof lines 664-681, 691-697; manuscript p. 110.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/ResidualsHCAndCluster.lean#L409-L457)
