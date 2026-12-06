[Econometrics: records](../README.md) / [`ch04`](README.md)

### Result (4.11 unbiasedness of the bias-corrected variance estimator)

**Depends on:** Definition (4.11 bias-corrected error variance estimator), Result (4.11 bias of the residual variance estimator), Assumption 4.3, Result (4.10 conditional moments of residuals), Theorem 3.6

**Regime.** i.i.d. linear regression with finite second moments with conditional homoskedasticity; inherited: Assumptions 4.1–4.3

**Delivers.** conditional and unconditional unbiasedness for the error variance

**Statement.**
By the above calculation $𝔼\left[s^{2} \mid 𝑿\right]=\sigma^{2}$ and $𝔼\left[s^{2}\right]=\sigma^{2}$. Hence the estimator $s^{2}$ is unbiased for $\sigma^{2}$.

**Referenced equations:**

$$
    \mathop{\mathrm{var}}\nolimits\left[\widehat{e} _ {i} \mid 𝑿\right]=𝔼\left[\widehat{e} _ {i}^{2} \mid 𝑿\right]=\left(1-h _ {i i}\right) \sigma^{2} . \qquad (4.27)
$$

**Proof.**
Another way to see this is to use (4.27). Note that

$$
    𝔼\left[\widehat{\sigma}^{2} \mid 𝑿\right]=\frac{1}{n} \sum _ {i=1}^{n} 𝔼\left[\widehat{e} _ {i}^{2} \mid 𝑿\right]=\frac{1}{n} \sum _ {i=1}^{n}\left(1-h _ {i i}\right) \sigma^{2}=\left(\frac{n-k}{n}\right) \sigma^{2}
$$

the last equality using Theorem 3.6.

**Note (addendum).** Mathematical completion: Requires $n \gt k \ge 1$, $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$, and conditional homoskedastic uncorrelatedness $𝔼[𝒆 \mid 𝑿] = 𝟎$, $\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] = \sigma^{2}𝑰 _ {n}$ a.s. (implied by `Assumption 4.1`, `Assumption 4.2`, and `Assumption 4.3`; compare `hansen_2022_probabilitystatistics :: Theorem 6.9`). On $\lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k\rbrace$, $𝔼[s^{2} \mid 𝑿] = \frac{n}{n-k}𝔼[\widehat{\sigma}^{2} \mid 𝑿] = \frac{n}{n-k}\frac{n-k}{n}\sigma^{2} = \sigma^{2}$ a.s.; furthermore, because $s^{2} \ge 0$ is nonnegative, Tonelli's theorem immediately gives $𝔼[s^{2}] = 𝔼[𝔼[s^{2} \mid 𝑿]] = \sigma^{2} \lt \infty$ unconditionally **without** needing any moment or Gaussianity condition on $(𝑿'𝑿)^{-1}$ (in sharp contrast to $𝔼[\widehat{\beta}]$ in `Result (4.7 unconditional OLS moments)`!). Under heteroskedasticity, however, $𝔼[s^{2} \mid 𝑿] = \frac{1}{n-k}\sum _ {i=1}^{n}(1 - h _ {ii})\sigma _ {i}^{2}$ is generally biased unless $\sum _ {i=1}^{n}(h _ {ii} - \frac{k}{n})\sigma _ {i}^{2} = 0$.

**Note.** The author refers to the preceding expectation calculation before applying the rescaling (4.31). Section 4.11 Estimation of Error Variance. Source passage: Ch_04/Ch_04.md, lines 705-705; proof lines 691-697; manuscript p. 110.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/ResidualsHCAndCluster.lean#L492-L725)
