[Econometrics: records](../README.md) / [`ch04`](README.md)

### Result (4.13 unbiasedness of homoskedastic covariance matrix estimator)

**Depends on:** Definition (4.13 homoskedastic covariance matrix estimator), Result (4.11 unbiasedness of the bias-corrected variance estimator), Assumption 4.3

**Regime.** i.i.d. linear regression with finite second moments with conditional homoskedasticity; inherited: Assumptions 4.1–4.3

**Delivers.** unbiasedness of the classic OLS covariance matrix estimator conditional on the design

**Statement.**
Since $s^{2}$ is conditionally unbiased for $\sigma^{2}$ it is simple to calculate that $\widehat{𝑽} _ {\widehat{\beta}}^{0}$ is conditionally unbiased for $𝑽 _ {\widehat{\beta}}$ under the assumption of homoskedasticity:

**Proof.**

$$
    𝔼\left[\widehat{𝑽} _ {\widehat{\beta}}^{0} \mid 𝑿\right]=\left(𝑿^{\prime} 𝑿\right)^{-1} 𝔼\left[s^{2} \mid 𝑿\right]=\left(𝑿^{\prime} 𝑿\right)^{-1} \sigma^{2}=𝑽 _ {\widehat{\beta}} .
$$

**Note (addendum).** Mathematical completion: Requires $n \gt k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ on the conditioning event, $𝔼[𝒆 \mid 𝑿] = 𝟎$ a.s., and $\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] = \sigma^{2}𝑰 _ {n}$ a.s. (`Assumption 4.1`, `Assumption 4.2`, `Assumption 4.3`); pulling out the $\sigma(𝑿)$-measurable matrix $(𝑿'𝑿)^{-1}$ via `Theorem 2.3` and invoking `Result (4.11 unbiasedness of the bias-corrected variance estimator)` gives $𝔼[\widehat{𝑽} _ {\widehat{\beta}}^{0} \mid 𝑿] = \sigma^{2}(𝑿'𝑿)^{-1} = 𝑽 _ {\widehat{\beta}}$. When homoskedasticity fails (`Assumption 4.2` alone), (4.30) yields $𝔼[\widehat{𝑽} _ {\widehat{\beta}}^{0} \mid 𝑿] = \bigl(\frac{1}{n-k}\sum _ {i=1}^{n}(1 - h _ {ii})\sigma _ {i}^{2}\bigr)(𝑿'𝑿)^{-1}$, which generally differs from $𝑽 _ {\widehat{\beta}} = (𝑿'𝑿)^{-1}(\sum _ {i=1}^{n}X _ {i}X _ {i}'\sigma _ {i}^{2})(𝑿'𝑿)^{-1}$ even asymptotically (`Example (4.13 heteroskedastic variance and kurtosis)`).

**Note.** The calculation immediately following the assertion takes the conditional expectation with the design held fixed. Section 4.13 Covariance Matrix Estimation Under Homoskedasticity. Source passage: Ch_04/Ch_04.md, lines 807-807; proof lines 809-811; manuscript p. 112.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/ResidualsHCAndCluster.lean#L1718-L1754)
