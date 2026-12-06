[Econometrics: records](../README.md) / [`ch02`](README.md)

### Result (2.12 average conditional error variance)

**Depends on:** Definition 2.2, Definition (2.10 regression variance), Theorem 2.1

**Regime.** Population regression error with zero conditional mean and finite second moment.

**Delivers.** Unconditional error variance as the mean of the conditional variance.

**Statement.**
That is, the unconditional error variance is the average conditional variance.

**Proof.**
The regression error has a conditional mean of zero, so its unconditional error variance equals the expected conditional variance, or equivalently can be found by the law of iterated expectations.

$$
    \sigma^{2}=𝔼\left[e^{2}\right]=𝔼\left[𝔼\left[e^{2} \mid X\right]\right]=𝔼\left[\sigma^{2}(X)\right] .
$$

**Note (addendum).** Mathematical completion: Assumes $𝔼\vert Y\vert \lt \infty$ and $𝔼[e^{2}] \lt \infty$ (both of which hold under $𝔼[Y^{2}] \lt \infty$ by `Theorem 2.5`; note the converse subtlety that $𝔼\vert Y\vert \lt \infty$ and $𝔼[e^{2}] \lt \infty$ do not imply $𝔼[Y^{2}] \lt \infty$ when $𝔼[m(X)^{2}] = \infty$, e.g., $Y = X$ with $𝔼\vert X\vert \lt \infty$ and $𝔼[X^{2}] = \infty$ gives $e \equiv 0$ and $\sigma^{2} = 0 \lt \infty$). Under $𝔼\vert Y\vert \lt \infty$ and $𝔼[e^{2}] \lt \infty$, `Theorem 2.4` part 2 gives $𝔼[e] = 0$ so $\sigma^{2} = \mathop{\mathrm{var}}\nolimits[e] = 𝔼[e^{2}]$, and applying `Theorem 2.1` to $e^{2} \in L^{1}(ℙ)$ yields $\sigma^{2} = 𝔼[𝔼[e^{2} \mid X]] = 𝔼[\sigma^{2}(X)]$.

**Note.** The preceding paragraph applies iterated expectations to the squared CEF error. Section 2.12 Conditional Variance. Source passage: Ch_02/Ch_02.md, lines 597-597; proof lines 591-595; manuscript p. 27.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L428-L442). Also: [`result_2_12_average_conditional_error_variance_of_memLp_error`](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L886-L899)
