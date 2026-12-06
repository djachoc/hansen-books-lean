[Econometrics: records](../README.md) / [`ch04`](README.md)

### Result (4.7 unconditional OLS moments)

**Depends on:** Theorem 4.1, Theorem 4.2, Theorem 4.3, Theorem 2.1, Theorem 2.8

**Regime.** i.i.d. linear regression with jointly normal regressors and errors, n > k for the mean and n − k > 1 for the variance; inherited: Theorem 4.3.

**Delivers.** Unconditional unbiasedness and unconditional covariance of OLS.

**Statement.**
Hence $\widehat{\beta}$ is unconditionally unbiased as asserted.

Furthermore, if $n-k\gt1$ then $𝔼\Vert\widehat{\beta}\Vert^{2}\lt\infty$ and $\widehat{\beta}$ has a finite unconditional variance.
Using Theorem 2.8 we can calculate explicitly that

$$
    \mathop{\mathrm{var}}\nolimits[\widehat{\beta}]=𝔼[\mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]]+\mathop{\mathrm{var}}\nolimits[𝔼[\widehat{\beta} \mid 𝑿]]=𝔼\left[\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝑫 𝑿\right)\left(𝑿^{\prime} 𝑿\right)^{-1}\right]
$$

the second equality because $𝔼[\widehat{\beta} \mid 𝑿]=\beta$ has zero variance. In the homoskedastic case this simplifies to

$$
    \mathop{\mathrm{var}}\nolimits[\widehat{\beta}]=\sigma^{2} 𝔼\left[\left(𝑿^{\prime} 𝑿\right)^{-1}\right] .
$$

In both cases the expectation cannot pass through the matrix inverse because this is a nonlinear function. Thus there is not a simple expression for the unconditional variance, other than stating that is it the expectation of the conditional variance.

**Proof.**
The law of iterated expectations (Theorem 2.1) combined with Theorems 4.1 and 4.3 allow us to deduce that the least squares estimator is unconditionally unbiased.
Under the normality assumption Theorem 4.3 allows us to apply the law of iterated expectations, and thus using Theorems 4.1 we deduce that if $n\gt k$

$$
    𝔼[\widehat{\beta}]=𝔼[𝔼[\widehat{\beta} \mid 𝑿]]=\beta .
$$

**Note (addendum).** Mathematical completion: Under the hypotheses of `Theorem 4.3`, applying `Theorem 2.1` (Law of Iterated Expectations) to pass from $𝔼[\widehat{\beta} \mid 𝑿] = \beta$ a.s. to $𝔼[\widehat{\beta}] = \beta$ crucially requires unconditional $L^{1}$ integrability $𝔼\Vert\widehat{\beta}\Vert \lt \infty$, which holds if and only if $1 \lt n - k + 1 \iff n \gt k$ (counterexample at $n = k$: for $n = k = 1$, $X _ {1} \sim \mathrm{N}(0, 1) \perp e _ {1} \sim \mathrm{N}(0, 1)$, $\widehat{\beta} - \beta = e _ {1}/X _ {1} \sim \mathrm{Cauchy}(0, 1)$ satisfies $𝔼[\widehat{\beta} \mid X _ {1}] = \beta$ a.s. yet $𝔼\vert\widehat{\beta}\vert = +\infty$). Likewise, `Theorem 2.8` (Law of Total Variance) requires $𝔼\Vert\widehat{\beta}\Vert^{2} \lt \infty$, which holds iff $2 \lt n - k + 1 \iff n - k \gt 1$. In the homoskedastic zero-mean Gaussian design $X _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N} _ {k}(𝟎, \Sigma _ {XX})$ ($\Sigma _ {XX} \gt 0$, $n - k \gt 1$), $𝑿'𝑿 \sim W _ {k}(n, \Sigma _ {XX})$ has exact inverted-Wishart mean $𝔼[(𝑿'𝑿)^{-1}] = (n - k - 1)^{-1}\Sigma _ {XX}^{-1}$ (Gupta and Nagar (1999, Section 3.4)), strictly exceeding $(𝔼[𝑿'𝑿])^{-1} = n^{-1}\Sigma _ {XX}^{-1}$ in the Loewner order by matrix convexity of $𝑨 \mapsto 𝑨^{-1}$ on $\lbrace 𝑨 \gt 𝟎\rbrace$.

**Note.** The preceding calculation derives unbiasedness by iterated expectation. The statement itself gives the total-variance calculation and explains why the second term vanishes. Section 4.7 Unconditional Moments. Source passage: Ch_04/Ch_04.md, lines 321-336; proof lines 314-319; manuscript p. 104.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L4706-L5160)
