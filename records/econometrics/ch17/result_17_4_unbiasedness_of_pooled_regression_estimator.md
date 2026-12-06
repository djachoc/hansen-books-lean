[Econometrics: records](../README.md) / [`ch17`](README.md)

### Result (17.4 unbiasedness of pooled regression estimator)

**Depends on:** Definition (17.4 pooled regression model and estimator)

**Regime.** panel regression model under strict mean independence (17.2); conditional on full-sample regressor matrix X (implicitly full column rank)

**Delivers.** finite-sample conditional unbiasedness of the pooled OLS estimator

**Statement.**
Using (17.2)

$$
    𝔼\left[\widehat{\beta} _ {\text {pool }} \mid 𝑿\right]=\beta+\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} 𝑿 _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} 𝔼\left[𝒆 _ {i} \mid 𝑿 _ {i}\right]\right)=\beta
$$

so $\widehat{\beta} _ {\text {pool }}$ is unbiased for $\beta$.

**Referenced equations:**

$$
    𝔼\left[e _ {i t} \mid 𝑿 _ {i}\right]=0 . \qquad (17.2)
$$

**Proof.**
We now describe some statistical properties of $\widehat{\beta} _ {\text {pool }}$ under (17.2). First, notice that by linearity and the cluster-level notation we can write the estimator as

$$
    \widehat{\beta} _ {\text {pool }}=\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} 𝑿 _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime}\left(𝑿 _ {i} \beta+𝒆 _ {i}\right)\right)=\beta+\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} 𝑿 _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} 𝒆 _ {i}\right) .
$$

**Note (addendum).** Mathematical completion (complete hypotheses and proof): Assume $𝒀 = 𝑿\beta + 𝒆$ on $(\Omega, ℱ, ℙ)$ with deterministic observation sets $S _ {i}$ (or selection indicators conditioned upon alongside $𝑿$ with $𝔼[𝒆 _ {i} \mid 𝑿, 𝑺] = 𝟎$), integrability $𝔼\Vert 𝒆 _ {i}\Vert \lt \infty$ for $i = 1, \dots, N$, full column rank $𝑿^{\prime}𝑿 = \sum _ {i=1}^{N}𝑿 _ {i}^{\prime}𝑿 _ {i} \gt 0$ on the conditioning event, and *full-sample* strict conditional mean independence $𝔼[𝒆 _ {i} \mid 𝑿] = 𝟎$ a.s. for every $i = 1, \dots, N$: note that (17.2) states $𝔼[e _ {it} \mid 𝑿 _ {i}] = 0$ given unit $i$'s own regressors $𝑿 _ {i}$, which equals $𝔼[e _ {it} \mid 𝑿] = 0$ when $(𝒆 _ {1}, 𝑿 _ {1}), \dots, (𝒆 _ {N}, 𝑿 _ {N})$ are mutually independent across individuals, whereas without cross-individual independence (17.2) alone does not imply $𝔼[\widehat{\beta} _ {\mathrm{pool}} \mid 𝑿] = \beta$ (for instance, if $N = 2, T = 1$, $X _ {1}, X _ {2} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, $e _ {1} = X _ {2}$, and $e _ {2} = 0$, then $𝔼[e _ {i} \mid X _ {i}] = 0$ for $i = 1, 2$ yet $𝔼[\widehat{\beta} _ {\mathrm{pool}} \mid X _ {1}, X _ {2}] = \beta + X _ {1}X _ {2}/(X _ {1}^{2} + X _ {2}^{2}) \ne \beta$). Under $\sum _ {i=1}^{N}𝑿 _ {i}^{\prime}𝑿 _ {i} \gt 0$ and $𝔼[𝒆 _ {i} \mid 𝑿] = 𝟎$, $𝑸 _ {n} := \sum _ {i=1}^{N}𝑿 _ {i}^{\prime}𝑿 _ {i}$ is $\sigma(𝑿)$-measurable and invertible, so `Theorem 2.3` (pulling out $\sigma(𝑿)$-measurable factors) gives $𝔼[\widehat{\beta} _ {\mathrm{pool}} \mid 𝑿] = \beta + 𝑸 _ {n}^{-1}\sum _ {i=1}^{N}𝑿 _ {i}^{\prime}𝔼[𝒆 _ {i} \mid 𝑿] = \beta$ a.s.; if additionally $𝔼\Vert\widehat{\beta} _ {\mathrm{pool}}\Vert \lt \infty$ (e.g., $𝔼\Vert 𝑸 _ {n}^{-1}𝑿^{\prime}\Vert \lt \infty$ under independent errors), `Theorem 2.1` yields unconditional unbiasedness $𝔼[\widehat{\beta} _ {\mathrm{pool}}] = \beta$.

**Note.** Derived immediately preceding the conditional expectation display via the cluster-level linear expansion of the pooled estimator. Section 17.4 Pooled Regression. Source passage: Ch_17/Ch_17.md, lines 113-119; proof lines 107-111; manuscript p. 603-604.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/FiniteMoments.lean#L13-L26)
