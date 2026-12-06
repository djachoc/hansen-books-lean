[Probability and Statistics: records](../README.md) / [`ch11`](README.md)

### Result (11.3 asymptotic variance of a raw moment)

**Depends on:** Definition (11.3 sample raw moment), Result (11.2 inference for a transformed mean)

**Regime.** i.i.d. observations with finite variance of the mth power, inherited: Result (11.2 inference for a transformed mean).

**Delivers.** Normal limit, a consistent variance estimate and a standard error for the sample raw moment.

**Statement.**
The asymptotic distribution of $\widehat{\mu} _ {m}^{\prime}$ is

$$
    \sqrt{n}\left(\widehat{\mu} _ {m}^{\prime}-\mu _ {m}^{\prime}\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, V _ {m}\right)
$$

where

$$
    V _ {m}=𝔼\left[\left(X^{m}-\mu _ {m}^{\prime}\right)^{2}\right]=𝔼\left[X^{2 m}\right]-\left(𝔼\left[X^{m}\right]\right)^{2}=\mu _ {2 m}-\mu _ {m}^{2} .
$$

A consistent estimator of the asymptotic variance is

$$
    \widehat{V} _ {m}=\frac{1}{n-1} \sum _ {i=1}^{n}\left(X _ {i}^{m}-\widehat{\mu} _ {m}^{\prime}\right)^{2} \xrightarrow[p]{ } V _ {m} .
$$

A standard error for $\widehat{\mu} _ {m}^{\prime}$ is $s\left(\widehat{\mu} _ {m}^{\prime}\right)=\sqrt{n^{-1} \widehat{V} _ {m}}$.

**Proof.** Not proved in source.

**Note (printed slip).** In the variance display Vₘ = 𝔼[(Xᵐ − μ′ₘ)²] = 𝔼[X²ᵐ] − (𝔼[Xᵐ])² = μ₂ₘ − μₘ², the final expression omits the primes on the uncentered moments; read μ′₂ₘ − (μ′ₘ)².

**Note (addendum).** Mathematical completion (omitted proof of raw-moment asymptotics): Assume $X _ {1}, \dots, X _ {n} \in ℝ$ are i.i.d. scalar random variables, $m \in ℕ$ ($m \ge 1$), $𝔼[X^{2m}] \lt \infty$, and $n \ge 2$. By Cauchy-Schwarz (Theorem 4.11), $𝔼\vert X\vert^{m} \le (𝔼[X^{2m}])^{1/2} \lt \infty$, so both $\mu _ {m}^{\prime} = 𝔼[X^{m}]$ and $\mu _ {2m}^{\prime} = 𝔼[X^{2m}]$ exist and are finite (a nondegenerate Gaussian limit $V _ {m} \gt 0$ additionally requires $X^{m}$ to be non-constant almost surely, i.e., $X$ non-constant a.s. for odd $m$ and $\vert X\vert$ non-constant a.s. for even $m$, since Rademacher $X \in \lbrace-1, +1\rbrace$ has $V _ {2} = 0$). Specializing `Result (11.2 inference for a transformed mean)` to the continuous Borel map $g(x) = x^{m}$, we have $𝔼[g(X)^{2}] = 𝔼[X^{2m}] \lt \infty$, $\theta = \mu _ {m}^{\prime}$, $\widehat{\theta} = \widehat{\mu} _ {m}^{\prime}$, $𝑽 _ {\theta} = \mathop{\mathrm{var}}\nolimits[X^{m}] = 𝔼[(X^{m} - \mu _ {m}^{\prime})^{2}] = \mu _ {2m}^{\prime} - (\mu _ {m}^{\prime})^{2} = V _ {m} \ge 0$, and $\widehat{𝑽} _ {\theta} = \widehat{V} _ {m} \ge 0$, yielding $\sqrt{n}(\widehat{\mu} _ {m}^{\prime} - \mu _ {m}^{\prime}) \xrightarrow{d} \mathrm{N}(0, V _ {m})$ and $\widehat{V} _ {m} \xrightarrow{p} V _ {m}$.

**Note.** Section 11.3 Moments. Source passage: Ch_11/Ch_11.md, lines 88-106; manuscript p. 226.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch11/MomentInferenceAndUMVUE.lean#L399-L468)
