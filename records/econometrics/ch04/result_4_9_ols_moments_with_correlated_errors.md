[Econometrics: records](../README.md) / [`ch04`](README.md)

### Result (4.9 OLS moments with correlated errors)

**Depends on:** Definition (4.9 generalized linear regression covariance model), Exercise 4.5

**Regime.** Possibly correlated or heteroskedastic errors, zero conditional mean, scaled positive definite conditional covariance and full column rank.

**Delivers.** Conditional mean and conditional covariance of OLS with a general error covariance matrix.

**Statement.**
Under these assumptions, by arguments similar to the previous sections we can calculate the expectation and variance of the OLS estimator:

$$
    \begin{gathered}
    𝔼[\widehat{\beta} \mid 𝑿]=\beta  \qquad (4.20)
    \end{gathered}
$$

$$
    \begin{gathered}
    \mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]=\sigma^{2}\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} \Sigma 𝑿\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \qquad (4.21)
    \end{gathered}
$$

**Proof.** Not proved in source. The book says: “(see Exercise 4.5).”

**Note (addendum).** Mathematical completion (omitted proof of (4.20)–(4.21) and Zyskind's OLS = GLS equivalence): Assume $n \ge k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ on the conditioning event, $𝔼[𝒆 \mid 𝑿] = 𝟎$ a.s. (4.18), and $\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] = 𝔼[𝒆𝒆' \mid 𝑿] = \sigma^{2}\Sigma$ a.s. (4.19) for $0 \le \sigma^{2} \lt \infty$ and a $\sigma(𝑿)$-measurable symmetric matrix $\Sigma \ge 𝟎$ with $\mathop{\mathrm{tr}}\nolimits(\Sigma) \lt \infty$ a.s. (making the proof self-contained without unverified `Exercise 4.5`; note $\Sigma \gt 𝟎$ is not required for (4.20)–(4.21)). Substituting $𝒀 = 𝑿\beta + 𝒆$ into $\widehat{\beta} = (𝑿'𝑿)^{-1}𝑿'𝒀$ gives $\widehat{\beta} - \beta = (𝑿'𝑿)^{-1}𝑿'𝒆$. Pulling out the $\sigma(𝑿)$-measurable matrix $(𝑿'𝑿)^{-1}𝑿'$ via `Theorem 2.3` yields $𝔼[\widehat{\beta} - \beta \mid 𝑿] = (𝑿'𝑿)^{-1}𝑿'𝔼[𝒆 \mid 𝑿] = 𝟎$ a.s., proving (4.20), and $\mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿] = 𝔼[(\widehat{\beta} - \beta)(\widehat{\beta} - \beta)' \mid 𝑿] = (𝑿'𝑿)^{-1}𝑿'𝔼[𝒆𝒆' \mid 𝑿]𝑿(𝑿'𝑿)^{-1} = \sigma^{2}(𝑿'𝑿)^{-1}(𝑿'\Sigma 𝑿)(𝑿'𝑿)^{-1}$, proving (4.21). Furthermore, when $\Sigma \gt 𝟎$ and $\sigma^{2} \gt 0$, **Zyskind's theorem** (Zyskind (1967, Theorem 2)) characterizes when OLS loses no efficiency relative to GLS: $(𝑿'𝑿)^{-1}(𝑿'\Sigma 𝑿)(𝑿'𝑿)^{-1} = (𝑿'\Sigma^{-1}𝑿)^{-1}$ (equivalently $\widehat{\beta} = \widetilde{\beta} _ {\mathrm{gls}}$ for all $𝒀 \in ℝ^{n}$) **if and only if** $\Sigma 𝑷 = 𝑷\Sigma$ where $𝑷 = 𝑿(𝑿'𝑿)^{-1}𝑿'$, i.e., $\mathop{\mathrm{col}}\nolimits(𝑿)$ is a $\Sigma$-invariant subspace ($\Sigma 𝑿 = 𝑿𝑸$ for some $k \times k$ matrix $𝑸$).

**Note.** The book defers the proof to Exercise 4.5, which is marked UNVERIFIED (an exercise posed without a solution). Section 4.9 Generalized Least Squares. Source passage: Ch_04/Ch_04.md, lines 494-506; manuscript p. 107.

**Note (references).** (1) Zyskind, G. (1967). "On canonical forms, non-negative covariance matrices and best and simple least squares linear estimators in linear models." The Annals of Mathematical Statistics, 38(4), 1092–1109. · [DOI 10.1214/aoms/1177698779](https://doi.org/10.1214/aoms/1177698779)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L6133-L6151)
