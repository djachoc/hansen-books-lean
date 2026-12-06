[Econometrics: records](../README.md) / [`ch08`](README.md)

### Theorem 8.4

**Depends on:** Definition (8.4 homoskedastic CLS variance estimator), Theorem 8.1, Theorem 8.3, Exercise 8.9

**Regime.** Homoskedastic linear regression with conditional mean-zero errors, conditional second moment σ² and the correct linear restriction (8.1).

**Delivers.** Conditional unbiasedness of the restricted residual variance and the homoskedastic CLS covariance estimator.

**Statement.**
**Theorem 8.4** In the homoskedastic linear regression model (8.14)-(8.15) with $𝔼\left[e^{2} \mid X\right]=\sigma^{2}$, under (8.1), $𝔼\left[s _ {\text {cls }}^{2} \mid 𝑿\right]=\sigma^{2}$ and $𝔼\left[\widehat{𝑽} _ {\widetilde{\beta}}^{0} \mid 𝑿\right]=𝑽 _ {\widetilde{\beta}}^{0}$.

**Referenced equations:**

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e  \qquad (8.14)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼[e \mid X] & =0 . \qquad (8.15)
    \end{aligned}
$$

$$
    𝑹^{\prime} \beta=𝒄 \qquad (8.1)
$$

$$
    s _ {\mathrm{cls}}^{2}=\frac{1}{n-k+q} \sum _ {i=1}^{n} \widetilde{e} _ {i}^{2} \qquad (8.16)
$$

**Proof.**
The estimator (8.16) has the property that it is unbiased for $\sigma^{2}$ under conditional homoskedasticity. To see this, using the properties of Theorem 8.1,

$$
    \begin{aligned}
    (n-k+q) s _ {\mathrm{cls}}^{2} & =\widetilde{𝒆}^{\prime} \widetilde{𝒆} \cr
    & =𝒆^{\prime}\left(𝑰 _ {n}-𝑷+𝑿 𝑨 𝑿^{\prime}\right)\left(𝑰 _ {n}-𝑷+𝑿 𝑨 𝑿^{\prime}\right) 𝒆 \cr
    & =𝒆^{\prime}\left(𝑰 _ {n}-𝑷+𝑿 𝑨 𝑿^{\prime}\right) 𝒆 . \qquad (8.17)
    \end{aligned}
$$

We defer the remainder of the proof to Exercise 8.9.

**Note (addendum).** Mathematical completion (completion of proof deferred to `Exercise 8.9`): Assume $n \ge k \ge 1$, $n - k + q \ge 1$, $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$, $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$, $𝑹^{\prime}\beta = 𝒄$, $𝔼[𝒆 \mid 𝑿] = 0$ a.s., and $𝔼[𝒆𝒆^{\prime} \mid 𝑿] = \sigma^{2}𝑰 _ {n}$ ($\sigma^{2} \in [0, \infty){}$) under independent observations (`Assumption 4.1`). Note that `Assumption 8.1` ($𝑹^{\prime}\beta = 𝒄$) is indispensable: if $𝑹^{\prime}\beta = 𝒄^{\ast} \ne 𝒄$, then $\widetilde{𝒆} = 𝑴 _ {\mathrm{cls}}𝒆 + 𝑿(𝑿^{\prime}𝑿)^{-1}𝑹[𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑹]^{-1}(𝒄^{\ast} - 𝒄)$ gives $𝔼[s _ {\mathrm{cls}}^{2} \mid 𝑿] = \sigma^{2} + (n - k + q)^{-1}(𝒄^{\ast} - 𝒄)^{\prime}[𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑹]^{-1}(𝒄^{\ast} - 𝒄) \gt \sigma^{2}$. To finish the proof from (8.17), set $𝑴 _ {\mathrm{cls}} := 𝑰 _ {n} - 𝑷 + 𝑿𝑨𝑿^{\prime}$ (which is $\sigma(𝑿)$-measurable on $\lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k\rbrace$). Since a scalar equals its ${1 \times 1}$ trace and trace is linear and cyclically invariant (`Definition (A.5 trace)`; `Result (A.5 trace of a matrix product)`), $(n - k + q)s _ {\mathrm{cls}}^{2} = \mathop{\mathrm{tr}}\nolimits(𝒆^{\prime}𝑴 _ {\mathrm{cls}}𝒆) = \mathop{\mathrm{tr}}\nolimits(𝑴 _ {\mathrm{cls}}𝒆𝒆^{\prime}) = \sum _ {i=1}^{n}\sum _ {\ell=1}^{n}[𝑴 _ {\mathrm{cls}}] _ {i\ell}e _ {\ell}e _ {i}$. Because $𝔼\vert e _ {\ell}e _ {i}\vert \le (𝔼[e _ {\ell}^{2}]𝔼[e _ {i}^{2}])^{1/2} = \sigma^{2} \lt \infty$, taking conditional expectations given $𝑿$ term-by-term (`Theorem 2.3`) and applying part 5 of `Theorem 8.1` yields $𝔼[(n - k + q)s _ {\mathrm{cls}}^{2} \mid 𝑿] = \mathop{\mathrm{tr}}\nolimits(𝑴 _ {\mathrm{cls}}𝔼[𝒆𝒆^{\prime} \mid 𝑿]) = \sigma^{2}\mathop{\mathrm{tr}}\nolimits(𝑴 _ {\mathrm{cls}}) = (n - k + q)\sigma^{2}$. Dividing by $n - k + q \ge 1$ gives $𝔼[s _ {\mathrm{cls}}^{2} \mid 𝑿] = \sigma^{2}$, and multiplying by the $\sigma(𝑿)$-measurable matrix $(𝑿^{\prime}𝑿)^{-1} - 𝑨$ gives $𝔼[\widehat{𝑽} _ {\widetilde{\beta}}^{0} \mid 𝑿] = ((𝑿^{\prime}𝑿)^{-1} - 𝑨)\sigma^{2} = 𝑽 _ {\widetilde{\beta}}^{0}$.

**Note.** The argument before the box obtains the residual quadratic form (8.17). The book defers the remainder of the proof to Exercise 8.9, which is marked UNVERIFIED (an exercise posed without a solution). Section 8.4 Finite Sample Properties. Source passage: Ch_08/Ch_08.md, lines 263-263; proof lines 251-261; manuscript p. 201.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/FiniteSampleCLSAndMD.lean#L1060-L1103)
