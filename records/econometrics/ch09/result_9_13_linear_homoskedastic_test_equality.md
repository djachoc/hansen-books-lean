[Econometrics: records](../README.md) / [`ch09`](README.md)

### Result (9.13 linear homoskedastic test equality)

**Depends on:** Definition (9.13 homoskedastic minimum distance statistic), Definition (9.10 homoskedastic Wald statistic)

**Regime.** deterministic algebra for linear equality restrictions, the homoskedastic covariance formula and the inverses displayed in the calculation

**Delivers.** Exact equality of the homoskedastic minimum distance and Wald statistics for linear restrictions.

**Statement.**
This is the homoskedastic Wald statistic (9.7). Thus for testing linear hypotheses, homoskedastic minimum distance and Wald statistics agree.

**Referenced equations:**

$$
    W^{0}=\left(𝑹^{\prime} \widehat{\beta}-\theta _ {0}\right)^{\prime}\left(𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta}-\theta _ {0}\right) / s^{2} . \qquad (9.7)
$$

$$
    \widetilde{\beta} _ {\mathrm{cls}}=\widehat{\beta} _ {\mathrm{ols}}-\widehat{𝑸} _ {X X}^{-1} 𝑹\left(𝑹^{\prime} \widehat{𝑸} _ {X X}^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{ols}}-𝒄\right) . \qquad (8.9)
$$

**Proof.**
In the special case of linear hypotheses $ℍ _ {0}: 𝑹^{\prime} \beta=\theta _ {0}$, the constrained least squares estimator subject to $𝑹^{\prime} \beta=\theta _ {0}$ has the solution (8.9)

$$
    \widetilde{\beta} _ {\mathrm{cls}}=\widehat{\beta}-\widehat{𝑸} _ {X X}^{-1} 𝑹\left(𝑹^{\prime} \widehat{𝑸} _ {X X}^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta}-\theta _ {0}\right)
$$

and solving we find

$$
    J^{0}=n\left(𝑹^{\prime} \widehat{\beta}-\theta _ {0}\right)^{\prime}\left(𝑹^{\prime} \widehat{𝑸} _ {X X}^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta}-\theta _ {0}\right) / s^{2}=W^{0} .
$$

**Note (addendum).** Mathematical completion: Requires $n \gt k$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$, and $s^{2} \gt 0$: substituting $\widehat{\beta} - \widetilde{\beta} _ {\mathrm{cls}} = \widehat{𝑸} _ {XX}^{-1}𝑹(𝑹^{\prime}\widehat{𝑸} _ {XX}^{-1}𝑹)^{-1}(𝑹^{\prime}\widehat{\beta} - \theta _ {0})$ from (8.9) into $J^{0} = n(\widehat{\beta} - \widetilde{\beta} _ {\mathrm{cls}})^{\prime}\widehat{𝑸} _ {XX}(\widehat{\beta} - \widetilde{\beta} _ {\mathrm{cls}})/s^{2}$ and using $\widehat{𝑸} _ {XX} = n^{-1}𝑿^{\prime}𝑿$ gives $n(𝑹^{\prime}\widehat{𝑸} _ {XX}^{-1}𝑹)^{-1} = (𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑹)^{-1}$, matching (9.7) $W^{0}$ identically.

**Note.** The preceding calculation uses the explicit constrained least squares solution. Section 9.13 Minimum Distance Tests Under Homoskedasticity. Source passage: Ch_09/Ch_09.md, lines 454-454; proof lines 442-452; manuscript p. 234.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch09/NullTestsAndEquivalences.lean#L2069-L2137). Also: [`result_9_13_linear_homoskedastic_test_equality_stat`](../../../lean/Hansen_METRICS/Ch09/NullTestsAndEquivalences.lean#L2139-L2169)
