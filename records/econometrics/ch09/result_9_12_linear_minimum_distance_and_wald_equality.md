[Econometrics: records](../README.md) / [`ch09`](README.md)

### Result (9.12 linear minimum distance and Wald equality)

**Depends on:** Definition (9.12 minimum distance statistic), Definition (9.9 Wald statistic)

**Regime.** deterministic algebra for linear equality restrictions using the efficient weight and the inverses in the printed formulas

**Delivers.** Exact equality of the efficient minimum distance and Wald statistics for linear restrictions.

**Statement.**
Thus for linear hypotheses $ℍ _ {0}: 𝑹^{\prime} \beta=\theta _ {0}$, the efficient minimum distance statistic $J^{\ast}$ is identical to the Wald statistic (9.6). For nonlinear hypotheses, however, the Wald and minimum distance statistics are different.

**Referenced equations:**

$$
    W=W\left(\theta _ {0}\right)=\left(\widehat{\theta}-\theta _ {0}\right)^{\prime} \widehat{𝑽} _ {\widehat{\theta}}^{-1}\left(\widehat{\theta}-\theta _ {0}\right) \qquad (9.6)
$$

$$
    \widetilde{\beta} _ {\mathrm{emd}}=\widehat{\beta}-\widehat{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widehat{𝑽} _ {\beta} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta}-𝒄\right) . \qquad (8.25)
$$

$$
    J^{\ast}=n\left(\widehat{\beta}-\widetilde{\beta} _ {\mathrm{emd}}\right)^{\prime} \widehat{𝑽} _ {\beta}^{-1}\left(\widehat{\beta}-\widetilde{\beta} _ {\mathrm{emd}}\right) . \qquad (9.10)
$$

**Proof.**
Consider the class of linear hypotheses $ℍ _ {0}: 𝑹^{\prime} \beta=\theta _ {0}$. In this case we know from (8.25) that the efficient minimum distance estimator $\widetilde{\beta} _ {\text {emd }}$ subject to the constraint $𝑹^{\prime} \beta=\theta _ {0}$ is

$$
    \widetilde{\beta} _ {\mathrm{emd}}=\widehat{\beta}-\widehat{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widehat{𝑽} _ {\beta} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta}-\theta _ {0}\right)
$$

and thus

$$
    \widehat{\beta}-\widetilde{\beta} _ {\mathrm{emd}}=\widehat{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widehat{𝑽} _ {\beta} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta}-\theta _ {0}\right) .
$$

Substituting into (9.10) we find

$$
    \begin{aligned}
    J^{\ast} & =n\left(𝑹^{\prime} \widehat{\beta}-\theta _ {0}\right)^{\prime}\left(𝑹^{\prime} \widehat{𝑽} _ {\beta} 𝑹\right)^{-1} 𝑹^{\prime} \widehat{𝑽} _ {\beta} \widehat{𝑽} _ {\boldsymbol{\beta}}^{-1} \widehat{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widehat{𝑽} _ {\beta} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta}-\theta _ {0}\right) \cr
    & =n\left(𝑹^{\prime} \widehat{\beta}-\theta _ {0}\right)^{\prime}\left(𝑹^{\prime} \widehat{𝑽} _ {\beta} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta}-\theta _ {0}\right) \cr
    & =W,
    \end{aligned}
$$

which is the Wald statistic (9.6).

**Note (addendum).** Mathematical completion: Exact finite-sample equality $J^{\ast} = W$ for $ℍ _ {0} : 𝑹^{\prime}\beta = \theta _ {0}$ requires $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$, and symmetric positive definite $\widehat{𝑽} _ {\beta} \gt 0$ (which implies $𝑹^{\prime}\widehat{𝑽} _ {\beta}𝑹 \gt 0$ by `Theorem A.4`, with $\widehat{𝑽} _ {\widehat{\theta}} = n^{-1}𝑹^{\prime}\widehat{𝑽} _ {\beta}𝑹$ matching (9.6)). For nonlinear $r(\beta) = \theta _ {0}$, $J^{\ast}$ and $W$ differ in finite samples: for $k = q = 1$, $n = 1$, $\widehat{V} _ {\beta} = 1$, and $r(\beta) = \beta^{2}$ with $\theta _ {0} = 1$ ($B _ {0} = \lbrace-1, 1\rbrace$), at $\widehat{\beta} = 2$ we have $\widetilde{\beta} _ {\mathrm{emd}} = 1$ and $J^{\ast} = (2 - 1)^{2} = 1$, whereas $\widehat{R} = 2\widehat{\beta} = 4$ gives $W = (2^{2} - 1)^{2}/4^{2} = 9/16 \neq 1$ (and at $\widehat{\beta} = 0$, $J^{\ast} = 1$ remains well-defined whereas $\widehat{R} = 0$ leaves $W$ undefined).

**Note.** The preceding calculation substitutes the linear efficient minimum distance estimator into (9.10) and identifies (9.6). Section 9.12 Minimum Distance Tests. Source passage: Ch_09/Ch_09.md, lines 391-391; proof lines 367-389; manuscript p. 233.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch09/NullTestsAndEquivalences.lean#L889-L974). Also: [`result_9_12_linear_minimum_distance_wald_stat`](../../../lean/Hansen_METRICS/Ch09/NullTestsAndEquivalences.lean#L976-L1011)
