[Econometrics: records](../README.md) / [`ch08`](README.md)

### Theorem 8.8

**Depends on:** Definition (8.2 constrained least squares), Assumption 8.1, Theorem 8.7, Exercise 8.13, Assumption 7.2

**Regime.** i.i.d. observations, finite fourth moments of the outcome and regressors, positive definite regressor second moment, valid full-rank restrictions, inherited: Assumptions 7.2, 8.1

**Delivers.** Asymptotic normality of the centered, root-n-scaled constrained least squares estimator with its stated covariance.

**Statement.**
**Theorem 8.8 Asymptotic Distribution of CLS Estimator**
Under Assumptions 7.2 and 8.1, as $n \rightarrow \infty$

$$
    \sqrt{n}\left(\widetilde{\beta} _ {\mathrm{cls}}-\beta\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\mathrm{cls}}\right)
$$

where

$$
    \begin{aligned}
    𝑽 _ {\mathrm{cls}} & =𝑽 _ {\beta}-𝑸 _ {X X}^{-1} 𝑹\left(𝑹^{\prime} 𝑸 _ {X X}^{-1} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta} \cr
    & -𝑽 _ {\beta} 𝑹\left(𝑹^{\prime} 𝑸 _ {X X}^{-1} 𝑹\right)^{-1} 𝑹^{\prime} 𝑸 _ {X X}^{-1} \cr
    & +𝑸 _ {X X}^{-1} 𝑹\left(𝑹^{\prime} 𝑸 _ {X X}^{-1} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta} 𝑹\left(𝑹^{\prime} 𝑸 _ {X X}^{-1} 𝑹\right)^{-1} 𝑹^{\prime} 𝑸 _ {X X}^{-1} .
    \end{aligned}
$$

**Proof.** Not proved in source. The book says: "For a proof see Exercise 8.13."

**Note (addendum).** Mathematical completion (omitted proof of `Theorem 8.8`): Under `Assumption 7.2`, Cauchy–Schwarz / Jensen gives $𝔼[Y^{2}] \le (𝔼[Y^{4}])^{1/2} \lt \infty$ and $𝔼\Vert X\Vert^{2} \le (𝔼\Vert X\Vert^{4})^{1/2} \lt \infty$, so `Assumption 7.1` holds and `Theorem 7.1` delivers $\widehat{𝑸} _ {XX} = n^{-1}\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime} \xrightarrow{p} 𝑸 _ {XX} \gt 0$. Thus $\widehat{𝑾} := \widehat{𝑸} _ {XX}$ satisfies `Assumption 8.2` with deterministic limit $𝑾 = 𝑸 _ {XX} \gt 0$. On the $\text{probability-}(1 - o(1))$ event $\lbrace\widehat{𝑸} _ {XX} \gt 0\rbrace$, `Result (8.5 CLS as minimum distance)` establishes $\widetilde{\beta} _ {\mathrm{cls}} = \widetilde{\beta} _ {\mathrm{md}}(\widehat{𝑸} _ {XX})$ identically, so $\sqrt{n}(\widetilde{\beta} _ {\mathrm{cls}} - \beta) = \sqrt{n}(\widetilde{\beta} _ {\mathrm{md}}(\widehat{𝑸} _ {XX}) - \beta) + o _ {p}(1)$. Specializing `Theorem 8.7` to $𝑾 = 𝑸 _ {X X}$ under `Assumption 7.2` and `Assumption 8.1` immediately yields $\sqrt{n}(\widetilde{\beta} _ {\mathrm{cls}} - \beta) \xrightarrow{d} \mathrm{N}(0, 𝑽 _ {\mathrm{cls}})$ with $𝑽 _ {\mathrm{cls}} = 𝑽 _ {\beta}(𝑸 _ {XX})$. When $\mathop{\mathrm{cov}}\nolimits(XX^{\prime}, e^{2}) = 0$ so $\Omega = \sigma^{2}𝑸 _ {XX}$ and $𝑽 _ {\beta} = \sigma^{2}𝑸 _ {XX}^{-1}$ (`Result (7.3 covariance simplification)`), the last three terms of $𝑽 _ {\mathrm{cls}}$ collapse to $-\sigma^{2}𝑸 _ {XX}^{-1}𝑹(𝑹^{\prime}𝑸 _ {XX}^{-1}𝑹)^{-1}𝑹^{\prime}𝑸 _ {XX}^{-1}$.

**Note.** The book defers the proof to Exercise 8.13, which is marked UNVERIFIED (an exercise posed without a solution). Section 8.6 Asymptotic Distribution. Source passage: Ch_08/Ch_08.md, lines 432-447; manuscript p. 204.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/AsymptoticMDAndNonlinear.lean#L650-L672)
