[Econometrics: records](../README.md) / [`exercises_ch28`](README.md)

### Exercise 28.8

**Depends on:** Definition (28.2 weighted mean-squared error), Definition (28.23 restricted James-Stein shrinkage estimator), Theorem 28.12

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 28.8** Prove Theorem 28.14 for the simpler case of the unadjusted (not positive part) Stein estimator $\widetilde{\theta}, 𝑽=𝑰 _ {K}$ and $r=0$.

Extra challenge: Show under these assumptions that

$$
    \begin{aligned}
    \text { wmse }[\tilde{\theta}] & =K-(q-2)^{2} J _ {q}\left(\lambda _ {R}\right) \cr
    \lambda _ {𝑹} & =\theta^{\prime} 𝑹\left(𝑹^{\prime} 𝑹\right)^{-1} 𝑹^{\prime} \theta .
    \end{aligned}
$$

**Note (printed slip).** The extra-challenge display uses the symbol $J _ q(\lambda _ R)$ without defining it in Chapter 28 (denoting $𝔼[Q _ q^{-1}]$ for $Q _ q\sim\chi _ q^2(\lambda _ {𝑹})$, cf. Theorem 28.12) and writes unbolded subscript $R$ in $\lambda _ R$ on the first line alongside bold $𝑹$ in $\lambda _ {𝑹}$ on the second line.

**Note (addendum).** Mathematical completion (problem hypotheses): Complementing the printed-slip note ($J _ {q}(\lambda _ {𝑹}) := 𝔼[Q _ {q}^{-1}]$ for $Q _ {q} \sim \chi _ {q}^{2}(\lambda _ {𝑹}){}$), assume $\widehat{\theta} \sim \mathrm{N}(\theta, 𝑰 _ {K})$, $𝑹 \in ℝ^{K \times q}$ has full column rank $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ with $2 \lt q \le K$ (so $𝑹^{\prime}𝑹 \gt 0$ is invertible), $𝑾 = 𝑰 _ {K}$, define the unadjusted restricted Stein estimator as $\widetilde{\theta} := \widehat{\theta} - \frac{q - 2}{\Vert\widehat{\theta} - \widehat{\theta} _ {𝑹}\Vert^{2}}(\widehat{\theta} - \widehat{\theta} _ {𝑹})$ where $\widehat{\theta} _ {𝑹} = (𝑰 _ {K} - 𝑹(𝑹^{\prime}𝑹)^{-1}𝑹^{\prime})\widehat{\theta}$, and read the dominance claim of `Theorem 28.14` for $\widetilde{\theta}$ as $\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}] \lt \mathop{\mathrm{wmse}}\nolimits[\widehat{\theta}] = K$.

**Note.** Asks for a proof of a special case of Theorem 28.14 (for the unadjusted restricted Stein estimator $\widetilde{\theta}$ with $𝑽=𝑰 _ K$ and $𝒓=0$). Section 28.33 Exercises. Source passage: Ch_28/Ch_28.md, lines 1950-1959; manuscript p. 920.
