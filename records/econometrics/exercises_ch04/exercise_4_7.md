[Econometrics: records](../README.md) / [`exercises_ch04`](README.md)

### Exercise 4.7

**Depends on:** Definition (4.9 generalized least squares estimator), Definition (4.9 generalized linear regression covariance model)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.7** Let $\widetilde{\beta}$ be the GLS estimator (4.22) under the assumptions (4.18) and (4.19). Assume that $\Sigma$ is known and $\sigma^{2}$ is fdunknown. Define the residual vector $\widetilde{𝒆}=𝒀-𝑿 \widetilde{\beta}$, and an estimator for $\sigma^{2}$

$$
    \widetilde{\sigma}^{2}=\frac{1}{n-k} \widetilde{𝒆}^{\prime} \Sigma^{-1} \widetilde{𝒆} .
$$

(a) Show (4.23).

(b) Show (4.24).

(c) Prove that $\widetilde{𝒆}=𝑴 _ {1} 𝒆$, where $𝑴 _ {1}=𝑰-𝑿\left(𝑿^{\prime} \Sigma^{-1} 𝑿\right)^{-1} 𝑿^{\prime} \Sigma^{-1}$.

(d) Prove that $𝑴 _ {1}^{\prime} \Sigma^{-1} 𝑴 _ {1}=\Sigma^{-1}-\Sigma^{-1} 𝑿\left(𝑿^{\prime} \Sigma^{-1} 𝑿\right)^{-1} 𝑿^{\prime} \Sigma^{-1}$.

(e) Find $𝔼\left[\widetilde{\sigma}^{2} \mid 𝑿\right]$.

(f) Is $\widetilde{\sigma}^{2}$ a reasonable estimator for $\sigma^{2}$ ?

**Referenced equations:**

$$
    \begin{aligned}
    \widetilde{\beta} _ {\text {gls }} & =\left(\widetilde{𝑿}^{\prime} \widetilde{𝑿}\right)^{-1} \widetilde{𝑿}^{\prime} \widetilde{𝒀} \cr
    & =\left(\left(\Sigma^{-1 / 2} 𝑿\right)^{\prime}\left(\Sigma^{-1 / 2} 𝑿\right)\right)^{-1}\left(\Sigma^{-1 / 2} 𝑿\right)^{\prime}\left(\Sigma^{-1 / 2} 𝒀\right) \cr
    & =\left(𝑿^{\prime} \Sigma^{-1} 𝑿\right)^{-1} 𝑿^{\prime} \Sigma^{-1} 𝒀 . \qquad (4.22)
    \end{aligned}
$$

$$
    \begin{gathered}
    𝔼[𝒆 \mid 𝑿]=0  \qquad (4.18)
    \end{gathered}
$$

$$
    \begin{gathered}
    \mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿]=\Sigma \sigma^{2} \qquad (4.19)
    \end{gathered}
$$

$$
    \begin{gathered}
    𝔼\left[\widetilde{\beta} _ {\text {gls }} \mid 𝑿\right]=\beta  \qquad (4.23)
    \end{gathered}
$$

$$
    \begin{gathered}
    \mathop{\mathrm{var}}\nolimits\left[\widetilde{\beta} _ {\text {gls }} \mid 𝑿\right]=\sigma^{2}\left(𝑿^{\prime} \Sigma^{-1} 𝑿\right)^{-1} . \qquad (4.24)
    \end{gathered}
$$

**Note (printed slip).** The exercise prints “σ² is fdunknown”. Read “σ² is unknown”.

**Note (addendum).** Mathematical completion (problem hypotheses): Well-posedness of $\widetilde{\beta} _ {\mathrm{gls}}$ and $\widetilde{\sigma}^{2} = (n - k)^{-1}\widetilde{𝒆}'\Sigma^{-1}\widetilde{𝒆}$ requires **strict** degrees-of-freedom inequality $n \gt k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ on the conditioning event, $\sigma^{2} \in (0, \infty)$, and known $\sigma(𝑿)$-measurable symmetric positive definite $\Sigma \gt 𝟎$.

**Note.** Parts (a) and (b) ask for a proof of the two GLS moment formulas. Parts (c)–(f) concern the residuals and the scale estimator. Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1768-1784; manuscript p. 134-135.
