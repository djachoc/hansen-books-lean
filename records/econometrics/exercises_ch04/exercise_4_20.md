[Econometrics: records](../README.md) / [`exercises_ch04`](README.md)

### Exercise 4.20

**Depends on:** Definition (4.9 generalized least squares estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.20** Take the model in vector notation

$$
    \begin{aligned}
    𝒀 & =𝑿 \beta+𝒆 \cr
    𝔼[𝒆 \mid 𝑿] & =0 \cr
    𝔼\left[𝒆 𝒆^{\prime} \mid 𝑿\right] & =\Sigma .
    \end{aligned}
$$

Assume for simplicity that $\Sigma$ is known. Consider the OLS and GLS estimators $\widehat{\beta}=\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝒀\right)$ and $\widetilde{\beta}=\left(𝑿^{\prime} \Sigma^{-1} 𝑿\right)^{-1}\left(𝑿^{\prime} \Sigma^{-1} 𝒀\right)$. Compute the (conditional) covariance between $\widehat{\beta}$ and $\widetilde{\beta}$ :

$$
    𝔼\left[(\widehat{\beta}-\beta)(\widetilde{\beta}-\beta)^{\prime} \mid 𝑿\right]
$$

Find the (conditional) covariance matrix for $\widehat{\beta}-\widetilde{\beta}$ :

$$
    𝔼\left[(\widehat{\beta}-\widetilde{\beta})(\widehat{\beta}-\beta)^{\prime} \mid 𝑿\right] .
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Requires $n \ge k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and symmetric positive definite $\Sigma \gt 𝟎$ so both $(𝑿'𝑿)^{-1}$ and $(𝑿'\Sigma^{-1}𝑿)^{-1}$ exist. Note also a printed discrepancy in the second display: the prose asks for the conditional covariance matrix of $\widehat{\beta} - \widetilde{\beta}$, which by `Definition (4.6 conditional covariance matrix)` (since $𝔼[\widehat{\beta} - \widetilde{\beta} \mid 𝑿] = 𝟎$) is $𝔼[(\widehat{\beta} - \widetilde{\beta})(\widehat{\beta} - \widetilde{\beta})' \mid 𝑿]$, whereas the display prints $𝔼[(\widehat{\beta} - \widetilde{\beta})(\widehat{\beta} - \beta)' \mid 𝑿]$ (the two expressions turn out to be equal, which is part of what the calculation reveals!).

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1879-1899; manuscript p. 136-137.
