[Econometrics: records](../README.md) / [`exercises_ch29`](README.md)

### Exercise 29.2

**Depends on:** Definition (29.5 group-penalized ridge regression), Definition (29.5 Mallows ridge criterion)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 29.2** Show that (29.7) is the Mallows criterion for ridge regression. For a definition of the Mallows criterion see Section 28.6.

**Referenced equations:**

$$
    C(\lambda)=\sum _ {i=1}^{n} \widehat{e} _ {i}(\lambda)^{2}+2 \widehat{\sigma}^{2} \mathop{\mathrm{tr}}\nolimits\left(\left(𝑿^{\prime} 𝑿+\Lambda\right)^{-1}\left(𝑿^{\prime} 𝑿\right)\right) . \qquad (29.7)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $𝑿^{\prime}𝑿 + \Lambda$ is invertible, $\Lambda$ is nonrandom (or $\sigma(𝑿)$-measurable) so the ridge fitted-value map is linear in $𝒀$ as required by `Definition (28.6 Mallows criterion)`, $𝔼[𝒆 \mid 𝑿] = 𝟎$ and $\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] = \sigma^{2}𝑰 _ {n}$ ($0 \lt \sigma^{2} \lt \infty$), and $n \gt \mathop{\mathrm{rank}}\nolimits(𝑿) = p$ when $\widehat{\sigma}^{2}$ denotes the full-model least squares error variance estimator.

**Note.** Section 29.24 Exercises. Source passage: Ch_29/Ch_29.md, lines 1255-1255; manuscript p. 956.
