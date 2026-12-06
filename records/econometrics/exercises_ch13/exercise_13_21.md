[Econometrics: records](../README.md) / [`exercises_ch13`](README.md)

### Exercise 13.21

**Depends on:** Theorem 13.1, Theorem 13.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.21** Take the linear equation $Y=X^{\prime} \beta+e$ and consider the following estimators of $\beta$.

1. $\widehat{\beta}: 2 \mathrm{SLS}$ using the instruments $Z _ {1}$.
2. $\widetilde{\beta}: 2 \mathrm{SLS}$ using the instruments $Z _ {2}$.
3. $\bar{\beta}$ : GMM using the instruments $Z=\left(Z _ {1}, Z _ {2}\right)$ and the weight matrix

$$
    𝑾=\left(\begin{array}{cc}
    \left(𝒁 _ {1}^{\prime} 𝒁 _ {1}\right)^{-1} \lambda & 0 \cr
    0 & \left(𝒁 _ {2}^{\prime} 𝒁 _ {2}\right)^{-1}(1-\lambda)
    \end{array}\right)
$$

for $\lambda \in(0,1)$.

Find an expression for $\bar{\beta}$ which shows that it is a specific weighted average of $\widehat{\beta}$ and $\widetilde{\beta}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $Z _ {1i} \in ℝ^{\ell _ {1}}$ and $Z _ {2i} \in ℝ^{\ell _ {2}}$ with $\ell _ {1} \ge k$ and $\ell _ {2} \ge k$, and assume finite-sample nonsingularity $𝒁 _ {1}^{\prime}𝒁 _ {1} \gt 0$, $𝒁 _ {2}^{\prime}𝒁 _ {2} \gt 0$, $\mathop{\mathrm{rank}}\nolimits(𝒁 _ {1}^{\prime}𝑿) = k$, and $\mathop{\mathrm{rank}}\nolimits(𝒁 _ {2}^{\prime}𝑿) = k$ so $\widehat{\beta}$, $\widetilde{\beta}$, and $\bar{\beta}$ are all uniquely defined.

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1153-1166; manuscript p. 440.
