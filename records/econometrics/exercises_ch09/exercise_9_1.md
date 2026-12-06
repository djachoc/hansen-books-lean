[Econometrics: records](../README.md) / [`exercises_ch09`](README.md)

### Exercise 9.1

**Depends on:** Definition (4.18 adjusted R-squared)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 9.1** Prove that if an additional regressor $𝑿 _ {k+1}$ is added to $𝑿$, Theil's adjusted $\bar{R}^{2}$ increases if and only if $\left\vert T _ {k+1}\right\vert\gt1$, where $T _ {k+1}=\widehat{\beta} _ {k+1} / s\left(\widehat{\beta} _ {k+1}\right)$ is the t-ratio for $\widehat{\beta} _ {k+1}$ and

$$
    s\left(\widehat{\beta} _ {k+1}\right)=\left(s^{2}\left[\left(𝑿^{\prime} 𝑿\right)^{-1}\right] _ {k+1, k+1}\right)^{1 / 2}
$$

is the homoskedasticity-formula standard error.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the regressor matrix $𝑿 \in ℝ^{n \times k}$ includes an intercept column (`Definition (4.18 adjusted R-squared)`), $n \gt k + 1$, full column rank $\mathop{\mathrm{rank}}\nolimits([𝑿, 𝑿 _ {k+1}]) = k + 1$, positive sample outcome variance $\sum _ {i=1}^{n}(Y _ {i} - \bar{Y})^{2} \gt 0$, and positive long-regression residual variance $s^{2} \gt 0$ so both $\bar{R}^{2}$ values and $s(\widehat{\beta} _ {k+1}) \gt 0$ are finite and well-defined.

**Note.** Section 9.24 Exercises. Source passage: Ch_09/Ch_09.md, lines 1077-1083; manuscript p. 250.
