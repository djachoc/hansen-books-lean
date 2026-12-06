[Econometrics: records](../README.md) / [`exercises_ch28`](README.md)

### Exercise 28.1

**Depends on:** Definition (28.2 weighted mean-squared error)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 28.1** Verify equations (28.1)-(28.2).

**Referenced equations:**

$$
    \begin{aligned}
    & \text { wmse }[\widehat{\theta}]=K  \qquad (28.1)
    \end{aligned}
$$

$$
    \begin{aligned}
    & \text { wmse }[\widetilde{\theta}]=\theta^{\prime} 𝑽^{-1} \theta \stackrel{\text { def }}{=} \lambda . \qquad (28.2)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $K \ge 1$, $𝔼\Vert\widehat{\theta}\Vert^{2} \lt \infty$, unbiasedness $𝔼[\widehat{\theta}] = \theta$, symmetric positive definiteness $𝑽 = \mathop{\mathrm{var}}\nolimits[\widehat{\theta}] \gt 0$ (so $𝑽^{-1}$ exists), $\widetilde{\theta} = 0$, and weight matrix $𝑾 = 𝑽^{-1}$ as set in `Definition (28.2 weighted mean-squared error)`.

**Note.** Asks for a proof of Result (28.2 WMSE under exclusion restriction). Section 28.33 Exercises. Source passage: Ch_28/Ch_28.md, lines 1932-1932; manuscript p. 920.
