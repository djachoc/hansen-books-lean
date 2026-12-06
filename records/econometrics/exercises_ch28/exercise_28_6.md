[Econometrics: records](../README.md) / [`exercises_ch28`](README.md)

### Exercise 28.6

**Depends on:** Definition (28.2 weighted mean-squared error)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 28.6** Verify Theorem 28.11, including (28.21), (28.22), and (28.23).

**Referenced equations:**

$$
    \begin{aligned}
    & \text { wmse }[\widetilde{\theta}]=\theta^{\prime} 𝑽^{-1} \theta \stackrel{\text { def }}{=} \lambda . \qquad (28.2)
    \end{aligned}
$$

$$
    \mathop{\mathrm{bias}}\nolimits[\widetilde{\theta}]=𝔼[\widetilde{\theta}]-\theta=-w \theta, \qquad (28.21)
$$

$$
    \mathop{\mathrm{var}}\nolimits[\tilde{\theta}]=(1-w)^{2} 𝑽, \qquad (28.22)
$$

$$
    \mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}]=K(1-w)^{2}+w^{2} \lambda \qquad (28.23)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $K \ge 1$, $𝔼\Vert\widehat{\theta}\Vert^{2} \lt \infty$, $𝔼[\widehat{\theta}] = \theta$, $\mathop{\mathrm{var}}\nolimits[\widehat{\theta}] = 𝑽 \gt 0$ (symmetric positive definite so $𝑽^{-1}$ exists and $\lambda = \theta^{\prime}𝑽^{-1}\theta \ge 0$), weight matrix $𝑾 = 𝑽^{-1}$, and deterministic scalar shrinkage weight $w$ (distinguishing unconstrained $w \in ℝ$ from $w \in [0, 1]$ in part 1 when $\lambda \lt K$).

**Note.** Asks for a proof of Theorem 28.11 and Result (28.19 bias variance and WMSE of linear shrinkage estimator). Section 28.33 Exercises. Source passage: Ch_28/Ch_28.md, lines 1946-1946; manuscript p. 920.
