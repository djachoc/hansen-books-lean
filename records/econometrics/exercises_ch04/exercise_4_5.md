[Econometrics: records](../README.md) / [`exercises_ch04`](README.md)

### Exercise 4.5

**Depends on:** Definition (4.9 generalized linear regression covariance model)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.5** Prove (4.20) and (4.21).

**Referenced equations:**

$$
    \begin{gathered}
    𝔼[\widehat{\beta} \mid 𝑿]=\beta  \qquad (4.20)
    \end{gathered}
$$

$$
    \begin{gathered}
    \mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]=\sigma^{2}\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} \Sigma 𝑿\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \qquad (4.21)
    \end{gathered}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Requires $n \ge k \ge 1$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ on the conditioning event (so $(𝑿'𝑿)^{-1}$ exists), together with (4.17)–(4.19) for $0 \le \sigma^{2} \lt \infty$ and $\sigma(𝑿)$-measurable symmetric $\Sigma \ge 𝟎$ satisfying $\mathop{\mathrm{tr}}\nolimits(\Sigma) \lt \infty$ a.s.

**Note.** Asks for a proof of the two OLS moment formulas (4.20) and (4.21). Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1764-1764; manuscript p. 134.
