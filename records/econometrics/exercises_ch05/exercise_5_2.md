[Econometrics: records](../README.md) / [`exercises_ch05`](README.md)

### Exercise 5.2

**Depends on:** Theorem 5.2, Definition (5.3 multivariate standard normal distribution)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 5.2** Show that if $𝒆 \sim \mathrm{N}\left(0, 𝑰 _ {n} \sigma^{2}\right)$ and $𝑯^{\prime} 𝑯=𝑰 _ {n}$ then $𝒖=𝑯^{\prime} 𝒆 \sim \mathrm{N}\left(0, 𝑰 _ {n} \sigma^{2}\right)$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \ge 1$, $\sigma^{2} \ge 0$, and that $𝑯 \in ℝ^{n \times n}$ is both **square** (an $n \times m$ matrix with $m \lt n$ and $𝑯'𝑯 = 𝑰 _ {m}$ produces an $m$-vector in $\mathrm{N}(0, 𝑰 _ {m}\sigma^{2}){}$) and **deterministic**—or statistically independent of $𝒆$, e.g. $𝑯 = 𝑯(𝑿)$ conditional on $𝑿$ as used in `Theorem 5.7` (if $𝑯$ depends on $𝒆$, such as $H = \mathop{\mathrm{sgn}}\nolimits(e) \in \lbrace\pm 1\rbrace$ at $n = 1$, $H'H = 1$ holds yet $H'e = \vert e\vert$ is half-normal).

**Note.** Section 5.15 Exercises. Source passage: Ch_05/Ch_05.md, lines 713-713; manuscript p. 153.
