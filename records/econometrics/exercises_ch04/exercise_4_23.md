[Econometrics: records](../README.md) / [`exercises_ch04`](README.md)

### Exercise 4.23

**Depends on:** Definition 4.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.23** Take the linear regression model with $𝔼[𝒀 \mid 𝑿]=𝑿 \beta$. Define the **ridge regression** estimator

$$
    \widehat{\beta}=\left(𝑿^{\prime} 𝑿+𝑰 _ {k} \lambda\right)^{-1} 𝑿^{\prime} 𝒀
$$

where ${\lambda\gt0}$ is a fixed constant. Find $E[\widehat{\beta} \mid 𝑿]$. Is $\widehat{\beta}$ biased for $\beta$ ?

**Note (addendum).** Mathematical completion (problem hypotheses): Requires $n \ge 1$, $k \ge 1$, and $𝔼[\Vert 𝒀\Vert \mid 𝑿] \lt \infty$ a.s.; note that because $𝑿'𝑿 \ge 𝟎$ and ${\lambda \gt 0}$, $𝑿'𝑿 + \lambda 𝑰 _ {k} \gt 𝟎$ is strictly positive definite and invertible even when $\mathop{\mathrm{rank}}\nolimits(𝑿) \lt k$ (for unbiasedness across $\beta \in ℝ^{k}$, consider $\beta \ne 𝟎$ and $𝑿 \ne 𝟎$).

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1916-1922; manuscript p. 137.
