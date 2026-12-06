[Econometrics: records](../README.md) / [`examples_ch14`](README.md)

### Example 14.1

**Depends on:** Definition 14.2

**Statement.**
**Example 14.1** $Y _ {t}=e _ {t}+\theta e _ {t-1}$.

**Note (addendum).** Mathematical completion: Under the standing assumption that $(e _ t) _ {t \in ℤ}$ is i.i.d. in $ℝ$, $(e _ t) _ {t \in ℤ}$ is strictly stationary by `Theorem 14.1`, and since $\phi : ℝ^{ℕ _ 0} \to ℝ$ defined by $\phi(u _ 0, u _ 1, u _ 2, \dots) := u _ 0 + \theta u _ 1$ depends continuously on the first two coordinates (hence is $(ℬ(ℝ)^{\otimes ℕ _ 0}, ℬ(ℝ))$-measurable), $Y _ t = \phi(e _ t, e _ {t-1}, \dots) = e _ t + \theta e _ {t-1}$ is strictly stationary for every $\theta \in ℝ$ by `Theorem 14.2` without requiring $𝔼\vert e _ t\vert \lt \infty$ or $𝔼[e _ t^2] \lt \infty$ (if additionally $𝔼[e _ t] = 0$ and $𝔼[e _ t^2] = \sigma^2 \lt \infty$, $Y _ t$ is also covariance stationary with $\gamma(0) = (1 + \theta^2)\sigma^2$, $\gamma(\pm 1) = \theta\sigma^2$, and $\gamma(k) = 0$ for $\vert k\vert \ge 2$).

**Note.** Illustrates a strictly stationary scalar process under the standing section assumption that e_t is i.i.d. with E[e_t] = 0. Section 14.4 Stationarity. Source passage: Ch_14/Ch_14.md, lines 135-135; manuscript p. 449.
